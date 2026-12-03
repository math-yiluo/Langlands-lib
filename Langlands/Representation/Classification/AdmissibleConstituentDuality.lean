import Langlands.Representation.Category.Contragredient
import Langlands.Representation.Classification.ConstituentRelations
import Langlands.Representation.Smooth.Admissibility.CoefficientQuotient
import Langlands.Representation.Smooth.Admissibility.EmbeddingProof
import Langlands.Representation.Smooth.Contragredient.ExactProof
import Langlands.Representation.Unitary.SquareIntegrableProof

/-! # Smooth duality for irreducible heads and socles of admissible representations -/

noncomputable section

namespace Langlands.Classification

universe u v w

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem mem_range_contragredientMap_iff
    {V : Type v} {W : Type w} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {π : Representation ℂ G W} (q : ρ.IntertwiningMap π)
    (hq : Function.Surjective q) (ℓ : SmoothDual ρ) :
    ℓ ∈ (contragredientMap q).toLinearMap.range ↔
      ∀ v ∈ q.toLinearMap.ker, ℓ.val v = 0 := by
  constructor
  · rintro ⟨φ, rfl⟩ v hv
    change φ.val (q v) = 0
    rw [show q v = 0 from hv, map_zero]
  · intro h
    let j : q.ker.toRepresentation.IntertwiningMap ρ :=
      { toLinearMap := q.toLinearMap.ker.subtype
        isIntertwining' := fun _ => rfl }
    have he : Function.Exact j q := by
      intro v
      change q v = 0 ↔ ∃ z : q.toLinearMap.ker, z.val = v
      exact ⟨fun hv => ⟨⟨v, hv⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
    have hz : contragredientMap j ℓ = 0 := by
      apply Subtype.ext
      apply LinearMap.ext
      intro v
      exact h v.val v.property
    exact (contragredientMap_exact_of_surjective j q he hq ℓ).mp hz

/-- The irreducible head of an admissible representation gives the irreducible socle
of its smooth contragredient, with uniqueness of the image subspace. -/
theorem IsIrreducibleHead.admissible_contragredient (hG : CompactOpenCofinal G)
    {A P : SmoothRep.{0, u, v} ℂ G} (hA : A.IsAdmissible)
    (h : IsIrreducibleHead A.representation P.representation) :
    IsIrreducibleSocle A.contragredient.representation P.contragredient.representation := by
  obtain ⟨hi, q, hq, huniq⟩ := h
  have hP : P.IsAdmissible := isAdmissible_of_surjective_coefficients hG q hq hA
  have hAv := (SmoothRep.isAdmissible_contragredient_iff hG A).mpr hA
  refine ⟨(SmoothRep.isIrreducible_contragredient_iff hG P hP).mpr hi,
    contragredientMap q, contragredientMap_injective_of_surjective q hq, ?_⟩
  intro W _ _ π hi' j hj
  have hπ := isAdmissible_of_injective j hj hAv
  let Q : SmoothRep.{0, u, v} ℂ G := SmoothRep.of π hπ.1
  let q' : A.representation.IntertwiningMap Q.contragredient.representation :=
    (contragredientMap j).comp (smoothBidual A.isSmooth)
  have hq' : Function.Surjective q' :=
    (contragredientMap_surjective_of_injective_of_compact_cofinal hG hπ.1 A.contragredient.isSmooth j hj).comp
      (SmoothRep.smoothBidual_bijective hG A hA).2
  have hker := huniq (SmoothDual π) (smoothContragredient π)
    ((SmoothRep.isIrreducible_contragredient_iff hG Q hπ).mpr hi') q' hq'
  have happly (x : W) : contragredientMap q' (smoothBidual hπ.1 x) = j x := by
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    rfl
  have hrange : (contragredientMap q').toLinearMap.range = j.toLinearMap.range := by
    ext ℓ
    constructor
    · rintro ⟨φ, rfl⟩
      obtain ⟨x, rfl⟩ := (SmoothRep.smoothBidual_bijective hG Q hπ).2 φ
      exact ⟨x, (happly x).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨smoothBidual hπ.1 x, happly x⟩
  rw [← hrange]
  ext ℓ
  change ℓ ∈ (contragredientMap q').toLinearMap.range ↔
    ℓ ∈ (contragredientMap q).toLinearMap.range
  constructor
  · intro hm
    apply (mem_range_contragredientMap_iff q hq ℓ).mpr
    intro v hv
    exact (mem_range_contragredientMap_iff q' hq' ℓ).mp hm v (hker.symm ▸ hv)
  · intro hm
    apply (mem_range_contragredientMap_iff q' hq' ℓ).mpr
    intro v hv
    exact (mem_range_contragredientMap_iff q hq ℓ).mp hm v (hker ▸ hv)

/-- The irreducible socle of an admissible representation gives the irreducible head
of its smooth contragredient, with uniqueness of the quotient kernel. -/
theorem IsIrreducibleSocle.admissible_contragredient (hG : CompactOpenCofinal G)
    {A P : SmoothRep.{0, u, v} ℂ G} (hA : A.IsAdmissible)
    (h : IsIrreducibleSocle A.representation P.representation) :
    IsIrreducibleHead A.contragredient.representation P.contragredient.representation := by
  obtain ⟨hi, j, hj, huniq⟩ := h
  have hP : P.IsAdmissible := isAdmissible_of_injective j hj hA
  have hAv := (SmoothRep.isAdmissible_contragredient_iff hG A).mpr hA
  refine ⟨(SmoothRep.isIrreducible_contragredient_iff hG P hP).mpr hi,
    contragredientMap j,
    contragredientMap_surjective_of_injective_of_compact_cofinal hG P.isSmooth A.isSmooth j hj, ?_⟩
  intro W _ _ π hi' q hq
  have hπ := isAdmissible_of_surjective_coefficients hG q hq hAv
  let Q : SmoothRep.{0, u, v} ℂ G := SmoothRep.of π hπ.1
  let E := SmoothRep.equivOfIso (A.bidualIso hG hA)
  let j' : Q.contragredient.representation.IntertwiningMap A.representation :=
    E.symm.toIntertwiningMap.comp (contragredientMap q)
  have hj' : Function.Injective j' := E.symm.injective.comp (contragredientMap_injective_of_surjective q hq)
  have hrange := huniq (SmoothDual π) (smoothContragredient π)
    ((SmoothRep.isIrreducible_contragredient_iff hG Q hπ).mpr hi') j' hj'
  have heval (ℓ : SmoothDual A.representation) (φ : SmoothDual π) :
      ℓ.val (j' φ) = φ.val (q ℓ) := by
    have he := E.apply_symm_apply (contragredientMap q φ)
    exact congrArg (fun u => u.val ℓ) he
  have hqker (ℓ : SmoothDual A.representation) : ℓ ∈ q.toLinearMap.ker ↔
      ∀ v ∈ j'.toLinearMap.range, ℓ.val v = 0 := by
    constructor
    · rintro hz _ ⟨φ, rfl⟩
      exact (heval ℓ φ).trans ((congrArg φ.val (show q ℓ = 0 from hz)).trans (map_zero φ.val))
    · intro hz
      change q ℓ = 0
      by_contra hn
      obtain ⟨φ, hφ⟩ := exists_smoothDual_apply_ne_zero_of_compact_cofinal hG π hπ.1 hn
      exact hφ ((heval ℓ φ).symm.trans (hz _ ⟨φ, rfl⟩))
  have hjker (ℓ : SmoothDual A.representation) : ℓ ∈ (contragredientMap j).toLinearMap.ker ↔
      ∀ v ∈ j.toLinearMap.range, ℓ.val v = 0 := by
    constructor
    · rintro hz _ ⟨x, rfl⟩
      exact congrArg (fun φ : SmoothDual P.representation => φ.val x) hz
    · intro hz
      apply Subtype.ext
      apply LinearMap.ext
      intro x
      exact hz _ ⟨x, rfl⟩
  ext ℓ
  change SmoothDual A.representation at ℓ
  constructor
  · intro h
    apply (hjker ℓ).mpr
    intro v hv
    exact (hqker ℓ).mp h v (hrange.symm ▸ hv)
  · intro h
    apply (hqker ℓ).mpr
    intro v hv
    exact (hjker ℓ).mp h v (hrange ▸ hv)

end Langlands.Classification
