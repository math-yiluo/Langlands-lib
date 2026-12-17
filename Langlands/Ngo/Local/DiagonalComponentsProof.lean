import Langlands.Ngo.Local.DiagonalComponents
import Langlands.Ngo.Local.FixedTorusComponentsProof
import Langlands.Ngo.Local.ImageDualProof
import Mathlib.RingTheory.Jacobson.Ring

/-! # Proof of the geometric component description -/

noncomputable section

namespace Langlands.Ngo.Local

open Multiplicative

universe u

variable {K M : Type u} [Field K] [AddCommGroup M]

private def translate (ψ : Multiplicative M →* Kˣ) :
    AddMonoidAlgebra K M →ₐ[K] AddMonoidAlgebra K M :=
  AddMonoidAlgebra.lift K _ M
    (((algebraMap K (AddMonoidAlgebra K M)).toMonoidHom.comp ((Units.coeHom K).comp ψ)) *
      AddMonoidAlgebra.of K M)

private theorem translate_point (ψ χ : Multiplicative M →* Kˣ) :
    PrimeSpectrum.comap (translate ψ).toRingHom (diagonalPoint χ) = diagonalPoint (ψ * χ) := by
  let ev (a : Multiplicative M →* Kˣ) := AddMonoidAlgebra.lift K K M ((Units.coeHom K).comp a)
  have he : (ev χ).comp (translate ψ) = ev (ψ * χ) := by
    apply (AddMonoidAlgebra.lift K K M).symm.injective
    apply MonoidHom.ext
    intro x
    rw [AddMonoidAlgebra.lift_symm_apply, AlgHom.comp_apply, translate,
      AddMonoidAlgebra.lift_single, one_smul, MonoidHom.mul_apply]
    change ev χ (algebraMap K (AddMonoidAlgebra K M) (ψ x).val *
      AddMonoidAlgebra.single x.toAdd 1) = _
    rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply]
    simp only [ev, AddMonoidAlgebra.lift_single, one_smul, Equiv.symm_apply_apply]
    rfl
  apply PrimeSpectrum.ext
  change RingHom.ker ((ev χ).comp (translate ψ)).toRingHom = RingHom.ker (ev (ψ * χ)).toRingHom
  rw [he]

private theorem translate_connected {χ χ' : Multiplicative M →* Kˣ}
    (ψ : Multiplicative M →* Kˣ) (h : diagonalPoint χ ∈ connectedComponent (diagonalPoint χ')) :
    diagonalPoint (ψ * χ) ∈ connectedComponent (diagonalPoint (ψ * χ')) := by
  have e := (PrimeSpectrum.continuous_comap (translate ψ).toRingHom).mapsTo_connectedComponent _ h
  rwa [translate_point, translate_point] at e

variable [Module.Finite ℤ M]

theorem diagonalPoint_component_eq (χ ψ : Multiplicative M →* Kˣ) :
    ConnectedComponents.mk (diagonalPoint χ) = ConnectedComponents.mk (diagonalPoint ψ) ↔
      diagonalComponentProjection K M χ = diagonalComponentProjection K M ψ := by
  rw [ConnectedComponents.coe_eq_coe']
  have e : diagonalPoint χ ∈ connectedComponent (diagonalPoint ψ) ↔
      diagonalPoint (ψ⁻¹ * χ) ∈ connectedComponent (diagonalPoint (1 : Multiplicative M →* Kˣ)) := by
    exact ⟨fun h => by simpa only [inv_mul_cancel ψ] using translate_connected ψ⁻¹ h,
      fun h => by simpa only [mul_inv_cancel_left ψ χ, mul_one ψ] using translate_connected ψ h⟩
  rw [e, diagonalPoint_neutral_iff]
  constructor
  · intro h
    apply MonoidHom.ext
    intro x
    have ht := x.toAdd.property
    change x.toAdd.val ∈ (Submodule.torsion ℤ M).toAddSubgroup at ht
    rw [Submodule.torsion_int, AddCommGroup.mem_torsion] at ht
    exact (inv_mul_eq_one.mp (h _ ht)).symm
  · intro h m hm
    have ht : m ∈ Submodule.torsion ℤ M := by
      change m ∈ (Submodule.torsion ℤ M).toAddSubgroup
      rwa [Submodule.torsion_int, AddCommGroup.mem_torsion]
    exact inv_mul_eq_one.mpr (DFunLike.congr_fun h (ofAdd ⟨m, ht⟩)).symm

variable [IsAlgClosed K]

theorem diagonalPoint_component_surjective :
    Function.Surjective fun χ : Multiplicative M →* Kˣ => ConnectedComponents.mk (diagonalPoint χ) := by
  intro c
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  let A := AddMonoidAlgebra K M
  have : AddGroup.FG M := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : Algebra.FiniteType K A := inferInstance
  obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
  let _ := Ideal.Quotient.field m
  have : Module.Finite K (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  let i : A ⧸ m →ₐ[K] K := IsAlgClosed.lift
  let f : AddMonoidAlgebra K M →ₐ[K] K := i.comp (Ideal.Quotient.mkₐ K m)
  let χ := ((AddMonoidAlgebra.lift K K M).symm f).toHomUnits
  have he : AddMonoidAlgebra.lift K K M ((Units.coeHom K).comp χ) = f :=
    (AddMonoidAlgebra.lift K K M).apply_symm_apply f
  have hle : p ≤ diagonalPoint χ := by
    change p.asIdeal ≤ RingHom.ker (AddMonoidAlgebra.lift K K M ((Units.coeHom K).comp χ)).toRingHom
    rw [he]
    intro a ha
    change i (Ideal.Quotient.mk m a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hpm ha), map_zero]
  exact ⟨χ, ConnectedComponents.coe_eq_coe'.mpr
    (((PrimeSpectrum.le_iff_specializes _ _).mp hle).mem_closed
      isClosed_connectedComponent mem_connectedComponent)⟩

omit [Module.Finite ℤ M] in
theorem diagonalComponentProjection_surjective :
    Function.Surjective (diagonalComponentProjection K M) := by
  intro ψ
  let j := (Submodule.torsion ℤ M).subtype.toAddMonoidHom
  exact ((imageDual j).2.2 K ψ).mp (by
    intro b hb
    have eb : b = 0 := Subtype.ext hb
    rw [eb, ofAdd_zero, map_one])

private theorem component_equiv {P C A : Type*} (p : P → C) (q : P → A)
    (hp : Function.Surjective p) (hq : Function.Surjective q)
    (he : ∀ x y, p x = p y ↔ q x = q y) : ∃ e : C ≃ A, ∀ x, e (p x) = q x := by
  choose s hs using hp
  choose t ht using hq
  refine ⟨⟨q ∘ s, p ∘ t, ?_, ?_⟩, fun x => (he _ x).mp (hs _)⟩
  · intro c
    exact ((he _ _).mpr (ht (q (s c)))).trans (hs c)
  · intro a
    exact ((he _ _).mp (hs (p (t a)))).trans (ht a)

/-- Every component of the diagonalizable group is represented by a point,
with component law given by restriction to torsion. -/
theorem diagonalComponents : DiagonalComponentsStatement.{u} := by
  intro K _ _ M _ _
  have hp := diagonalPoint_component_surjective (M := M) (K := K)
  have hq := diagonalComponentProjection_surjective (M := M) (K := K)
  obtain ⟨e, he⟩ := component_equiv _ _ hp hq diagonalPoint_component_eq
  refine ⟨hq, e, ⟨he, ?_⟩, ?_⟩
  · intro N _ _ f e' he' p
    obtain ⟨χ, hχ⟩ := hp (ConnectedComponents.mk p)
    have h := (PrimeSpectrum.continuous_comap (AddMonoidAlgebra.mapDomainRingHom K f)).mapsTo_connectedComponent
      _ (ConnectedComponents.coe_eq_coe'.mp hχ)
    rw [← ConnectedComponents.coe_eq_coe'.mpr h, diagonalPoint_comap, he', ← hχ, he]
    rfl
  · rintro e' ⟨he', _⟩
    apply Equiv.ext
    intro c
    obtain ⟨χ, rfl⟩ := hp c
    exact (he' χ).trans (he χ).symm

end Langlands.Ngo.Local
