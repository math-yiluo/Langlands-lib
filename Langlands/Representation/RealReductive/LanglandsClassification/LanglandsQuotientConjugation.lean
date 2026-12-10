import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.LanglandsClassification.InductionConjugation

/-!
# Transport of Langlands quotients under compact conjugation

A continuous equivalence of induced representations restricts to their smooth
`K`-finite vectors and transports each irreducible quotient.
-/

noncomputable section

open Filter
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section HarishChandra

variable {π : FrechetRepresentation.{v, w} G} {τ : FrechetRepresentation.{v, w'} G}
  (T : π.Space →L[ℂ] τ.Space) (hT : ∀ g x, T (π.action g x) = τ.action g (T x))

include hT

private theorem hasLieDerivativeFrechet_map {X : R.lieAlgebra} {x y : π.Space}
    (h : HasLieDerivativeFrechet R π X x y) :
    HasLieDerivativeFrechet R τ X (T x) (T y) := by
  refine ((T.continuous.tendsto y).comp h).congr' (Eventually.of_forall fun t => ?_)
  change T (t⁻¹ • (π.action (R.exp (t • X)) x - x)) =
    t⁻¹ • (τ.action (R.exp (t • X)) (T x) - T x)
  rw [LinearMapClass.map_smul_of_tower, map_sub, hT]

private theorem map_iteratedLieDerivative {x : π.Space} (hx : x ∈ smoothVectorsFrechet R π)
    (l : List R.lieAlgebra) :
    T (iteratedLieDerivativeFrechet R π l x) = iteratedLieDerivativeFrechet R τ l (T x) := by
  induction l with
  | nil => rfl
  | cons X l ih =>
    have h := hasLieDerivativeFrechet_map T hT
      (((mem_smoothVectorsFrechet_iff R π x).mp hx l).1 X)
    rw [ih] at h
    exact h.lieDerivativeFrechet_eq.symm

private theorem map_mem_harishChandraSpace {x : π.Space} (hx : x ∈ harishChandraSpace R π) :
    T x ∈ harishChandraSpace R τ := by
  obtain ⟨hK, hSmooth⟩ := (mem_harishChandraSpace_iff R π x).mp hx
  refine (mem_harishChandraSpace_iff R τ (T x)).mpr ⟨?_, ?_⟩
  · rw [Langlands.Archimedean.mem_kFiniteVectors_iff] at hK ⊢
    have hspan : Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
          τ.linearRepresentation (k : G) (T x)) =
        (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
          π.linearRepresentation (k : G) x)).map T.toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      congr 2
      funext k
      exact (hT (k : G) x).symm
    rw [hspan]
    infer_instance
  · rw [mem_smoothVectorsFrechet_iff] at hSmooth ⊢
    intro l
    refine ⟨fun X => ?_, ?_⟩
    · rw [← map_iteratedLieDerivative T hT hSmooth l,
        ← map_iteratedLieDerivative T hT hSmooth (X :: l)]
      exact hasLieDerivativeFrechet_map T hT ((hSmooth l).1 X)
    · rw [← map_iteratedLieDerivative T hT hSmooth l]
      exact (T.continuous.comp (hSmooth l).2).congr fun g => hT g _

private def harishChandraMap :
    harishChandraSpace R π →ₗ[ℂ] harishChandraSpace R τ :=
  (T.toLinearMap.domRestrict (harishChandraSpace R π)).codRestrict (harishChandraSpace R τ)
    fun x => map_mem_harishChandraSpace T hT x.property

private theorem harishChandraMap_intertwines
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π)}
    {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)}
    (hπ : IsHarishChandraModuleOf R π ρ dπ)
    {σ : Representation ℂ R.maximalCompact (harishChandraSpace R τ)}
    {dτ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R τ)}
    (hτ : IsHarishChandraModuleOf R τ σ dτ) :
    (GKModule.ofRepresentation π ρ dπ hπ).IsIntertwiner
      (GKModule.ofRepresentation τ σ dτ hτ) (harishChandraMap T hT) := by
  let f := harishChandraMap (R := R) T hT
  change (∀ k (x : harishChandraSpace R π), f (ρ k x) = σ k (f x)) ∧
    ∀ Z (x : harishChandraSpace R π), f (dπ Z x) = dτ Z (f x)
  refine ⟨fun k x => Subtype.ext ?_, fun Z x => ?_⟩
  · change T ((ρ k x : harishChandraSpace R π) : π.Space) = (σ k (f x) : τ.Space)
    rw [hπ.1, hτ.1]
    exact hT k x
  · have hreal (X : R.lieAlgebra) :
        f (dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x) = dτ ((1 : ℂ) ⊗ₜ[ℝ] X) (f x) := by
      apply Subtype.ext
      change T ((dπ ((1 : ℂ) ⊗ₜ[ℝ] X) x : harishChandraSpace R π) : π.Space) =
        (dτ ((1 : ℂ) ⊗ₜ[ℝ] X) (f x) : τ.Space)
      rw [hπ.2.1, hτ.2.1]
      exact (hasLieDerivativeFrechet_map T hT
        (hasLieDerivativeFrechet_of_mem x.property.2 X)).lieDerivativeFrechet_eq.symm
    induction Z using TensorProduct.inductionOn with
    | tmul c X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      simp only [map_smul, LinearMap.smul_apply, hreal]
    | add A B hA hB => simp only [map_add, LinearMap.add_apply, hA, hB]

end HarishChandra

section Hilbert

variable {π τ : HilbertRepresentation.{v, w} G}

omit [IsTopologicalGroup G] in
private theorem hilbert_intertwining_symm (e : π.Space ≃L[ℂ] τ.Space)
    (he : ∀ g x, e (π.action g x) = τ.action g (e x)) :
    ∀ g x, e.symm (τ.action g x) = π.action g (e.symm x) := by
  intro g x
  apply e.injective
  rw [e.apply_symm_apply, he, e.apply_symm_apply]

end Hilbert

section Quotients

variable {P P' : ParabolicPair R}
  {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
  {σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup} {ν' : P'.ComplexDual}

private theorem isLanglandsQuotient_of_inductionEquiv {Y : GKModule.{u, v, max v w} R}
    (e : (P'.normalizedInduction σ' ν').Space ≃L[ℂ] (P.normalizedInduction σ ν).Space)
    (he : ∀ g x, e ((P'.normalizedInduction σ' ν').action g x) =
      (P.normalizedInduction σ ν).action g (e x)) :
    IsLanglandsQuotient P σ ν Y → IsLanglandsQuotient P' σ' ν' Y := by
  rintro ⟨hirr, ρ, dπ, hπ, q, hq, hsurj⟩
  let V := (P.normalizedInduction σ ν).toFrechet
  let V' := (P'.normalizedInduction σ' ν').toFrechet
  have hV' := isHarishChandraModuleOf_harishChandra R V'
  let f := harishChandraMap (R := R) (π := V') (τ := V) e.toContinuousLinearMap he
  have hf := harishChandraMap_intertwines e.toContinuousLinearMap he hV' hπ
  have hsurjf : Function.Surjective f := by
    intro x
    have hx : e.symm x.1 ∈ harishChandraSpace R V' :=
      map_mem_harishChandraSpace (π := V) (τ := V') e.symm.toContinuousLinearMap
        (hilbert_intertwining_symm e he) x.property
    exact ⟨⟨e.symm x.1, hx⟩, Subtype.ext (e.apply_symm_apply x.1)⟩
  refine ⟨hirr, _, _, hV', q.comp f, ⟨fun k x => ?_, fun A x => ?_⟩, hsurj.comp hsurjf⟩
  · exact (congrArg q (hf.1 k x)).trans (hq.1 k (f x))
  · exact (congrArg q (hf.2 A x)).trans (hq.2 A (f x))

end Quotients

/-- Compact-conjugate data have the same irreducible quotients. -/
def LanglandsQuotientConjugationStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (P' : ParabolicPair R) (σ' : HilbertRepresentation.{v, w} P'.zeroLeviSubgroup)
    (ν' : P'.ComplexDual) (Y : GKModule.{u, v, max v w} R),
    IsKConjugateLanglandsData P σ ν P' σ' ν' →
    (IsLanglandsQuotient P σ ν Y ↔ IsLanglandsQuotient P' σ' ν' Y)

theorem langlandsQuotientConjugation : LanglandsQuotientConjugationStatement.{u, v, w} R := by
  intro P σ ν P' σ' ν' Y h
  obtain ⟨e, he⟩ := inductionConjugation (R := R) P σ ν P' σ' ν' h
  exact ⟨isLanglandsQuotient_of_inductionEquiv e.symm (hilbert_intertwining_symm e he),
    isLanglandsQuotient_of_inductionEquiv e he⟩

end Langlands.RealReductive
