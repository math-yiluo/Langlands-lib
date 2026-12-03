import Langlands.AllFieldBZ.Representation.Derivative.LevelCalculus
import Langlands.AllFieldBZ.Representation.Derivative.MirabolicMinusExactnessProof
import Langlands.Representation.Classification.StrongIndecomposabilitySocleProof

/-! Strong indecomposability of a homogeneous restriction from its highest derivative. -/

open CategoryTheory

namespace Langlands.AllFieldBZ.Derivative

open Langlands.GeneralLinear
open Langlands.Classification (IsStronglyIndecomposable stronglyIndecomposable_of_comp)
open Langlands.Derivative.LevelCalculus
  (isShortExact_map isShortExact_mkQ map_injective_of_exact range_ne_bot subrepresentation_nontrivial)
open Langlands.Derivative.Mirabolic (MapsShortExactIntertwiners)

universe uF uV

/-- Exactness transfers the intersection criterion when the functor sends
all nonzero subrepresentations of the object to nonzero objects. -/
private theorem stronglyIndecomposable_of_exact
    {G H : Type uF} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (J : SmoothRep.{0,uF,uV} ℂ G ⥤ SmoothRep.{0,uF,uV} ℂ H)
    (hJ : MapsShortExactIntertwiners J) (A : SmoothRep.{0,uF,uV} ℂ G)
    (hN : ∀ S : Subrepresentation A.representation, S ≠ ⊥ →
      Nontrivial (J.obj (SmoothRep.subrepresentation A S)))
    (hSI : IsStronglyIndecomposable (J.obj A).representation) :
    IsStronglyIndecomposable A.representation := by
  intro U V hU hV hInf
  let i := SmoothRep.subtype A U
  let j := SmoothRep.subtype A V
  let q := SmoothRep.mkQ A (SmoothRep.hom i).range
  have hi := SmoothRep.subtype_injective A U
  have hj := SmoothRep.subtype_injective A V
  have hjq : Function.Injective (SmoothRep.hom (j ≫ q)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change V.toSubmodule at x
    apply Subtype.ext
    have hu : (x : A) ∈ U.toSubmodule := by
      have hx' : (x : A) ∈ LinearMap.ker (SmoothRep.hom q).toLinearMap := hx
      rw [← (isShortExact_mkQ i hi).exact] at hx'
      obtain ⟨y, hy⟩ := hx'
      change U.toSubmodule at y
      change (y : A) = (x : A) at hy
      exact hy ▸ y.property
    have huv : (x : A) ∈ (U ⊓ V).toSubmodule := ⟨hu, x.property⟩
    rw [hInf] at huv
    exact huv
  let := hN U hU
  let := hN V hV
  have hJi := isShortExact_map hJ (isShortExact_mkQ i hi)
  have hJj := map_injective_of_exact hJ j hj
  have hJjq := map_injective_of_exact hJ _ hjq
  exact hSI (SmoothRep.hom (J.map i)).range (SmoothRep.hom (J.map j)).range
    (range_ne_bot _ hJi.injective) (range_ne_bot _ hJj) (by
      apply Subrepresentation.toSubmodule_injective
      apply eq_bot_iff.mpr
      intro x hx
      obtain ⟨hu, hv⟩ := hx
      obtain ⟨v, hv⟩ := hv
      change SmoothRep.hom (J.map j) v = x at hv
      change x ∈ LinearMap.range (SmoothRep.hom (J.map i)).toLinearMap at hu
      rw [hJi.exact] at hu
      have hvq : SmoothRep.hom (J.map (j ≫ q)) v = 0 := by
        rw [J.map_comp]
        change SmoothRep.hom (J.map q) (SmoothRep.hom (J.map j) v) = 0
        rw [hv]
        exact hu
      have hvzero : v = 0 := hJjq (hvq.trans (map_zero _).symm)
      change x = 0
      rw [← hv, hvzero, map_zero])

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

/-- For a homogeneous mirabolic restriction at positive level `k`, strong
indecomposability of the actual derivative of order `k` implies strong
indecomposability for the full general linear action. -/
theorem generalLinear_stronglyIndecomposable_of_highestDerivative
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (N k : ℕ) (hk : 0 < k ∧ k ≤ N + 1) :
    letI := T.topology
    ∀ (A : SmoothRep.{0,uF,uV} ℂ (GeneralLinear (N + 1) F.Carrier)),
      level T ψ ((generalLinearRestriction T N).obj A) = k →
      IsHomogeneous T ψ ((generalLinearRestriction T N).obj A) →
      IsStronglyIndecomposable
        ((mirabolicDerivativeOfOrder T ψ N k hk).obj
          ((generalLinearRestriction T N).obj A)).representation →
      IsStronglyIndecomposable A.representation := by
  let _ := T.topology
  intro A hlevel hhom hD
  apply stronglyIndecomposable_of_comp (mirabolic N F.Carrier).subtype
  let R := (generalLinearRestriction T N).obj A
  let J := mirabolicDerivativeOfOrder T ψ N k hk
  apply stronglyIndecomposable_of_exact J
    (LevelCalculus.mapsShortExact_mirabolicDerivativeOfOrder T ψ (Mirabolic.minusExactness F T) N k hk)
    R _ hD
  intro U hU
  have hUlevel : level T ψ (SmoothRep.subrepresentation R U) = k :=
    (hhom U hU).trans hlevel
  have hpos : level T ψ (SmoothRep.subrepresentation R U) ≠ 0 := by
    rw [hUlevel]
    exact hk.1.ne'
  have hn := LevelCalculus.hasNonzeroDerivative_level T ψ (SmoothRep.subrepresentation R U) hpos
  rw [hUlevel] at hn
  exact (hasNonzeroDerivative_iff T ψ hk (SmoothRep.subrepresentation R U)).mp hn

end Langlands.AllFieldBZ.Derivative
