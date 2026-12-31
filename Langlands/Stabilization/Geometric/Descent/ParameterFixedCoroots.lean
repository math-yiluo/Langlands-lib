import Langlands.Stabilization.Geometric.Descent.ParameterFixedRoots
import Langlands.Stabilization.Geometric.Descent.ParameterGeometry
import Langlands.GroupScheme.Reductive.RootDatumCorootComparison
import Langlands.GroupScheme.Reductive.RootDatumExistence

/-! # Restricting the coroot set by the character test on a torus point -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory _root_.AlgebraicGeometry
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme

variable {k : Type} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))} {i : T.toGrp ⟶ G} {j : T.toGrp ⟶ H}
  {W : Subgroup (characterLattice T ≃ₗ[ℤ] characterLattice T)} [Finite W]
  {C D : Set (cocharacterLattice T)}

section Affine

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {U V : Type} {P : RootDatum U (characterLattice T) (cocharacterLattice T)}
  {Q : RootDatum V (characterLattice T) (cocharacterLattice T)}

/-- Coroots whose corresponding character is trivial at the given point. -/
def fixedCoroots (i : T.toGrp ⟶ G) (t : rationalPoints T.toGrp) : Set (cocharacterLattice T) :=
  {ν | ∃ (U : Type) (P : RootDatum U (characterLattice T) (cocharacterLattice T)),
    IsRootDatumOf i P ∧ ∃ a, P.coroot a = ν ∧
      Lie.characterValue (A := k) (P.root a) (toUnit _ ≫ t) = 1}

namespace NormalizerActsIn

/-- In a common finite action the root also determines its coroot across the two groups. -/
theorem coroot_eq (hi : NormalizerActsIn i W) (hj : NormalizerActsIn j W)
    (hP : IsRootDatumOf i P) (hQ : IsRootDatumOf j Q) {a : U} {b : V}
    (he : P.root a = Q.root b) : P.coroot a = Q.coroot b := by
  obtain ⟨n, σ, hn, hσ⟩ := hP.2.2 a
  obtain ⟨m, τ, hm, hτ⟩ := hQ.2.2 b
  have ho : IsOfFinOrder (P.reflection a * Q.reflection b) := by
    let u : W := ⟨characterAut σ, hi n σ hn⟩
    let v : W := ⟨characterAut τ, hj m τ hm⟩
    have h := W.subtype.isOfFinOrder (isOfFinOrder_of_finite (u * v))
    change IsOfFinOrder (characterAut σ * characterAut τ) at h
    rwa [hσ, hτ] at h
  let f := (latticePairing T).flip (P.coroot a)
  let g := (latticePairing T).flip (Q.coroot b)
  have ha : f (P.root a) = 2 := by
    change latticePairing T (P.root a) (P.coroot a) = 2
    rw [← hP.1]
    exact P.root_coroot_two a
  have hb : g (P.root a) = 2 := by
    change latticePairing T (P.root a) (Q.coroot b) = 2
    rw [he, ← hQ.1]
    exact Q.root_coroot_two b
  have hfg := Langlands.LinearAlgebra.eq_functional_of_finiteOrder_reflections
    (P.root a) f g (P.reflection a) (Q.reflection b) ha hb
    (fun χ => by
      rw [RootPairing.reflection_apply]
      change χ - P.toLinearMap χ (P.coroot a) • P.root a = _
      rw [hP.1]; rfl)
    (fun χ => by
      rw [RootPairing.reflection_apply]
      change χ - Q.toLinearMap χ (Q.coroot b) • Q.root b = _
      rw [hQ.1, ← he]; rfl) ho
  apply P.flip.toPerfPair.injective
  ext χ
  change P.toLinearMap χ (P.coroot a) = P.toLinearMap χ (Q.coroot b)
  rw [hP.1]
  exact LinearMap.congr_fun hfg χ

variable (t : rationalPoints T.toGrp)

/-- A root test for any other inclusion in the common finite action gives
 the corresponding coroot test, with no choice of indexing in the conclusion. -/
theorem fixed_eq (hi : NormalizerActsIn i W) (hj : NormalizerActsIn j W)
    (hP : IsRootDatumOf i P) (hQ : IsRootDatumOf j Q)
    (hr : roots j = {χ ∈ roots i | Lie.characterValue (A := k) χ (toUnit _ ≫ t) = 1}) :
    fixedCoroots i t = Set.range Q.coroot := by
  ext ν
  constructor
  · rintro ⟨U', P', hP', a, rfl, he⟩
    have hm : P'.root a ∈ Set.range Q.root := by
      rw [hQ.2.1, hr, ← hP'.2.1]
      exact ⟨⟨a, rfl⟩, he⟩
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, hj.coroot_eq hi hQ hP' hb⟩
  · rintro ⟨b, rfl⟩
    have hm : Q.root b ∈ roots j := by rw [← hQ.2.1]; exact ⟨b, rfl⟩
    rw [hr, ← hP.2.1] at hm
    obtain ⟨⟨a, ha⟩, he⟩ := hm
    exact ⟨U, P, hP, a, hi.coroot_eq hj hP hQ ha, by rw [ha]; exact he⟩

/-- If the second group has fewer coroots, imposing the point condition
 on it amounts to intersecting with the fixed coroots of the first group. -/
theorem fixed_inter (hi : NormalizerActsIn i W) (hj : NormalizerActsIn j W)
    (hp : HasCorootSet i C) (hq : HasCorootSet j D) (hsub : D ⊆ C) :
    fixedCoroots j t = D ∩ fixedCoroots i t := by
  obtain ⟨U, P, hP, rfl⟩ := hp
  obtain ⟨V, Q, hQ, rfl⟩ := hq
  ext ν
  constructor
  · rintro ⟨V', Q', hQ', b', rfl, he⟩
    have hm : Q'.root b' ∈ Set.range Q.root := by
      rw [hQ.2.1, ← hQ'.2.1]
      exact ⟨b', rfl⟩
    obtain ⟨b, hb⟩ := hm
    have hν : Q'.coroot b' ∈ Set.range Q.coroot := ⟨b, hj.coroot_eq hj hQ hQ' hb⟩
    obtain ⟨a, ha⟩ := hsub hν
    exact ⟨hν, U, P, hP, a, ha, by rw [hi.root_eq hj hP hQ' ha]; exact he⟩
  · rintro ⟨⟨b, hb⟩, U', P', hP', a', rfl, he⟩
    exact ⟨V, Q, hQ, b, hb, by rw [hj.root_eq hi hQ hP' hb]; exact he⟩

end NormalizerActsIn
end Affine

/-- The root datum of the neutral centralizer on the common torus has
 exactly the fixed coroots and still acts through the same finite group. -/
theorem CommonDatum.neutral [CharZero k] (hi : CommonDatum i C W) (hs : IsSplitTorus T.toGrp)
    (t : rationalPoints T.toGrp) :
    haveI := hi.reductive.isAffineHom
    CommonDatum (neutralTorus i t hi.reductive hs) (fixedCoroots i t) W := by
  have := hi.reductive.isAffineHom
  have hr := neutral_reductive i t hi.reductive hs
  have hm := neutralTorus_maximal i t hi.reductive hs hi.maximal
  have hw := hi.action.of_comp _ (neutralTorus_comp i t hi.reductive hs)
  refine ⟨hr, hm, ?_, hw⟩
  have := hr.isAffineHom
  obtain ⟨_, P, hP, _⟩ := hi.coroot
  obtain ⟨V, Qfin, Q, hQ, _⟩ := rootDatumExistence k _ hr T hs _ hm
  exact ⟨V, Q, hQ, (hi.action.fixed_eq t hw hP hQ (neutralTorus_roots i t hi.reductive hs)).symm⟩

end Langlands.Stabilization.Geometric.Descent.Parameter
