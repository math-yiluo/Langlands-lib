import Langlands.Stabilization.Geometric.Descent.DescendantHeight
import Langlands.Stabilization.Geometric.Descent.PolynomialPowers
import Langlands.Global.AdelicLocalModularComparison
import Mathlib.Algebra.Polynomial.Degree.Units

/-! # Unipotent tuples in the central height domain -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Polynomial
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.GaloisPointComparison Langlands.GroupScheme.JordanComponents
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

section Character

variable {K : Type u} [Field K] [CharZero K] {D : Component K} {x : D.points}

theorem Component.Unipotent.character_eq_one (hx : D.Unipotent x)
    (χ : D.G ⟶ (Gm (Spec (CommRingCat.of K))).toGrp) : rationalPoints.map χ x = 1 := by
  have hcl : IsClosedSubgroup (𝟙 D.G) := by
    change IsClosedImmersion (𝟙 D.G.X.left)
    infer_instance
  obtain ⟨y, hy⟩ := Descent.PolynomialPowers.of_map (𝟙 D.G) hcl (p := x)
    (by rw [rationalPoints.map_apply]; convert hx using 2; exact Category.comp_id x)
  let M := (Gm (Spec (CommRingCat.of K))).toGrp
  let y' := D.G.affinePointsTarget χ (CommAlgCat.of K K[X]) y
  let u := Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K K[X]) y'
  obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp (show IsUnit (u.val : K[X]) from u.isUnit)
  have he (n : ℕ) : (Gm.affineUnitsEquiv (CommRingCat.of K) (CommAlgCat.of K K)
      (rationalPointEquiv K M.X (rationalPoints.map χ (x ^ n)))).val = c := by
    rw [← hy n, rationalPoints.map_apply, rationalPointEquiv_natural,
      specialize, Equiv.apply_symm_apply]
    let f : CommAlgCat.of K K[X] ⟶ CommAlgCat.of K K := CommAlgCat.ofHom (aeval (n : K))
    change (Gm.affineUnitsEquiv _ _ (D.G.affinePointsTarget χ _
      (D.G.affinePointMap f y))).val = _
    have h := DFunLike.congr_fun (D.G.affinePointsTarget_naturality χ f) y
    simp only [MonoidHom.comp_apply] at h
    rw [← h, Gm.affineUnitsEquiv_naturality]
    change aeval (n : K) (u.val : K[X]) = c
    rw [← hc, aeval_C]
    rfl
  have hh := (he 1).trans (he 0).symm
  rw [pow_one, pow_zero, map_one] at hh
  exact (rationalPointEquiv K M.X).injective ((Gm.affineUnitsEquiv _ _).injective (Units.ext hh))

end Character

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {S : Finset (Place F)} {v : Place F}

theorem ComponentLocalization.character_eq_one {C : Component F} {D : Component (AtPlace F v)}
    (l : ComponentLocalization C D) {x : D.points} (hx : D.Unipotent x)
    (χ : AlgebraicCharacter F C.G) :
    characterUnits F C.G χ (placeCompletion F v) (l.toPlacePoints x) = 1 := by
  let K := AtPlace F v
  let χ' := (GroupScheme.baseChange (baseMap F K)).map χ
  let e := Gm.baseChangeIso (baseMap F K)
  have h : rationalPoints.map χ' (rationalPoints.map l.iso.inv x) = 1 := by
    apply (cancel_mono e.hom.hom.hom).mp
    have hχ := hx.character_eq_one (l.iso.inv ≫ χ' ≫ e.hom)
    rw [rationalPoints.map_apply, rationalPoints.map_apply, Category.assoc, Category.assoc,
      ← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
    exact hχ.trans (map_one (rationalPoints.map e.hom)).symm
  let a := CommAlgCat.ofHom (AtPlace.equiv F v).toAlgHom
  change characterUnits F C.G χ _ (C.G.affinePointMap a
    ((baseChangeCoeffEquiv F K C.G) (rationalPoints.map l.iso.inv x))) = _
  rw [characterUnits_naturality]
  change Units.map _ (Gm.affineUnitsEquiv _ _ (C.G.affinePointsTarget χ _ _)) = _
  rw [← baseChangeCoeffEquiv_map, h, map_one, map_one, map_one]

theorem GlobalKGroup.height_unipotent (i : G.Index) (a : G.ComponentPoints S (G.indices S i))
    (ha : ∀ v : S, ((G.localGroup v.val).component (G.indices S i v)).Unipotent (a v)) :
    G.height S i a = 1 := by
  apply Finset.prod_eq_one
  intro v _
  let := (G.component i).reductive.isAffineHom
  let := isAffine_of_isAffineHom (G.component i).G.X.hom
  apply Multiplicative.toAdd.injective
  change characterLog F (G.component i).G (ofPlace F _ v.val
    (((G.localization v.val).component i).toPlacePoints (a v))) = 0
  rw [characterLog_eq_zero_iff, mem_normOneSubgroup]
  intro χ
  rw [characterNorm_ofPlace]
  change placeNorm F v.val (characterUnits F _ χ _
    (((G.localization v.val).component i).toPlacePoints (a v))) = 1
  exact (congrArg (placeNorm F v.val) (((G.localization v.val).component i).character_eq_one
    (ha v) χ)).trans (map_one _)

theorem GlobalCentralTorus.unipotent_mem_domain (Z : GlobalCentralTorus G)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (k : G.Indices S) (a : G.ComponentPoints S k)
    (ha : ∀ v : S, ((G.localGroup v.val).component (k v)).Unipotent (a v)) :
    a ∈ Z.domain S k := by
  obtain ⟨i, rfl⟩ := G.onto S k
  change a ∈ Z.domain S (G.indices S i)
  rw [Z.domain_indices hS i]
  change G.height S i a ∈ Z.heightImage i
  rw [G.height_unipotent i a ha]
  exact Subgroup.one_mem _

/-- Regard a tuple of local unipotent points as a point of the central height domain. -/
def GlobalCentralTorus.unipotentPoint (Z : GlobalCentralTorus G)
    (hS : ∀ w : NumberField.InfinitePlace F, Sum.inl w ∈ S)
    (k : G.Indices S) (a : G.ComponentPoints S k)
    (ha : ∀ v : S, ((G.localGroup v.val).component (k v)).Unipotent (a v)) :
    Z.domain S k :=
  ⟨a, Z.unipotent_mem_domain hS k a ha⟩

end Langlands.Stabilization.Geometric
