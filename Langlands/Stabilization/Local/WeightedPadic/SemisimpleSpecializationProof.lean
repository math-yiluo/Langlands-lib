import Langlands.Stabilization.Local.WeightedPadic.CharacterReduction
import Langlands.Stabilization.Local.WeightedPadic.SpecializationCenter
import Langlands.Stabilization.Local.WeightedPadic.SpecializationCurves
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.Endoscopy.MW.PointedSpaceProof
import Langlands.BruhatTits.Unipotent.CocharacterContraction

/-! # Semisimple specialization in a rational twisted orbit closure -/

noncomputable section
open CategoryTheory AlgebraicGeometry LieAlgebra Module Filter Topology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
open GroupScheme GroupScheme.Unipotent Endoscopy.Weighted Endoscopy.SimultaneousTransfer
open scoped Endoscopy.Weighted.RationalLie Endoscopy.SimultaneousTransfer.PointInstances
open Endoscopy.MW.OriginChange

namespace Specialization
variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
local notation "L" => Additive (lieKernel G F)

private theorem factor_ad (α : G ≅ G) {p s g : rationalPoints G}
    (hp : s * rationalPoints.map α.hom g = p) (x : L) :
    adjointDifferential α p x = adjointDifferential α s (g • x) := by
  have ha : (adjointAt α p).hom = (G.innerIso g).hom ≫ (adjointAt α s).hom := by
    rw [← hp, adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom,
      ← Category.assoc, ← Category.assoc, innerIso_hom_comp]
    rfl
  rw [adjointDifferential, ha, Lie.targetMapLinear_comp, LinearMap.comp_apply, inner_action]
  rfl

omit [IsAffineHom G.X.hom] in
private theorem fixed_mul (α : G ≅ G) (s x : rationalPoints G)
    (hx : rationalPoints.map (adjointAt α s).hom x = x) :
    x * s = s * rationalPoints.map α.hom x := by
  have h : s * rationalPoints.map α.hom x * s⁻¹ = x := (mapRat α s x).symm.trans hx
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

set_option maxHeartbeats 800000 in
private theorem orbit_curve (α : G ≅ G) (s : rationalPoints G) {h e f : L}
    (ht : IsSl2Triple h e f) (he : adjointDifferential α s e = e)
    (hf : adjointDifferential α s f = f) (E : F → rationalPoints G)
    (hE : ∀ t g, IsLieExponential G (t • e) g ↔ E t = g) {t : F} (ht0 : t ≠ 0) :
    ∃ y, (rationalTwist α).conj y (s * rationalPoints.map α.hom (E 1)) = E (t ^ 2) * s := by
  obtain ⟨x, hx, hxe⟩ := scale ht (adjointAt α s) he hf ht0
  have hex (r : F) := (hE r (E r)).mpr rfl
  have hfix : rationalPoints.map (adjointAt α s).hom (E (t ^ 2)) = E (t ^ 2) := by
    have ha := (hex (t ^ 2)).map (adjointAt α s).hom
    change Lie.targetMapLinear (adjointAt α s).hom F e = e at he
    rw [map_smul, he] at ha
    exact ((hE _ _).mp ha).symm
  have hconj : x * E 1 * x⁻¹ = E (t ^ 2) := by
    have ha := (hex 1).map (G.innerIso x).hom
    rw [one_smul, inner_action, hxe, rationalPoints.map_apply, comp_innerIso_hom,
      constantPoint_self] at ha
    exact ((hE _ _).mp ha).symm
  refine ⟨x⁻¹, ?_⟩
  change (x⁻¹)⁻¹ * (s * rationalPoints.map α.hom (E 1)) * rationalPoints.map α.hom x⁻¹ = _
  rw [inv_inv, ← mul_assoc x, fixed_mul α s x hx, mul_assoc s, mul_assoc s,
    ← map_mul, ← map_mul, hconj, fixed_mul α s _ hfix]

set_option maxHeartbeats 1000000 in
theorem specialize (α : G ≅ G) (p : rationalPoints G) (S : L ≃ₗ⁅F⁆ L) {h e f : L} {d : ℕ}
    (hS : End.IsSemisimple S.toLinearEquiv.toLinearMap) (ht : IsSl2Triple h e f)
    (he : S e = e) (hf : S f = f) (hd : (ad F L e) ^ d = 0)
    (ha : adjointDifferential α p = S.toLinearEquiv.toLinearMap * uexp F d (ad F L e)) :
    ∃ s ∈ closure (Set.range fun x => (rationalTwist α).conj x p),
        (adjointDifferential α s).IsSemisimple := by
  obtain ⟨E, hc, h0, hE⟩ := exponential_curve ht
  let s := p * (rationalPoints.map α.hom (E 1))⁻¹
  have hp : s * rationalPoints.map α.hom (E 1) = p := inv_mul_cancel_right _ _
  have hs : adjointDifferential α s = S.toLinearEquiv.toLinearMap := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (Lie.targetEquiv (G.innerIso (E 1)) F).surjective y
    change adjointDifferential α s (Lie.targetMapLinear (G.innerIso (E 1)).hom F x) =
      S.toLinearEquiv.toLinearMap (Lie.targetMapLinear (G.innerIso (E 1)).hom F x)
    rw [inner_action, ← factor_ad α hp, ha, End.mul_apply]
    have hx := exponential_ad ht ((hE 1 _).mpr rfl) (d := d) (by rwa [one_smul]) x
    rw [one_smul] at hx
    rw [hx]
  refine ⟨s, ?_, hs.symm ▸ hS⟩
  obtain ⟨r, hr⟩ := BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero (F := F)
  have hlim : Tendsto (fun n : ℕ => E (((r : F) ^ n) ^ 2) * s) atTop (𝓝 s) := by
    have hu := (hc.tendsto _ |>.comp (hr.pow 2)).mul_const s
    simpa only [Function.comp_def, zero_pow (by decide : 2 ≠ 0), h0, one_mul] using hu
  apply mem_closure_of_tendsto hlim
  refine Eventually.of_forall fun n => ?_
  rw [← hp]
  exact orbit_curve α s ht (hs.symm ▸ he) (hs.symm ▸ hf) E hE (pow_ne_zero n r.ne_zero)

end Specialization

set_option maxHeartbeats 800000 in
theorem semisimpleSpecialization : SemisimpleSpecialization := by
  intro F _ _ _ _ _ G _ _ _ hG α hα p
  let a := adjointAt α p
  let A : Additive (lieKernel G F) ≃ₗ⁅F⁆ Additive (lieKernel G F) :=
    { Lie.targetEquiv a F with map_lie' := fun {x y} => Lie.targetMapLinear_lie a.hom x y }
  have hred : HasCentralRadical F (Additive (lieKernel G F)) :=
    Lie.hasCentralRadical_of_isConnectedReductive G hG
  rcases Specialization.jordan_triple A hred.radical_eq_center
      (Specialization.periodic_center hG a (finiteOrder α p hα)) with hs | ht
  · refine ⟨p, subset_closure ⟨1, ?_⟩, hs⟩
    change (1 : rationalPoints G)⁻¹ * p * rationalPoints.map α.hom 1 = p
    rw [inv_one, one_mul, map_one, mul_one]
  · obtain ⟨S, h, e, f, d, hS, htr, he, hf, hd, ha⟩ := ht
    exact Specialization.specialize α p S hS htr he hf hd ha

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion
