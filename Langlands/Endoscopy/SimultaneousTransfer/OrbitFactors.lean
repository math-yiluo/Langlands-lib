import Langlands.Endoscopy.SimultaneousTransfer.RowOrbits
import Langlands.Endoscopy.SimultaneousTransfer.CycleLabels

/-! The ratio and orbit invariance results for `CycleLabel` use row diagrams witnessed by a geometric
datum with `TransferFactor.Toral.IsTorusCorrespondence`. The definition of the relative
factor on the orbit quotient is independent of that witness. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped PointInstances

universe u w z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F]

theorem Auxiliary.geometric_project {H J : GroupScheme (Spec (CommRingCat.of F))}
    {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ) {p q : rationalPoints J}
    (h : geometricConjugate φ p q) : geometricConjugate θ (E.project p) (E.project q) := by
  obtain ⟨x, hx⟩ := (StableRepresentatives.geometricConjugate_iff φ p q).mp h
  refine (StableRepresentatives.geometricConjugate_iff θ _ _).mpr
    ⟨_, (E.projBar_conj x p).symm.trans ?_⟩
  rw [hx]
  exact (GaloisPointComparison.rationalExtend_map F (AlgebraicClosure F) E.π q).symm

theorem NormData.strong_geometric {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {θ : H ≅ H} (N : NormData α θ) {p q : rationalPoints H}
    (h : geometricConjugate θ p q) (hp : N.Strong p) : N.Strong q := by
  obtain ⟨r, ⟨t, x, y, hx, hy⟩, hr⟩ := hp
  obtain ⟨v, hv⟩ := h
  exact ⟨r, ⟨t, x, y * v, hx, by rw [TwistedSpace.conj_mul, hy, hv]⟩, hr⟩

namespace LocalFamily
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Z : LocalFamily.{u,w} F} {j k : Z.RowIndex}

/-- Every generator acts by a common scalar on the entire zero-extended factor. -/
theorem RowMove.factor (h : Z.RowMove j k) (compat : Z.Compatible) :
    ∃ a : ℂˣ, ∀ x, Z.factor k x = a.val * Z.factor j x := by
  obtain ⟨e, p, q, rfl, rfl, r, c, hp, hq⟩ := h
  let Y := Z.upper e
  let A := Z.main e
  have hc : Y.E.project (Y.E.includeCenter c) = 1 := by
    change Y.E.includeCenter c ∈ Y.E.project.ker
    rw [Y.S.action.kernel]
    exact ⟨c, rfl⟩
  have hg := Y.E.geometric_project hq
  rw [map_mul, hc, one_mul] at hg
  have hr : r ∈ A.N.rows Y.E := A.N.strong_geometric hg.symm q.property
  have changeLift (x : Regular Z.X.α) : Z.factor ⟨e, q⟩ x =
      ((Y.S.χ c)⁻¹ : ℂˣ).val * A.N.extend Y.E A.A.Δ r x.val := by
    have hv := A.A.law r q.val c hq 1 x.val
    rw [twistedSpace_conj_one, map_one, Units.val_one, mul_one] at hv
    exact hv
  rcases hp with rfl | ⟨s, hs, hpr⟩
  · exact ⟨_, changeLift⟩
  · refine ⟨(Y.S.χ c)⁻¹ * s.C.weight p.val.val r.val, fun x => ?_⟩
    rw [changeLift, (compat.top e s hs).extended hpr hr, Units.val_mul, mul_assoc]
    rfl

/-- The relative factor on two source points descends to the target orbit. -/
def relativeFactor (compat : Z.Compatible) (x y : Regular Z.X.α) : Quot Z.RowMove → ℂ :=
  Quot.lift (fun i => Z.factor i x * (Z.factor i y)⁻¹) fun _ _ h => by
    obtain ⟨a, ha⟩ := RowMove.factor h compat
    rw [ha, ha, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (Units.ne_zero a), one_mul]

namespace RowAt
variable [CharZero F] {p : Regular Z.X.α} {r b : Z.RowAt p}
  {χ ξ : ↥(Z.rationalClasses p) →* ℂˣ}

private theorem CycleLabel.ratio (hr : r.CycleLabel χ) {q : Regular Z.X.α}
    (hq : q.val ∈ Z.fiber r.index) {a : (Z.X.D.model p).ClassKernel}
    (ha : (Z.X.D.model p).RepresentsClass q.val a) :
    Z.factor r.index q * (Z.factor r.index p)⁻¹ = ((χ (Z.toClasses p a))⁻¹ : ℂˣ).val := by
  have hb := (Z.main r.index.1).A.ratio (r.pair q hq) (r.pair p r.mem)
  have he : Z.factor r.index q * (Z.factor r.index p)⁻¹ =
      ((r.roots q hq * (r.cycle q hq).deltaImp : ℂˣ) : ℂ) := by
    unfold factor NormData.extend
    rw [dite_eq_left hq, dite_eq_left r.mem, ← Units.val_inv_eq_inv_val, ← Units.val_mul]
    exact congrArg (fun u : ℂˣ => (u : ℂ)) hb
  rw [he, (hr.eval hq ha).1, one_mul, (hr.eval hq ha).2]

theorem CycleLabel.eq_of_orbit (hr : r.CycleLabel χ) (hb : b.CycleLabel ξ)
    (compat : Z.Compatible) (h : Z.rowOrbit r.index = Z.rowOrbit b.index) : χ = ξ := by
  apply MonoidHom.ext
  intro x
  obtain ⟨a, rfl⟩ := (Z.toClasses p).surjective x
  let R := Z.representatives r.index
  obtain ⟨i, rfl⟩ := (R.classEquiv (Z.X.D.model p) r.mem).surjective a
  have ha := R.classEquiv_spec (Z.X.D.model p) r.mem i
  have hi : i.val.val ∈ Z.fiber r.index := R.classes.mem i
  apply inv_injective
  apply Units.ext
  exact (hr.ratio hi ha).symm.trans ((congrArg (relativeFactor compat i.val p) h).trans
    (hb.ratio (r.same b ▸ hi) ha))

end RowAt
end LocalFamily
end Langlands.Endoscopy.SimultaneousTransfer
