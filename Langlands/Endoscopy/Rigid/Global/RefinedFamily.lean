import Langlands.Endoscopy.Rigid.Global.EndoscopicCenterStatement
import Langlands.Endoscopy.Rigid.Global.DecompositionDescent

/-! # A common lift and the family of refined endoscopic elements -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative Galois
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data
open Stabilization.Elliptic Stabilization.StandardModel PlusDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

variable {F : Type} [Field F] [NumberField F] {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} (R : Langlands.Endoscopy.Global.Realization D)
  {B : CoverDiagram S.twist.star.G} {a : CompatibleChoices B.p}
  (l : CommonLift D S.dualModel a) (b : Choice F R.group.G)

local notation "K" => AlgebraicClosure F

/-- Global choices shared by all places, including a single quotient of the
endoscopic group and a comparison inside its dual group. -/
structure RefinedFamily where
  x : ComplexGL S.galoisL.n
  mem : x ∈ R.galoisL.dual
  e : b.lattice K ≃ₗ[ℤ] a.source.lattice K
  compare : ∀ t : TorusDualPoints a.source, R.dualModel.embed b (t.comp e.toLinearMap.toAddMonoidHom.toMultiplicative) =
    x * l.endoscopicTorus t * x⁻¹
  center : EndoscopicCenter B a R.group b e

namespace RefinedFamily

theorem nonempty (h : EndoscopicCenterStatement) : Nonempty (RefinedFamily R l b) := by
  obtain ⟨x, hx, e, he⟩ := l.exists_global_comparison R b
  have hx' : x ∈ R.galoisL.dual := by rw [R.dual_eq]; exact hx
  have hg : x * l.g⁻¹ ∈ S.galoisL.dual := by
    refine S.galoisL.dual.mul_mem ?_ (S.galoisL.dual.inv_mem l.mem)
    rw [← S.dual_eq_galois]
    exact R.dual_le hx'
  obtain ⟨_, _, _, hz⟩ := h F S D R B
  obtain ⟨Z, _⟩ := hz a b e (x * l.g⁻¹) hg (by
    intro t
    rw [he, l.endoscopicTorus_apply, mul_inv_rev, inv_inv]
    simp only [mul_assoc])
  exact ⟨x, hx', e, he, Z⟩

/-- Starting with an arbitrary diagram over the quasi-split group, choose
all the global data before making any local central adjustments. -/
theorem exists_global (B : CoverDiagram S.twist.star.G)
    (hss : MatrixSemisimpleMaximalTorusStatement) (h : EndoscopicCenterStatement) :
    ∃ (a : CompatibleChoices B.p) (l : CommonLift D S.dualModel a),
      Nonempty (RefinedFamily R l b) := by
  obtain ⟨a⟩ := compatibleChoices_nonempty B.quotient.isConnectedReductive
    B.quotient.isAdjoint.isSemisimple.isConnectedReductive B.p
  obtain ⟨l⟩ := CommonLift.nonempty D S.dualModel a B.quotient hss
  exact ⟨a, l, nonempty R l b h⟩

variable {R l b} (P : RefinedFamily R l b) {v : Place F}
  {c : CentralAdjustment (D.localizeStandard v)} (r : l.LocalFactors c)

/-- The point `(s_sc · ẏ'_v, y''_v)` on the global quotient torus. -/
def barPoint : TorusDualPoints P.center.choices.target :=
  (l.sc * r.parts.sc).comp ((LinearMap.fst ℤ _ _).comp P.center.extend).toAddMonoidHom.toMultiplicative *
    r.parts.connected.comp ((LinearMap.snd ℤ _ _).comp P.center.extend).toAddMonoidHom.toMultiplicative

theorem barPoint_apply (u : P.center.choices.target.lattice K) :
    P.barPoint r (ofAdd u) = (l.sc * r.parts.sc) (ofAdd (P.center.extend u).1) *
      r.parts.connected (ofAdd (P.center.extend u).2) := rfl

theorem barPoint_pull :
    (P.barPoint r).comp (latticeMap («K» := K) P.center.choices.torusMap).toAddMonoidHom.toMultiplicative =
      r.projected.comp P.e.toLinearMap.toAddMonoidHom.toMultiplicative := by
  apply MonoidHom.ext
  intro y
  change P.barPoint r (ofAdd (latticeMap P.center.choices.torusMap y.toAdd)) = _
  rw [barPoint_apply, P.center.extend_map]
  rfl

theorem barPoint_image : ordinaryPoint P.center.choices R.dualModel (P.barPoint r) =
    adjustedMatrix c := by
  have hp : l.endoscopicTorus r.projected = adjustedMatrix c := by
    rw [l.endoscopicTorus_apply, r.projected_image, ← mul_assoc, inv_mul_cancel_left,
      inv_mul_cancel_right]
    rfl
  unfold ordinaryPoint
  rw [P.barPoint_pull]
  refine (P.compare r.projected).trans ?_
  rw [hp, ← adjusted_commute R c P.x P.mem, mul_inv_cancel_right]

/-- Existence and uniqueness in the local dual plus group, with the
coordinates prescribed before passing to components. -/
theorem existsUnique_refinement :
    ∃! s : ReductiveDualPlus (completedReductivePair_valid P.center.pair v P.center.valid),
      placeCoordinates (settingEmbeddings S) P.center.valid P.center.choices v s = P.barPoint r :=
  existsUnique_adjusted_place R c P.center.valid P.center.choices R.dualModel _ (P.barPoint_image r)

/-- Refined local element in the preimage of the fixed dual center. -/
def refinement : ReductiveDualPlus (completedReductivePair_valid P.center.pair v P.center.valid) :=
  (P.existsUnique_refinement r).exists.choose

theorem refinement_coordinates :
    placeCoordinates (settingEmbeddings S) P.center.valid P.center.choices v (P.refinement r) =
      P.barPoint r := (P.existsUnique_refinement r).exists.choose_spec

/-- For arbitrary local trivializations the same global choices suffice at every place. -/
theorem exists_family (c : ∀ v, CentralAdjustment (D.localizeStandard v)) :
    ∃ s : ∀ v, ReductiveDualPlus (completedReductivePair_valid P.center.pair v P.center.valid),
      ∀ v, ∃ r : l.LocalFactors (c v),
        placeCoordinates (settingEmbeddings S) P.center.valid P.center.choices v (s v) =
          P.barPoint r := by
  let r := fun v => Classical.choice (l.localFactors_nonempty (c v) B.quotient)
  exact ⟨fun v => P.refinement (r v), fun v => ⟨r v, P.refinement_coordinates (r v)⟩⟩

end RefinedFamily

end Langlands.Endoscopy.Rigid.Global
