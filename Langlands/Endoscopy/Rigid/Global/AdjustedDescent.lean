import Langlands.Endoscopy.Rigid.Global.ModelDescent
import Langlands.Endoscopy.Rigid.Global.EndoscopicTorus

/-! # Local Galois invariance of the adjusted endoscopic element -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data
open Stabilization.Elliptic Stabilization.Geometric PlusDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type} [Field F] [NumberField F] {S : Langlands.Endoscopy.Global.Setting F}
  {D : S.Datum} (R : Langlands.Endoscopy.Global.Realization D)
  {v : Langlands.Global.Place F} (c : CentralAdjustment (D.localizeStandard v))

/-- The Galois form of the endoscopic L-group restricted to a completion. -/
abbrev localH (R : Langlands.Endoscopy.Global.Realization D) (v : Langlands.Global.Place F) :=
  R.galoisL.weilPullback (S.G.localization v).closure.res.toMonoidHom

/-- The adjusted element in the common ambient matrix space. -/
def adjustedMatrix : ComplexGL S.galoisL.n := c.element

/-- The adjustment centralizes the dual group of the realization. -/
theorem adjusted_commute (g : ComplexGL S.galoisL.n) (hg : g ∈ R.galoisL.dual) :
    adjustedMatrix c * g = g * adjustedMatrix c := by
  have hg' : g ∈ (D.localizeStandard v).dual := by
    change g ∈ (D.localize v).dual
    rwa [D.localize_dual v, ← R.dual_eq]
  exact c.fixed (g, 1) hg'

/-- The action of the local Weil group obtained from the realization fixes
this point of the dual center. -/
theorem adjusted_lifts (hm : adjustedMatrix c ∈ R.galoisL.dual) (w : S.Wv v) :
    ∃ g : ComplexGL S.galoisL.n, (g, S.localProjection v w) ∈ (localH R v).group ∧
      g * adjustedMatrix c * g⁻¹ = adjustedMatrix c := by
  have hz : adjustedMatrix c ∈ Data.center R.galoisL :=
    ⟨hm, Subgroup.mem_centralizer_iff.mpr fun g hg => (adjusted_commute R c g hg).symm⟩
  obtain ⟨s, -, hs⟩ := D.datum.split
  let x : ComplexGL S.galoisL.n := (s (S.localization v w)).1
  have hx : (x, S.localization v w) ∈ D.datum.group := by
    rw [show (x, S.localization v w) = s (S.localization v w) from
      Prod.ext rfl (hs _).2.symm]
    exact (hs _).1
  obtain ⟨g, hg, he⟩ := R.outer_centre _ hx
  refine ⟨g, ?_, ?_⟩
  · change (g, (S.G.localization v).closure.res (S.localProjection v w)) ∈ R.galoisL.group
    rw [← S.commutes]
    exact hg
  · have hcomm : adjustedMatrix c * x = x * adjustedMatrix c := c.fixed (x, w) hx
    have he' : x * adjustedMatrix c * x⁻¹ = g * adjustedMatrix c * g⁻¹ := he _ hz
    rw [← he', ← hcomm, mul_inv_cancel_right]

/-- The prescribed quotient torus coordinates determine a unique plus
character whenever their ordinary image is the adjusted matrix. -/
theorem existsUnique_adjusted {X : ReductiveObject (AtPlace F v)}
    (h : X.IsValid (AlgebraicClosure (AtPlace F v))) (a : CompatibleChoices X.q)
    (m : DualModel (AtPlace F v) X.G (localH R v)) (t : TorusDualPoints a.target)
    (ht : ordinaryPoint a m t = adjustedMatrix c) :
    ∃! s : ReductiveDualPlus h, modelCoordinates h a s = t := by
  have he : (localH R v).dual = R.galoisL.dual := dual_weilPullback _ _
  have hm : ordinaryPoint a m t ∈ (localH R v).dual :=
    (m.isDual a.source).2.1 ⟨_, rfl⟩
  rw [he, ht] at hm
  apply existsUnique_model h a m (S.localProjection v).toMonoidHom t _ (S.localDense v)
  · rw [ht]
    exact adjusted_lifts R c hm
  · rw [ht, he]
    exact adjusted_commute R c

end Langlands.Endoscopy.Rigid.Global
