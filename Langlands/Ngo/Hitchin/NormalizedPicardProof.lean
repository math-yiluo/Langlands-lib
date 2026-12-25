import Langlands.Ngo.Hitchin.NormalizedPicardStabilizer
import Langlands.Ngo.Hitchin.SmoothNorm
import Langlands.Ngo.Hitchin.GroupPowers

/-! # The premise applied to the normalized fixed torus -/

noncomputable section
universe u d e w

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

open ComponentDeck

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

/-- A natural number invertible in `k` is invertible in the global sections of
every scheme over `k`. -/
theorem isUnit_natCast_top {k : Type u} [Field k] (Y : Over (Spec (.of k))) {n : ℕ}
    (hn : IsUnit (n : k)) : IsUnit (n : Γ(Y.left, ⊤)) := by
  have h0 : IsUnit (n : Γ(Spec (.of k), ⊤)) := by
    simpa using hn.map (Scheme.ΓSpecIso (.of k)).inv.hom
  simpa using h0.map Y.hom.appTop.hom

/-- The fibre curve inherits the curve properties from `X`, the fixed group is
affine and smooth, and the premise applies. -/
theorem normalizedProperNeutralAtStabilizer :
    NormalizedProperNeutralAtStabilizerStatement.{u, d, e, w} := by
  intro hP B X T C P H D _ Λ M N _ _ R δ π F α hπ k _ _ s a t r L A I _ _ J K V _ _ _ _
    E U b Q _ _ _ hc hn hF
  let Y₀ : Over (Spec (.of k)) := Over.mk (Hitchin.projection X (Over.mk s))
  have : SmoothOfRelativeDimension 1 Y₀.hom :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.fst s X.hom))
  have : GeometricallyConnected Y₀.hom :=
    inferInstanceAs (GeometricallyConnected (pullback.fst s X.hom))
  have : IsProper Y₀.hom := inferInstanceAs (IsProper (pullback.fst s X.hom))
  have : IsAffineHom K.X.hom := U.affine
  have : Smooth K.X.hom := U.smooth
  have h1 : IsUnit (Fintype.card L.2 : Γ(Y₀.left, ⊤)) := isUnit_natCast_top Y₀ hn
  have hs : Smooth (Q.fixedGroup (A.fixedAction δ E U b)).X.hom :=
    Q.fixedGroup_smooth (A.fixedAction δ E U b) h1
  have ha : IsAffineHom (Q.fixedGroup (A.fixedAction δ E U b)).X.hom :=
    PowerCoordinates.fixed_affine Q (A.fixedAction δ E U b)
  exact hP Y₀ A.projection.left hc E U b A.deck
    ((cameralRepresentation δ).comp L.2.subtype) Q hn ha hs hF

end Langlands.Ngo.Hitchin
