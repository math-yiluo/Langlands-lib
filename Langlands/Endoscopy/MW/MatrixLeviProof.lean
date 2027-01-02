import Langlands.Endoscopy.MW.MatrixLevi
import Langlands.Endoscopy.MW.MatrixDominantProof
import Langlands.Endoscopy.MW.PinnedLeviProof
import Langlands.Endoscopy.MW.DualFaceProof
import Langlands.Endoscopy.MW.DualFaceActionProof
import Langlands.Endoscopy.MW.MatrixPinningProof
import Langlands.Stabilization.Elliptic.DualModel.Connected

/-! # Rational Levi realization of a matrix commutant -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Elliptic.QuasiSplitRealization
open Langlands.Stabilization.Elliptic.DualModelConstruction

namespace Langlands.Endoscopy.MW
open Generic Parameter Ngo LocalDuality Weighted TransferFactor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

theorem matrixLevi : MatrixLeviStatement := by
  intro F _ _ p hp W _ q hq L hL i hi C hc
  obtain ⟨R,x,hR,hr,he,hx,hfix,hl⟩ := matrixDominant p.pin q hq L hL i hi hc
  have hch : p.RationalChamber := fun σ => (p.pin.starAction_eq_galoisAction σ (hp.1 σ)).symm
  obtain ⟨ν,hν,hνfix,hzero,A,hA,hqA,ha,hf,d,hd,f,hfA,hpar⟩ :=
    pinnedLevi p hch x hx hfix
  let r : DiagramPinned F (AlgebraicClosure F) := { group := A.M, pin := d }
  obtain ⟨j,_,hj,hcentral,_,_,htor⟩ := dualFace f x hzero
  obtain ⟨hS,hs,hact⟩ := dualFaceAction f x j hj hcentral htor R hR
  let S := R.restrict j
  rw [he, hr] at hs
  rw [he] at hact
  have hs' : S.rationalMatrix.range = C.comap (MonoidHom.inl (ComplexGL L.n) W) := hs
  have hconnected : IsConnected {g | (g, (1 : W)) ∈ C} := by
    have hG := (complexPin r.datum).isConnectedReductive
    have := hG.smooth
    have := hG.connectedSpace
    have := hG.isAffineHom
    have : IsAffine (complexDual r.datum).X.left := isAffine_of_isAffineHom (complexDual r.datum).X.hom
    change _root_.IsConnected (C.comap (MonoidHom.inl (ComplexGL L.n) W) : Set (ComplexGL L.n))
    rw [← hs']
    exact isConnected_range_rationalMatrix S
  let M : MatrixLGroup W := ⟨L.n, C, hconnected⟩
  have hsmall : ∀ w, ∃ g, (g, w) ∈ C ∧
      Implements S g (dualPinnedAction r.datum (pinningStar d (q w))) := by
    intro w
    obtain ⟨g,hg,hgact⟩ := hl w
    obtain ⟨hgc,y,hy⟩ := hact (q w) (hfix _) g hgact
    have hym : (S.rationalMatrix y, (1 : W)) ∈ C := by
      change S.rationalMatrix y ∈ C.comap (MonoidHom.inl (ComplexGL L.n) W)
      rw [← hs']
      exact ⟨y, rfl⟩
    refine ⟨_, ?_, hy⟩
    simpa only [Prod.mk_mul_mk, one_mul] using C.mul_mem hym (show (g,w) ∈ C from ⟨hg,hgc⟩)
  exact ⟨hconnected, R,x,ν, ⟨hR, hr, hl, matrixPinning p.pin hp q L R hR hr hl⟩,
    he,hx,hfix,hν,hνfix,hzero,A,hA,hqA,ha,hf,d,hd,f,j,hfA,hpar,hj,hcentral,
    ⟨hS,hs',hsmall,matrixPinning d hd q M S hS hs' hsmall⟩,htor⟩

end Langlands.Endoscopy.MW
