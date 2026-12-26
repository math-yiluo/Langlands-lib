import Langlands.Endoscopy.Cover.CoveredLGroup
import Langlands.Endoscopy.MW.MatrixCentre

/-! # Realizing the ordinary extension for the covered L-group -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.Cover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality MW
open GroupScheme.AlgebraicFundamentalGroup Parameter

attribute [local instance] geometricAffine

/-- The twisting construction in a closed matrix realization of the actual
    pinned dual. The central inclusion is prescribed on cocharacters. -/
def PinnedExtensionStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G),
    let h := hG.isConnectedReductive
    haveI := h.isAffineHom
    haveI := h.smooth
    (∃ d : GaloisPinningData F (AlgebraicClosure F) G, IsMaximalTorus d.inclusion) ∧
    ∀ (d : GaloisPinningData F (AlgebraicClosure F) G) (hd : IsMaximalTorus d.inclusion)
      (W : Type) [Group W] [TopologicalSpace W] [IsTopologicalGroup W] [T2Space W]
      (q : W →ₜ* Gal(AlgebraicClosure F/F)),
      let ρ := fundamentalGroupGalois F G (AlgebraicClosure F) h
      let p := torusFundamentalMap F (AlgebraicClosure F) d.torus hd.1 G h d.inclusion
      ∃ C : MatrixChart d q (Iso.refl G),
        IsClosed (C.L.group : Set (ComplexGL C.L.n × W)) ∧
        ∃ (S : GroupExtension C.L.dual C.L.group W) (A : DualExtension ρ q S),
          (∀ x, (S.inl x).val = (x.val,1)) ∧
          (∀ x, S.rightHom x = x.val.2) ∧
          (∀ w, (A.splitting w).val = (C.σ w,w)) ∧
          (∀ z, (A.center z).val = C.torusMatrix
            ((AnalyticDual.character ρ z).comp p.toLinearMap.toAddMonoidHom.toMultiplicative)) ∧
          ∀ t : TwoCocycle ρ, CoveredLGroup.Law A t

end Langlands.Endoscopy.Cover
