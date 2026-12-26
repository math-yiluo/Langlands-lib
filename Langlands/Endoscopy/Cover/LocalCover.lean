import Langlands.Endoscopy.Cover.RationalLift
import Langlands.Endoscopy.TorusLLC.Statement
import Langlands.Endoscopy.TorusLLC.Family

/-! # Local covers from the normalized ordinary torus correspondence -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.Endoscopy.Cover

open _root_.AlgebraicGeometry GroupScheme LocalDuality TorusLLC
open GroupScheme.AlgebraicFundamentalGroup

universe l

section
variable {F : Type} [Field F] [TopologicalSpace F] [CharZero F]
  {W : Type} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {q : W →ₜ* Gal(AlgebraicClosure F/F)} {r : Reciprocity q}
  (N : NormalizedFamily q r)

/-- Use the same normalized correspondence for every torus. The only
    additional datum for one torus is bounded cochain lifting. -/
def localInput (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (h : BoundedCochainLifting (torusAction F (AlgebraicClosure F) T) q) :
    TorusInput (torusAction F (AlgebraicClosure F) T) q (TorusPoints F T) :=
  ⟨N.correspondence T hT,N.ordinary T hT,h⟩

/-- A single covering extension for all maximal tori in a fixed presentation. -/
def CommonCover (G : GroupScheme (Spec (CommRingCat.of F))) (h : IsConnectedReductive G)
    (a : Choice F G) {H : Type} [Group H] [TopologicalSpace H]
    (P : TorusPresentation (TorusPoints F a.scTorus) H (ReductivePoints F G) (TorusPoints F a.torus))
    (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker) (hP : IsAdmissiblePresentation F G a P e) : Prop :=
    ∀ (dT : BoundedCochainLifting (torusAction F (AlgebraicClosure F) a.torus) q)
      (dU : BoundedCochainLifting (torusAction F (AlgebraicClosure F) a.scTorus) q),
      let L := localInput N a.torus a.isMaximal.1 dT
      let J := localInput N a.scTorus a.scPreimage_isTorus dU
      let f := scLatticeMap F (AlgebraicClosure F) G a
      let t : TorusPoints F a.scTorus →ₜ* TorusPoints F a.torus := ⟨P.torusMap,hP.2.2.2.2.1⟩
      ∃ σ, IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc t L.ordinary L.lifting σ ∧
        ∃ hσ : (L.fullRow f).rightHom.comp σ = P.torusMap,
        let E := P.extension (L.fullRow f) σ hσ
        let z := barToPseudo F (AlgebraicClosure F) G h a
        HasBothCovers E ((P.scLift (L.fullRow f) σ hσ).comp e.toMonoidHom)
          (derivedPointsMap F G a) z ∧
        ∃ hc : E.inl.range ≤ Subgroup.center _,
        ∀ b : Choice F G, ∃ (R : CommGroupScheme (Spec (CommRingCat.of F))) (hR : IsTorus R.toGrp),
        ∀ (dR : BoundedCochainLifting (torusAction F (AlgebraicClosure F) R) q)
          (dS : BoundedCochainLifting (torusAction F (AlgebraicClosure F) b.torus) q),
          let V := localInput N R hR dR
          let I := localInput N b.torus b.isMaximal.1 dS
          let c := latticeProjection F (AlgebraicClosure F) G h a
          let p := latticeProjection F (AlgebraicClosure F) G h b
          let d := maximalInclusion F G b
          ∃ D : PreimageTorus P d f c p L J V I,
            MaximalTorusLiftAt P d f c p L J V I D σ hσ (latticeProjection_sc F (AlgebraicClosure F) G h a) hc ∧
            DirectPushouts.{l} I.row I.central (changeKernel E hc z) (torusKernelHom p) d

/-- One splitting of the presentation works for every second maximal torus.
    Naturality and the preimage diagrams are included in the construction. -/
def LocalLifts (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G)
    (a : Choice F G) : Prop :=
  ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H),
    IsTopologicalGroup H ∧ T2Space H ∧ LocallyCompactSpace H ∧
    ∃ (P : TorusPresentation (TorusPoints F a.scTorus) H (ReductivePoints F G) (TorusPoints F a.torus))
      (e : ReductivePoints F a.cover ≃ₜ* P.torus.ker) (hP : IsAdmissiblePresentation F G a P e),
      CommonCover.{l} N G hG.isConnectedReductive a P e hP

/-- Both the torus correspondence for finite covers and the simultaneous
    maximal-torus lifts use the family normalized by `r`. -/
def LocalCoverAt (q : W →ₜ* Gal(AlgebraicClosure F/F)) (r : Reciprocity q) : Prop :=
  ∃ N : NormalizedFamily q r,
    (∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
        (hd : BoundedCochainLifting (torusAction F (AlgebraicClosure F) T) q),
      TorusCoverAt (torusAction F (AlgebraicClosure F) T) q (N.correspondence T hT)
        (N.ordinary T hT) hd) ∧
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsQuasiSplit G),
      (∃ a : Choice F G, IsAdmissibleChoice F G a) ∧
      ∀ a : Choice F G, IsAdmissibleChoice F G a → LocalLifts.{l} N G hG a

end

/-- Reduction to the ordinary torus correspondence at the local Weil
    projections, with bounded cochain lifting explicit for each torus. -/
def LocalCoverStatement : Prop :=
  TorusLLCStatement →
    (∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
      [CharZero F], ∃ r : Reciprocity (nonarchProjection F), IsGeometricReciprocity F r ∧
        LocalCoverAt.{l} (nonarchProjection F) r) ∧
    LocalCoverAt.{l} MW.realWeilProjection realReciprocity ∧
    LocalCoverAt.{l} complexProjection complexReciprocity

end Langlands.Endoscopy.Cover
