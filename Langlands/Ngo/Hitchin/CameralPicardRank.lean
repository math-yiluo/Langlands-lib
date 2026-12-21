import Langlands.Ngo.Hitchin.CameralPicardDefect
import Langlands.Ngo.Hitchin.PicardKernelMaps
import Langlands.Ngo.Hitchin.PointedPicardAffineRank
import Langlands.Ngo.Hitchin.PicardModification
import Langlands.Ngo.Hitchin.FramingRank

/-! # Picard ranks on a geometric twisted cameral fibre -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
universe u v w z
open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard Langlands.AbelianScheme
open scoped Langlands.Ngo.Local

namespace Langlands.Ngo.Hitchin
attribute [local instance] finite_weylGroup

section Geometry
variable {Ω : Type u} [Field Ω] {Y : Over (Spec (.of Ω))} {J K : CommGroupScheme Y.left}

/-- Properness of the neutral component of the specified unframed model. -/
def ProperNeutralPicard (Q : UnframedPicardRepresentation Y K) : Prop :=
  ∃ (A : GroupScheme (Spec (.of Ω))) (i : A ⟶ Q.group.toGrp),
    IsRelativeIdentityComponent Q.group.toGrp i ∧ IsProper A.X.hom

/-- Forgetting a trivialization is a finite étale cover of the ordinary kernel
for the given smooth groups of classes. The maps are specified on all families. -/
def FiniteEtalePicardReduction (j : J ⟶ K) (P : UnframedPicardRepresentation Y J)
    (Q : UnframedPicardRepresentation Y K) : Prop :=
  ∀ e : P.group.toGrp ⟶ Q.group.toGrp,
    (∀ (T : Over (Spec (.of Ω))) (F : Bun Y J.toGrp T) (H : Bun Y K.toGrp T),
      FppfTorsor.Along ((GroupScheme.baseChange (family Y T).hom).map
        (CommGroupScheme.groupHom j)) F H → P.point F ≫ e.hom.hom = Q.point H) →
    ∀ (R : PicardKernelRepresentation Y j) (r : R.group.toGrp ⟶ kernel e),
      (∀ (T : Over (Spec (.of Ω))) (F : picardKernelFiber Y j T),
        R.point F ≫ r.hom.hom ≫ (kernelι e).hom.hom =
          P.point (PicardKernelRepresentation.underlying F)) →
      IsFinite r.hom.hom.left ∧ Etale r.hom.hom.left ∧ Surjective r.hom.hom.left

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) {C : Over X.left}
  (J₀ : CommGroupScheme C.left) {t : Spec (.of Ω) ⟶ Spec (.of k)}
  (p : Parameter X C (Over.mk t)) (x : Over.mk t ⟶ X)

/-- Reassociate the two pullbacks of the geometric curve, then use the canonical
comparison of the two pullbacks of the group. -/
abbrev onFramedTest (T : Over (Spec (.of Ω))) :=
  let S := Over.mk t
  let b := testCurveMap X p T
  let Y := Over.mk (projection X S)
  let e : Over.mk b.left ≅ family Y T :=
    Over.isoMk (family_isPullback X (testProjection S T)).flip.isoPullback
      (family_isPullback X (testProjection S T)).flip.isoPullback_hom_snd
  FppfTorsor.reindex (centralizer X J₀ p).toGrp e.hom ⋙
    FppfTorsor.changeGroupFunctor (FppfTorsor.groupComparison J₀.toGrp b)

/-- Geometry of the projection forgetting a frame. Its kernel admits an étale
map from the actual marking group. No equality of dimensions is assumed. -/
def HasFramingProjection (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t)))
    (centralizer X J₀ p)) (E : RigidifiedRepresentation X J₀ p x) : Prop :=
  ∃ f : E.group.toGrp ⟶ P.group.toGrp,
    (∀ (T : Over (Spec (.of Ω))) (F : rigidifiedFiber X J₀ p x T),
      ∃ G : Bun (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p).toGrp T,
        Nonempty ((onFramedTest X J₀ p T).obj G ≅ F.torsor) ∧
        E.point F ≫ f.hom.hom = P.point G) ∧
    IsAffineHom f.hom.hom.left ∧ (∃ n : ℕ, SmoothOfRelativeDimension n f.hom.hom.left) ∧
    ∃ q : (markedGroup X J₀ p x).toGrp ⟶ kernel f, Etale q.hom.hom.left

end Geometry

/-- Affine rank on a geometric fibre and the correction for a regular mark. -/
def CameralPicardRankStatement : Prop :=
  ∀ (k : Type u) [Field k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [QuasiCompact X.hom] [GeometricallyConnected X.hom]
    {ι : Type v} [Finite ι] {M : Type u} {N : Type z} [AddCommGroup M] [AddCommGroup N]
    [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Free ℤ N] [Module.Finite ℤ N]
    {P : RootDatum ι M N} [P.IsReduced] (β : P.Base), GoodCharacteristic k β →
  ∀ {Θ : Type w} [Group Θ] [Finite Θ] {ρ : EtaleRightTorsor X.left Θ} {act : Θ →* P.Aut}
    (B : ToralTwist X.hom ρ act) {δ : ToralDilation k P} (E : B.Dilation δ)
    (H : B.Weyl) (R : Over X.left) [IsFinite R.hom] [Etale R.hom]
    (s : ρ.F.obj (op R)) (F : DeckSections R H.group (weylAction act)),
    (∀ Z : Over X.left, Function.Bijective fun f : Z ⟶ R => ρ.F.map f.op s) →
    (∀ θ : Θ, ρ.F.map (F.deck θ).asIso.hom.op s =
      ρ.act s (LocallyConstant.const R.left θ⁻¹)) →
    (∀ w : P.weylGroup, F.coord w = H.chart s (ConstantFinite.point R w)) →
  ∀ (D : LineBundle X.left) (A : Over (Spec (.of k))) (a : Parameter X (E.twistedBase D) A)
    (σ : SchemeAction H.group (E.twistedSpace D)) (hπ : σ.IsInvariant (E.twistedCover D)),
    (∀ (Z : Over X.left) (r : LineFrame D Z) (w : Z ⟶ H.group.X) (x : Z ⟶ E.twistedSpace D),
      let τ := scalarTwist (Dilation.ofGm E.spaceAction) D
      τ.chart r (σ.act w x) = H.action.act w (τ.chart r x)) →
    letI : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
    let rs := E.twistedRegular D
    let U := regularBase X rs a
    let Δ := cameralDelta X rs a σ (E.twistedCover D) hπ R F (deckCharacterAction act)
    ∀ (J₀ : CommGroupScheme (E.twistedBase D).left) (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (b : Spec (.of Ω) ⟶ U.left),
      let p := FramedFibre.special rs a b
      let t := b ≫ U.hom
      let Y := Over.mk (projection X (Over.mk t))
      let J := testCentralizer X J₀ (regularParameter X rs a) (Over.mk b)
      ∀ (K : CommGroupScheme Y.left) (j : J ⟶ K),
        CameralPicardDiscs E p j → HasPicardDiscProduct X t j →
        ∀ (L : UnframedPicardRepresentation Y J) (Q : UnframedPicardRepresentation Y K),
          ProperNeutralPicard Q → FiniteEtalePicardReduction j L Q →
          Nonempty (PicardDefectComparison Y J (Δ Ω b)) ∧ HasPicardAffineRank Y J (Δ Ω b) ∧
          ∃ a₀ : ℕ, HasChevalleyRanks L.group a₀ (Δ Ω b) ∧
            ∀ (x : Over.mk t ⟶ X), mark X x (IsLocalRing.closedPoint Ω) ∈ regularOpen X rs p →
            ∀ E' : RigidifiedRepresentation X J₀ p x, HasFramingProjection X J₀ p x L E' →
              ∃ r : ℕ, SmoothOfRelativeDimension r (markedGroup X J₀ p x).X.hom ∧
                HasChevalleyRanks E'.group a₀ (r + Δ Ω b)

end Langlands.Ngo.Hitchin
