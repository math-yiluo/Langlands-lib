import Langlands.Endoscopy.Rigid.Global.AdjointContinuity
import Langlands.Endoscopy.Rigid.Global.CoverCenters

/-! # Coherence for the simply connected derived cover

Kaletha, *Global rigid inner forms*, §4.3. The adjoint cocycle is constructed
from a representative, and the same global lift gives the twists at all places.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CoverDiagram

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Galois
open GroupScheme.GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type u} [Field F] [NumberField F] {ιF : PlaceEmbeddings F (AlgebraicClosure F)}
  {G H : GroupScheme (Spec (CommRingCat.of F))} (B : CoverDiagram G)
  {ψ : LocalGroupIso G H (pointTest F (AlgebraicClosure F))}
  (hH : IsConnectedReductive H) (hψ : IsGeometricInner ψ)
  (E : PExtension ιF) (W : LocalExtensions F)

/-- The choices in §4.3 over a fixed geometric inner isomorphism. -/
abbrev Family := CoherentTwists (hψ.representative B.quotient hH B.toGroup) B.scCenter E W

variable {E W}

/-- The finite central lifting argument applies to the actual cover. -/
theorem nonempty_family (ht : ThetaSurjectivityStatement.{u,u}) {S : Tower F}
    (hS : S.Admissible ιF) (hE : E.toClass.IsCanonical S) (hW : W.IsCanonical) :
    Nonempty (B.Family hH hψ E W) := by
  have hC := B.cover.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have := hC.isAffineHom
  have := hC.smooth
  exact CoherentTwists.nonempty B.isogeny.isCentral_kernelι B.scCenter_finite
    (B.scProjection_surjective _) (B.scProjection_kernel _) ht hS hE hW _

/-- The coherent family using the gerbe and local extensions selected by the canonical classes. -/
def canonicalFamily (hc : CanonicalClassStatement.{u}) (ht : ThetaSurjectivityStatement.{u,u})
    {S : Tower F} (hS : S.Admissible ιF) :
    B.Family hH hψ (canonicalGerbe hc hS) (canonicalLocals F) :=
  (B.nonempty_family hH hψ ht hS
    (by rw [PExtension.represents_iff.mp (canonicalGerbe_represents hc hS)]
        exact canonicalClass_spec hc hS) (canonicalLocals_spec F)).some

/-- The actual twist on the specified group at `v`. -/
def localTwist (t : B.Family hH hψ E W) (v : Place F) :
    RigidInnerTwist (W v) (baseChanged F (Completion v) G) (atCompletion v B.derivedCenterInGroup) :=
  t.twistAt B.square v

theorem localTwist_iso (t : B.Family hH hψ E W) (v : Place F) :
    (B.localTwist hH hψ t v).iso = completedIso ιF v ψ := rfl

theorem localTwist_cocycle (t : B.Family hH hψ E W) (v : Place F) :
    (B.localTwist hH hψ t v).cocycle = localSchemePush B.square (t.lift.atPlace (t.maps v)) := rfl

/-- Identity isomorphism on every test scheme. -/
def identityIso (G : GroupScheme (Spec (CommRingCat.of F))) :
    LocalGroupIso G G (pointTest F (AlgebraicClosure F)) :=
  ⟨fun _ => MulEquiv.refl _, fun _ _ _ => rfl⟩

omit [NumberField F] in
theorem identity_inner : IsGeometricInner (identityIso G) := by
  intro σ
  refine ⟨1, fun g => ?_⟩
  change σ • (σ⁻¹ • g) = 1 * g * 1⁻¹
  rw [smul_inv_smul, one_mul, inv_one, mul_one]

/-- The trivial family uses the unit global cocycle for any given localizing maps. -/
def trivialFamily (L : ∀ v, LocalizingMap v E (W v)) :
    B.Family B.cover.isConnectedReductive identity_inner E W where
  lift := ⟨1, by
    intro e
    have := B.cover.isConnectedReductive.isAffineHom
    change B.sc.affinePointsTarget B.scProjection _ 1 =
      (identity_inner.adjointCocycle B.quotient).val (E.proj e)
    rw [map_one]
    symm
    rw [← map_one (G.affinePointsTarget B.p (CommAlgCat.of F (AlgebraicClosure F)))]
    apply (identity_inner.adjointCocycle_eq_iff B.quotient).mpr
    intro g
    change E.proj e • ((E.proj e)⁻¹ • g) = 1 * g * 1⁻¹
    rw [smul_inv_smul, one_mul, inv_one, mul_one]⟩
  maps := L

theorem trivialFamily_sc (L : ∀ v, LocalizingMap v E (W v)) (v : Place F) :
    (B.trivialFamily L).lift.atPlace (L v) = Rigid.trivialRigidCocycle (W v) _ _ := by
  apply Subtype.ext
  apply Subtype.ext
  funext w
  exact map_one (localizePoint ιF v B.sc)

/-- With this choice there is equality to the standard local trivial twist. -/
theorem localTwist_trivialFamily (L : ∀ v, LocalizingMap v E (W v)) (v : Place F) :
    B.localTwist B.cover.isConnectedReductive identity_inner (B.trivialFamily L) v =
      RigidInnerTwist.trivial (W v) _ _ := by
  have he : completedIso ιF v (identityIso G) =
      (RigidInnerTwist.trivial (W v) (baseChanged F (Completion v) G)
        (atCompletion v B.derivedCenterInGroup)).iso := by
    unfold completedIso LocalGroupIso.baseChangeFamily RigidInnerTwist.trivial
    congr 1
    funext T a
    apply MulEquiv.ext
    intro g
    exact MulEquiv.symm_apply_apply (baseChangePointsEquiv (baseMap F (Completion v)) G T) g
  have hz : (B.trivialFamily L).lift.pushedAtPlace B.square (L v) =
      Rigid.trivialRigidCocycle (W v) _ _ := by
    unfold SchemeRigidLift.pushedAtPlace
    rw [B.trivialFamily_sc L v]
    apply Subtype.ext
    apply Subtype.ext
    funext w
    exact map_one ((baseChanged F (Completion v) B.sc).affinePointsTarget
      (atCompletion v B.toGroup) (CommAlgCat.of (Completion v) (AlgebraicClosure (Completion v))))
  unfold localTwist CoherentTwists.twistAt RigidInnerTwist.trivial
  congr 1

end Langlands.Endoscopy.Rigid.Global.CoverDiagram
