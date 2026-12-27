import Langlands.Endoscopy.Weighted.ShiftedTwistedTorus

/-! # Lifting a shifted orbit into the preimage of a Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard CentralProjection GeometricLie StableOrbit GaloisPointComparison
open Principal LeviCoverIndexProof TorusAbelianization CocharacterComplex TwistedConjugacy
open GeometricIntegralForms LatticeExponential Multiplicative _root_.CategoryTheory.Limits
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace ShiftedClass.TorusPlacement
variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {p : DiagramPinned F K} {X : p.lie} {B : ShiftedClass p X}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : B.n.group ⟶ G}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {d : LieOrbitFactor (GeometricLie.Points K p.group) (extend K p.group X)
    (GeometricLie.Points K T.toGrp)}
  {P : B.TorusPlacement i} (A : UpperTorus T d)
  {C D : GroupScheme (Spec (CommRingCat.of F))} {δ : D ⟶ G} {q : C ⟶ D}
  (h : IsSimplyConnectedDerivedCover δ q) (f : p.group ⟶ C)
  (hsq : f ≫ q ≫ δ = B.D.f ≫ i)
  {M : GroupScheme (Spec (CommRingCat.of F))} {m : M ⟶ G} {j : B.n.group ⟶ M}
  (hj : j ≫ m = i)

/-- The upper group maps into the preimage of the Levi in the full cover. -/
def leviLift : p.group ⟶ subgroupIntersection (q ≫ δ) m :=
  Limits.pullback.lift f (B.D.f ≫ j) (by rw [hsq, Category.assoc, hj])

theorem leviLift_fst : leviLift f hsq hj ≫ subgroupIntersectionFst (q ≫ δ) m = f :=
  Limits.pullback.lift_fst _ _ _

theorem leviLift_snd : leviLift f hsq hj ≫ subgroupIntersectionSnd (q ≫ δ) m = B.D.f ≫ j :=
  Limits.pullback.lift_snd _ _ _

set_option backward.isDefEq.respectTransparency false

variable {t : P.T.toGrp ⟶ M} (ht : t ≫ m = P.t)

/-- The torus used for the full covering complex, viewed in the preimage Levi. -/
def leviTorus : (P.choice h).scTorus.toGrp ⟶ subgroupIntersection (q ≫ δ) m :=
  Limits.pullback.lift (P.choice h).scInclusion
    (CommGroupScheme.groupHom (P.choice h).scToTorus ≫ t) (by
      rw [Category.assoc, ht]
      exact subgroupIntersection_condition (q ≫ δ) P.t)

theorem leviTorus_fst : leviTorus h ht ≫ subgroupIntersectionFst (q ≫ δ) m =
    (P.choice h).scInclusion := Limits.pullback.lift_fst _ _ _

theorem leviTorus_snd : leviTorus h ht ≫ subgroupIntersectionSnd (q ≫ δ) m =
    CommGroupScheme.groupHom (P.choice h).scToTorus ≫ t := Limits.pullback.lift_snd _ _ _

variable [CharZero F] [IsAlgClosure F K]

/-- The restriction of the upper lift to its torus is the kernel inclusion
    followed by the map of the covering torus into the preimage Levi. -/
theorem leviLift_restrict (hm : IsClosedSubgroup m) :
    CommGroupScheme.groupHom (P.intoPreimage A h f hsq) ≫ leviTorus h ht =
    A.u ≫ leviLift f hsq hj := by
  have := (isClosedSubgroup_subgroupIntersectionFst (q ≫ δ) hm).mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono (subgroupIntersectionFst (q ≫ δ) m).hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom]
  rw [Category.assoc, leviTorus_fst, Category.assoc, leviLift_fst]
  congr 2
  exact Limits.pullback.lift_fst _ _ _

namespace Twist
variable (R : P.Twist) {J Y : Type} [Group J] [MulAction (K ≃ₐ[F] K) Y] {H : TwistedSpace J Y}
  {ρ : GeometricLie.Points K (subgroupIntersection (q ≫ δ) m) →* J}
  (U : PinnedTorus (GeometricIntegralForms.points K (R.twisted h)) H ρ)
  (hs : U.sc = GroupScheme.affinePointsTarget (P.choice h).scTorus.toGrp (leviTorus h ht) (CommAlgCat.of F K))

/-- Embed the orbit into the preimage Levi while using the full torus complex. -/
def leviEmbedding (hm : IsClosedSubgroup m) : OrbitEmbedding d U where
  incl := p.group.affinePointsTarget (leviLift f hsq hj) (CommAlgCat.of F K)
  equivariant σ g := (conjugate_comp (leviLift f hsq hj) σ g).symm
  j := kernelPoints K (R.killed A h f hsq)
  restrict a := by
    rw [hs]
    change ((d.e a) ≫ (CommGroupScheme.groupHom (P.intoPreimage A h f hsq)).hom.hom) ≫
      (leviTorus h ht).hom.hom = a.val ≫ (leviLift f hsq hj).hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, leviLift_restrict A h f hsq hj ht hm,
      Grp.comp_hom_hom, ← Category.assoc]
    rw [A.coord, d.e.symm_apply_apply]

end Twist
end ShiftedClass.TorusPlacement
end Langlands.Endoscopy.Weighted
