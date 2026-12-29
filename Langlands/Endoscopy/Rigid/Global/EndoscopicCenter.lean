import Langlands.Endoscopy.Rigid.Global.DerivedKernel
import Langlands.Endoscopy.Rigid.Global.EndoscopicTorus
import Langlands.GroupScheme.NormalQuotientExistenceProof
import Langlands.GroupScheme.Reductive.CentralQuotientReductiveProof

/-! # Quotient of the realizing endoscopic group by the derived center -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.AlgebraicFundamentalGroup Generic Parameter Data
open Stabilization.Elliptic Stabilization.Geometric QuotientCoordinates DualTorusLift
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 180000

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (B : CoverDiagram G) (a : CompatibleChoices B.p) (H : Component F) (b : Choice F H.G)
  (e : b.lattice (AlgebraicClosure F) ≃ₗ[ℤ] a.source.lattice (AlgebraicClosure F))

local notation "K" => AlgebraicClosure F
local notation "C" => CommAlgCat.of F K

/-- A copy of the derived center in the endoscopic group. The comparison
specifies the image of each geometric point, using torsion in the matched tori. -/
structure EndoscopicCenter where
  z : kernel (B.d ≫ B.p) ⟶ H.G
  closed : IsClosedSubgroup z
  central : IsCentral z
  agrees : ∀ (x : b.lattice K) (ξ : Kˣ), IsOfFinOrder ξ →
    ∀ u : affinePoints (kernel (B.d ≫ B.p)) (C),
      affinePointsTarget _ b.inclusion (C) (cocharacterEval x ξ) = affinePointsTarget _ z (C) u ↔
      affinePointsTarget _ a.source.inclusion (C) (cocharacterEval (e x) ξ) =
        affinePointsTarget _ B.derivedCenterInGroup (C) u

namespace EndoscopicCenter

variable {B a H b e} (Z : EndoscopicCenter B a H b e)

/-- The affine fppf quotient by this copy of the derived center. -/
def quotientData : Σ Q : GroupScheme (Spec (CommRingCat.of F)), {q : H.G ⟶ Q //
    IsAffineHom Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range Z.z) q} := by
  have := H.reductive.smooth
  exact normalSubgroupQuotientData Z.z H.reductive.isAffineHom inferInstance Z.closed
    (SubgroupFunctor.isNormal_of_le_center ((isCentral_iff_range_le_center _).mp Z.central))

/-- The pair `[Z_der → H]` with the derived cover of the original realization. -/
def pair : ReductiveObject F where
  Z := kernel (B.d ≫ B.p)
  G := H.G
  Gbar := Z.quotientData.1
  D := H.der
  Gsc := H.sc
  z := Z.z
  q := Z.quotientData.2.val
  d := H.d
  π := H.π

theorem valid : Z.pair.IsValid K := by
  obtain ⟨ha, hl, hq⟩ := Z.quotientData.2.property
  have hbar := centralQuotientReductive F _ _ _ _ H.reductive ha hl
    ((isCentral_iff_range_le_center _).mp Z.central) hq
  exact ⟨H.reductive, hbar, Z.closed.mono_overHom, Z.central, B.derivedCenter_finite,
    ⟨H.reductive, H.derived, H.cover⟩, ReductiveObject.quotient_points H.reductive hbar hq,
    ReductiveObject.quotient_kernel hq⟩

/-- Keep the specified maximal torus of `H` when taking the quotient. -/
def choices : CompatibleChoices Z.pair.q := by
  let h := b.exists_torusFactorization (chosenChoice F Z.pair.Gbar Z.valid.reductive_bar) Z.pair.q
  exact ⟨b, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

theorem mapsCenter : B.MapsCenter a Z.choices e.toLinearMap (MonoidHom.id Kˣ) := by
  rintro x ξ hξ ⟨u, hu⟩
  exact ⟨u, ((Z.agrees x ξ hξ u).mp hu.symm).symm⟩

/-- Integral coordinates in the adjoint torus and the free part of the
fundamental group of the original group. -/
def extend : Z.choices.target.lattice K →ₗ[ℤ]
    a.target.lattice K × FreePart (a.source.corootImage K) :=
  (existsUnique_of_mapsKernel Z.choices a e.toLinearMap (MonoidHom.id Kˣ) Z.valid
    (B.mapsKernel a Z.choices _ _ Z.valid Z.mapsCenter)).exists.choose

theorem extend_map (x : b.lattice K) : Z.extend (latticeMap Z.choices.torusMap x) =
    joint (a.source.corootImage K) a.adjointLattice (e x) :=
  (existsUnique_of_mapsKernel Z.choices a e.toLinearMap (MonoidHom.id Kˣ) Z.valid
    (B.mapsKernel a Z.choices _ _ Z.valid Z.mapsCenter)).exists.choose_spec x

end EndoscopicCenter

end Langlands.Endoscopy.Rigid.Global
