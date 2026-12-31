import Langlands.Endoscopy.TwistedTransferFactor.SourcePairing
import Langlands.Endoscopy.TwistedTransferFactor.SourceParameterProof
import Langlands.Endoscopy.TwistedTransferFactor.SourceInvariantProof
import Langlands.Endoscopy.TwistedTransferFactor.GeometricDatumProof

/-! # Evaluating the source pairing by descent to a torus

The geometric datum provides `TransferFactor.Toral.IsTorusCorrespondence`. In
`Tested.evaluate`, the test provides a torus with a proof of `IsTorus`, so uniqueness of the
character from torus presentations applies to the chosen z-extension.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup SimultaneousTransfer TransferFactor Principal
open LocalDuality CentreLattice CentralPairing

universe u
attribute [local instance] pointsTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {p : rationalPoints G}

local notation "K" => AlgebraicClosure F

namespace SourceTorus

attribute [local instance] TorusTest.gU TorusTest.gV TorusTest.gVdual TorusTest.gUdual

variable {B : SourceTorus α p} {P : B.abelian.Pairing B.dualAbelian}
  {Q : B.twisted.Pairing B.dualTwisted}

/-- At each rational point a torus test gives a representative on which the
abelian pairing is the value of the descended character. -/
private theorem Tested.evaluate {art : Subgroup (WeilSide F) → WeilSide F → Kˣ}
    {L : TorusPairingFamily F K (WeilSide F)}
    {a : Cochain K (WeilSide F) B.A.isCover.isConnectedReductive}
    {χ : rationalPoints G →* ℂˣ} (test : B.Tested P L a)
    (hc : Toral.IsTorusCorrespondence F K (weilProjection F) art L)
    (hχ : Pairs (weilProjection F) L B.A.isCover.isConnectedReductive a χ)
    (ha : B.dualAbelian.IsCycle (B.central ∘ a, 1)) (h : rationalPoints G) :
    ∃ x, B.IsAb h x ∧ P.pair x (B.central ∘ a, 1) = χ h := by
  obtain ⟨T, hT, ⟨t⟩⟩ := test
  have hu := via_unique hc t.z.isZExtension.source_reductive
    t.z.isZExtension.derived_simplyConnected _ (restrict_cocycle _ _ t.z.p hχ.1)
  have he : (torus L hT t.b).comp (rationalPoints.map t.quotient) =
      χ.comp (rationalPoints.map t.z.p) :=
    hu.unique ⟨T, hT, t.quotient, t.b, t.parameter, t.agrees, rfl⟩ (hχ.2 t.z)
  obtain ⟨g, rfl⟩ := rationalPoints_map_surjective_of_affinePoints t.z.p
    (zExtensionPointSurjectivity F F G t.z) h
  obtain ⟨x, hx, hab, ht⟩ := t.lift g
  obtain ⟨v, hv⟩ := t.boundary
  have hcy := t.fromGroup.cycle ha
  rw [hv] at hcy
  refine ⟨_, hab, ?_⟩
  rw [← t.naturalGroup _ _ hx ha, hv,
    t.upstairs.change_right _ _ v hx (t.fromTorus.cycle t.dualCycle) hcy,
    t.naturalTorus _ _ hx t.dualCycle, ht, t.classical]
  exact DFunLike.congr_fun he g

private theorem inv_independent {y} (hy : B.dualTwisted.IsCycle y)
    (q : rationalPoints G) (z z') (hz : B.IsInv q z) (hz' : B.IsInv q z') :
    Q.pair z y = Q.pair z' y := by
  have hs := (sourceInvariant B).2.1 q
  obtain ⟨u, rfl⟩ := (hs z hz).2 z' hz'
  exact (Q.change_left _ _ u (hs z hz).1 hy (hs _ hz').1).symm

private theorem rational_value {a : Cochain K (WeilSide F) B.A.isCover.isConnectedReductive}
    {s b} (hy : B.dualTwisted.IsCycle (B.kappa s b))
    (ha : B.dualAbelian.IsCycle (B.central ∘ a, 1))
    (he : B.pullback.push (B.kappa s b) = (B.central ∘ a, 1) * B.dualAbelian.boundary s)
    (hn : TorusComplex.Natural B.project B.pullback P Q)
    {h : rationalPoints G} {z x} (hz : B.IsInv ((rationalTwist α).conj h p) z)
    (hx : B.IsAb h⁻¹ x) : Q.pair z (B.kappa s b) = P.pair x (B.central ∘ a, 1) := by
  obtain ⟨hc, hi⟩ := ((sourceInvariant B).2.2 h).2 _ hx
  have hp := B.pullback.cycle hy
  rw [he] at hp
  rw [inv_independent (Q := Q) hy _ _ _ hz hi, ← hn _ _ hc hy, he,
    P.change_right _ _ _ hc ha hp]

end SourceTorus

variable [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {N : NormData α θ} {E : Auxiliary θ φ}

private theorem central_data (M : GeometricDatum N E) :
    Represents M.centre M.datum.cocycle M.aPrime ∧ Continuous M.aPrime ∧
    ∀ n, Corresponds (weilProjection F) M.pairing n M.reductive M.aPrime (M.omega n) := by
  have ho (n : Convention) := ((geometricDatum M).1 n (M.omega n) (M.lambda n)).mpr ⟨rfl, rfl⟩
  obtain ⟨a, ha, _⟩ := (ho .prime).1
  have hr : Represents M.centre M.datum.cocycle M.aPrime := Classical.epsilon_spec ⟨a, ha⟩
  refine ⟨hr, ?_, fun n => (omega_iff hr).mp (ho n).1⟩
  rw [M.centre.embedding.isEmbedding.continuous_iff,
    show M.centre.j ∘ M.aPrime = M.datum.cocycle from funext hr]
  exact M.datum.isCocycle.1

theorem sourcePairing : SourcePairingStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ α θ φ N E M
  obtain ⟨hr, hc, ho⟩ := central_data M
  refine ⟨hr, hc, ho, ?_⟩
  intro p B Q s b hb hreg
  have hχ : Pairs (weilProjection F) M.pairing M.reductive M.aPrime (M.omega .prime) := ho .prime
  have hcont : ∀ ν, Continuous fun w => M.aPrime w ν := by
    intro ν
    exact (continuous_apply ν.toAdd).comp (continuous_induced_rng.mp hc)
  obtain ⟨ha, hκ⟩ := (sourceParameter B).2 M.aPrime hχ.1 hcont
  obtain ⟨hy, he⟩ := hκ s b hb hreg
  refine ⟨hy, SourceTorus.inv_independent hy, ?_⟩
  intro P hn ht h z hz n
  obtain ⟨x, hx, hval⟩ := ht.evaluate M.correspondence hχ ha h⁻¹
  rw [SourceTorus.rational_value hy ha he hn hz hx, hval, map_inv]
  cases n with
  | prime => exact inv_inv _
  | renormalized => rw [(geometricDatum M).2.1]; rfl

end Langlands.Endoscopy.TwistedTransferFactor
