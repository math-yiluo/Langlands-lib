import Langlands.Endoscopy.TwistedTransferFactor.OrbitChange
import Langlands.Endoscopy.TwistedTransferFactor.SourcePairingProof

/-! # Separation of the two changes in the third term

For a geometric datum with `TransferFactor.Toral.IsTorusCorrespondence`, the rational
evaluation uses the source pairing formula. The cycle comparison still requires the component
maps in the orbit change.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer Principal SourceTorus CentralPairing
open private bar_fixed from Langlands.Endoscopy.TwistedTransferFactor.SourceInvariantProof

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem ComponentMap.eval {r : PairingTerm F} {U V D A : Type*}
    [CommGroup U] [CommGroup V] [CommGroup D] [CommGroup A]
    {X : TorusComplex (GaloisSide F) U V} {Y : TorusComplex (WeilSide F) D A}
    {P : X.Pairing Y} (m : ComponentMap r P) {x y} (hx : X.IsCycle x) (hy : Y.IsCycle y)
    (he : ∃ t, m.dual.push r.dual = y * Y.boundary t) :
    r.pairing.pair (m.geometric.push x) r.dual = P.pair x y := by
  obtain ⟨t, ht⟩ := he
  have hc := m.dual.cycle r.dual_cycle
  rw [ht] at hc
  rw [← m.adjoint _ _ hx r.dual_cycle, ht, P.change_right _ _ t hx hy hc]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem rational_cycle (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (t : rationalPoints T.toGrp) : (torusPointsComplex T).IsCycle (1, barPoint t) := by
  refine ⟨IsLocallyConstant.const _, fun _ _ => Subsingleton.elim _ _, fun σ => ?_⟩
  change 1 = (barPoint t)⁻¹ * (σ • barPoint t)
  rw [bar_fixed]
  exact (inv_mul_cancel (barPoint t)).symm

variable [CharZero F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J}
  {N : NormData α θ} {E : Auxiliary θ φ} {p : rationalPoints G} {M : GeometricDatum N E}

private theorem compare_cycles {A : M.SourceData p} {d r : PairingTerm F} {c z}
    (f : A.OrbitChange d r c z) (hz : A.B.twisted.IsCycle z)
    (hy : A.B.dualTwisted.IsCycle (A.B.kappa A.s A.b)) :
    r.pairing.pair r.geometric r.dual =
      d.pairing.pair d.geometric d.dual * A.value z * M.lambda .prime c := by
  have hpar := zParameter M.datum F (AlgebraicClosure F) H (auxiliaryZExtension E M.simplyConnected)
    M.target M.dual M.closed (weilProjection F) M.action M.zPair
  obtain ⟨a, ha, t, ht⟩ := f.kernel_dual
  have he := hpar.2.1 a ha
  subst a
  have hcy : (torusDualComplex E.C E.induced.isTorus).IsCycle (M.zPair.parameter, 1) :=
    ⟨hpar.2.2.1, hpar.2.2.2.1, fun _ => Subsingleton.elim _ _⟩
  have hc := rational_cycle E.C c
  obtain ⟨u, hu⟩ := f.geometric
  have h := r.geometric_cycle
  rw [hu] at h
  rw [hu, r.pairing.change_left _ _ u f.both r.dual_cycle h,
    r.pairing.mul_left _ _ _ f.first (f.kernel.geometric.cycle hc) f.both r.dual_cycle,
    r.pairing.mul_left _ _ _ (f.base.geometric.cycle d.geometric_cycle)
      (f.source.geometric.cycle hz) f.first r.dual_cycle,
    f.base.eval d.geometric_cycle d.dual_cycle f.base_dual,
    f.source.eval hz hy f.source_dual, f.kernel.eval hc hcy ⟨t, ht⟩, f.classical]
  rfl

theorem orbitChange : OrbitChangeStatement.{u} := by
  intro F _ _ _ _ _ G H J _ _ α θ φ N E M p A
  obtain ⟨hy, hi, hr⟩ := (sourcePairing M).2.2.2 A.B A.Q A.s A.b A.compatible A.regular
  refine ⟨hi, ?_, ?_, ?_⟩
  · rintro q z hz d r c ⟨f⟩
    exact compare_cycles f ((sourceInvariant A.B).2.1 q z hz).1 hy
  · intro n c z
    cases n with
    | prime => exact mul_inv_rev _ _
    | renormalized =>
      rw [(geometricDatum M).2.2.1, MonoidHom.inv_apply, inv_inv]
      exact mul_comm _ _
  · rintro ⟨P, hn, ht⟩ h z hz n c
    exact congrArg (fun a => (M.lambda n c)⁻¹ * a) (hr P hn ht h z hz n)

end Langlands.Endoscopy.TwistedTransferFactor
