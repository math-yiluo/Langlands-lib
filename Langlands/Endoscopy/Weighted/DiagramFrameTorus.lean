import Langlands.Endoscopy.Weighted.DiagramFrameStabilizer
import Langlands.Endoscopy.Weighted.DiagramExistenceForward

/-! # Rational transport of the original frame torus -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy RationalLie
open Langlands.Endoscopy.Weighted.Unramified
open DiagramUnramifiedToriProof DescentLeviTransportProof HyperspecialMatching
open scoped GeometricLie

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3500

namespace DiagramFrameOrbit
variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsGalois F K] [IsAlgClosed K]
  {M : GroupScheme (Spec (CommRingCat.of F))}
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "𝔸" => CommAlgCat.of F K

/-- Compare two closed tori which need be maximal only in their own
centralizers, not in the common ambient group. -/
theorem torus_iso [IsAffineHom M.X.hom] {s : S.toGrp ⟶ M} {t : T.toGrp ⟶ M}
    (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
    (hs : IsClosedSubgroup s) (ht : IsClosedSubgroup t) (v : M.affinePoints 𝔸)
    (hr : (affinePointsTarget T.toGrp t 𝔸).range =
      (affinePointsTarget S.toGrp s 𝔸).range.map (MulAut.conj v).toMonoidHom)
    (hm : ∀ (σ : K ≃ₐ[F] K) u, v * affinePointsTarget S.toGrp s 𝔸 u * v⁻¹ =
      (σ • v) * affinePointsTarget S.toGrp s 𝔸 u * (σ • v)⁻¹) :
    ∃ e : S ≅ T, ∀ u, affinePointsTarget S.toGrp ((CommGroupScheme.groupIso e).hom ≫ t) 𝔸 u =
      v * affinePointsTarget S.toGrp s 𝔸 u * v⁻¹ := by
  have := hs.isAffineHom
  have := ht.isAffineHom
  have := hS.smooth
  have := hT.smooth
  let b := algebraBaseMap F K
  have : Smooth (baseChanged F K S.toGrp).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd S.toGrp.X.hom b))
  have : Smooth (baseChanged F K T.toGrp).X.hom :=
    inferInstanceAs (Smooth (Limits.pullback.snd T.toGrp.X.hom b))
  obtain ⟨q, hq, -⟩ := existsUnique_iso_of_range_eq
    ((hs.baseChange b).comp_iso ((baseChanged F K M).innerIso ((baseChangeCoeffEquiv F K M).symm v)))
    (ht.baseChange b) (conjugate_range s t v hr)
  let c := CommGroupScheme.isoOfGroupIso (T := (CommGroupScheme.baseChange b).obj S)
    (U := (CommGroupScheme.baseChange b).obj T) q
  have hc : GeometricLie.ConjugatesTori K s t v c := by
    change q.hom ≫ (GroupScheme.baseChange b).map t = (GroupScheme.baseChange b).map s ≫
      ((baseChanged F K M).innerIso (GeometricLie.sectionOver K v)).hom
    rw [← DiagramQuotientDescentProof.baseChangeCoeffEquiv_symm_eq_sectionOver]
    exact hq
  obtain ⟨e, -, he⟩ := DiagramExistence.exists_iso_of_conj ht hc hm
  refine ⟨e, fun u => ?_⟩
  have hu := DiagramGeometricClassProof.conjugatesTori_points hc u
  rw [← he, ← DiagramGeometricClassProof.affinePointsTarget_eq_diagramExtensionPoints] at hu
  rw [DiagramGeometricClassProof.affinePointsTarget_comp]
  exact hu

end DiagramFrameOrbit

namespace DiagramFrame.Logarithm.Parameter
attribute [local instance] diagramTopology affineG affineW affineS affineU
universe v
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {P : DiagramFrame D} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {δ : X} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {I : DiagramJordan D gamma} {L : P.Logarithm I} (A : L.Parameter O δ)
  {y : D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))}
local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "Γ" => Ω ≃ₐ[F] Ω
local notation "T₀" => A.residual.twist
local notation "w₁" => affinePointsTarget P.W.toGrp (P.w ≫ P.s) 𝔸

/-- A twist defect fixing the frame vector centralizes its torus. -/
theorem defect_commutes {d : D.G.affinePoints 𝔸} (hd : d ∈ (T₀).I) (hz : d • L.Z₀ = L.Z₀)
    (u : affinePoints P.W.toGrp 𝔸) : Commute d ((w₁) u) := by
  let C := twistCenter (B.ad (T₀).base).toMonoidHom
  have hc : C ≤ Subgroup.center _ := inf_le_left
  obtain ⟨z, hzc, a, ha, rfl⟩ :=
    (DiagramTorusComponents.mem_sup_of_le_center (W := (T₀).N) hc).mp hd
  rw [mul_smul, center_smul D.redG (hc hzc)] at hz
  have ham : a ∈ (w₁).range := by
    rw [← A.stabilizer]
    exact ⟨MulAction.mem_stabilizer_iff.mpr hz, ha⟩
  obtain ⟨w, rfl⟩ := ham
  apply Commute.mul_left ((Subgroup.mem_center_iff.mp (hc hzc) _).symm : Commute z ((w₁) u))
  change (w₁) w * (w₁) u = (w₁) u * (w₁) w
  rw [← map_mul, ← map_mul, DiagramGeometricClassProof.points_mul_comm P.W w u]

variable (R : A.residual.twist.Rebase y)

/-- A rational realization of the original torus at a point of the
transported orbit, with the simultaneous conjugator of torus and vector. -/
structure TorusAt (x : A.orbitAt R) where
  j : P.W.toGrp ⟶ R.twist.D
  maximal : IsMaximalTorus j
  full : (Lie.elementCentralizer R.twist.D x.val.toMul).IsRepresentedBy j
  v : D.G.affinePoints 𝔸
  relative : v * y⁻¹ ∈ R.twist.N
  image : letI := R.red.isAffineHom
          leviLieTransport Ω R.twist.i x.val = v • L.Z₀
  torus : ∀ u, affinePointsTarget P.W.toGrp (j ≫ R.twist.i) 𝔸 u = v * (w₁) u * v⁻¹

theorem exists_torusAt (x : A.orbitAt R) : Nonempty (A.TorusAt R x) := by
  have := R.red.isAffineHom
  have := R.red.smooth
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAlgClosed Ω := IsSepClosed.isAlgClosed_of_perfectField Ω
  have hh := DiagramUnramifiedParameterProof.isClosedSubgroup_of_isConnectedFixed
    (T₀).α (T₀).pos (T₀).power (T₀).neutral
  obtain ⟨g, hg⟩ := x.property
  let d := R.twist.D.affinePointsTarget R.twist.i 𝔸 g
  let v := d⁻¹ * y
  have hd : d ∈ R.twist.N := ⟨g, rfl⟩
  have hn : R.twist.N.map (MulAut.conj d⁻¹).toMonoidHom = R.twist.N :=
    Subgroup.mem_normalizer_iff_map_conj_eq.mp (R.twist.N.le_normalizer (R.twist.N.inv_mem hd))
  have hy : R.twist.N = (T₀).N.map (MulAut.conj v).toMonoidHom := by
    unfold v
    rw [map_mul]
    exact hn.symm.trans (by rw [R.neutral, Subgroup.map_map]; rfl)
  have hv : leviLieTransport Ω R.twist.i x.val = v • L.Z₀ := by
    unfold v
    rw [mul_smul, eq_inv_smul_iff, transport_eq, ← target_adjoint]
    change Lie.targetMapLinear R.twist.i Ω (adjoint R.twist.D Ω g _) = _
    rw [hg, A.image]
  have hdef (σ : Γ) : (σ • v)⁻¹ * v ∈ (T₀).I := by
    have hdn : y⁻¹ * d⁻¹ * y ∈ (T₀).N := by
      rw [← geometricTwist_mem_map_conj_iff, ← R.neutral]
      exact R.twist.N.inv_mem hd
    let n := y⁻¹ * d⁻¹ * y
    have he : v = y * n := by unfold v n; group
    have hsn : σ • n ∈ (T₀).N := by
      obtain ⟨r, hr⟩ := hdn
      change (T₀).D.affinePointsTarget (T₀).i 𝔸 r = n at hr
      rw [← hr]
      exact ⟨_, target_conjugate (T₀).i σ r⟩
    have hni : (T₀).N ≤ (T₀).I := le_sup_right
    rw [he, smul_mul', mul_inv_rev, mul_assoc, ← mul_assoc (σ • y)⁻¹]
    exact (T₀).I.mul_mem ((T₀).I.inv_mem (hni hsn)) ((T₀).I.mul_mem (R.mem.2 σ) (hni hdn))
  have hm (σ : Γ) (u : affinePoints P.W.toGrp 𝔸) :
      v * (w₁) u * v⁻¹ = (σ • v) * (w₁) u * (σ • v)⁻¹ := by
    have hfix : σ • (v • L.Z₀) = v • L.Z₀ := by
      rw [← hv]
      exact Lie.lieKernelMapLinear_base_fixed F Ω D.G _ σ
    rw [smul_distrib_smul, A.fixed] at hfix
    have he := A.defect_commutes (hdef σ) (by rw [mul_smul, ← hfix, inv_smul_smul]) u
    calc
      _ = (σ • v) * (((σ • v)⁻¹ * v) * (w₁) u) * v⁻¹ := by group
      _ = _ := by rw [he.eq]; group
  obtain ⟨S, c, hc, hcx⟩ := A.regularAt R x.val x.property
  have hr := DiagramFrameOrbit.centralizer_range (h := (T₀).i) (t := A.residual.a)
    R.closed x.val hcx L.Z₀ v hy (by rw [A.residual.square]; exact A.stabilizer) hv
  rw [A.residual.square] at hr
  have hw := A.residual.maximal.2.1.comp hh
  rw [A.residual.square] at hw
  obtain ⟨e, he⟩ := DiagramFrameOrbit.torus_iso A.residual.maximal.1 hc.1 hw
    (hc.2.1.comp R.closed) v hr hm
  let q := CommGroupScheme.groupIso e
  refine ⟨⟨q.hom ≫ c, IsMaximalTorus.iso_comp q hc, ?_, v, ?_, hv, ?_⟩⟩
  · apply DiagramExistence.isRepresentedBy_of_iso_comp q.symm
    rw [Iso.symm_hom, Iso.inv_hom_id_assoc]
    exact hcx
  · unfold v
    rw [mul_inv_cancel_right]
    exact R.twist.N.inv_mem hd
  · rw [Category.assoc]
    exact he

end DiagramFrame.Logarithm.Parameter
end Langlands.Endoscopy.Weighted
