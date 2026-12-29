import Langlands.Endoscopy.LieTrace.AdjointSlice
import Langlands.Endoscopy.LieKernel.WeylConcrete

/-! # Local adjoint conjugations at fixed level -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Filter Set Asymptotics
open scoped _root_.Topology
universe u

namespace AdjointSlice

section Abstract
variable {F : Type*} [NontriviallyNormedField F]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace F Y]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H Y]
  [ContinuousSMul H Y]
  (Γ : Set (Y ≃ₜ+ Y)) (hΓ : ∀ g : H, ∃ k ∈ Γ, ∀ y, k y = g • y)
  (M : CosetLevel Y)

include hΓ in
theorem near_one :
    ∀ᶠ g : H in 𝓝 1, ∃ k, LevelSymmetry Γ M k ∧ ∀ y, k y = g • y := by
  have h : ∀ᶠ g : H in 𝓝 1, ∀ y ∈ (M.group : Set Y), g • y ∈ M.group := by
    apply M.isCompact.eventually_forall_of_forall_eventually
    intro y hy
    exact (continuous_smul.tendsto ((1 : H), y)).eventually
      (M.isOpen.eventually_mem (by simpa using hy))
  have hi : Tendsto (fun g : H => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : H))
  filter_upwards [h, hi.eventually h] with g hg hgi
  obtain ⟨k, hk, he⟩ := hΓ g
  refine ⟨k, ⟨hk, Set.Subset.antisymm ?_ ?_⟩, he⟩
  · rintro _ ⟨y, hy, rfl⟩
    rw [he]
    exact hg y hy
  · intro y hy
    exact ⟨_, hgi y hy, (he _).trans (smul_inv_smul g y)⟩

variable {z : Y} {d : Y →L[F] Y} {e : Y → H}
  (he : ContinuousAt e 0) (h0 : e 0 = 1)
  (hd : HasStrictFDerivAt (fun p : Y × Y => (e p.2)⁻¹ • p.1)
    (ContinuousLinearMap.fst F Y Y + d ∘L ContinuousLinearMap.snd F Y Y) (z, 0))

include hΓ he h0 hd in
theorem slice [CompleteSpace F] [FiniteDimensional F Y]
    (W : Submodule F Y) (hc : IsCompl d.toLinearMap.range W) (U : Set Y) (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 z, ∃ k, LevelSymmetry Γ M k ∧ k y ∈ (fun w => z + w) '' ((W : Set Y) ∩ U) := by
  have := FiniteDimensional.complete F Y
  have := FiniteDimensional.complete F W
  let A := W.subtypeL.prodMap (ContinuousLinearMap.id F Y)
  let j := fun p : W × Y => (z + (p.1 : Y), p.2)
  have hj : HasStrictFDerivAt j A (0, 0) := by
    have h := A.hasStrictFDerivAt (x := ((0 : W), (0 : Y)))
    have hj' : j = fun p => (z, (0 : Y)) + A p := by
      funext p
      exact Prod.ext rfl (zero_add p.2).symm
    rw [hj']
    exact h.const_add (z, (0 : Y))
  let f := fun p : W × Y => (e p.2)⁻¹ • (z + (p.1 : Y))
  have hj0 : j (0, 0) = (z, 0) := by simp [j]
  rw [← hj0] at hd
  have hf := hd.comp (x := (0, 0)) hj
  have hf0 : f (0, 0) = z := by simp [f, h0]
  have hmap : map f (𝓝 (0, 0)) = 𝓝 z := by
    refine (hf.map_nhds_eq_of_surj ?_).trans (congrArg nhds hf0)
    apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨_, ⟨v, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ d.toLinearMap.range ⊔ W by rw [hc.sup_eq_top]; exact Submodule.mem_top)
    exact ⟨(⟨w, hw⟩, v), add_comm w (d v)⟩
  rw [← hmap, eventually_map]
  have hfst : Tendsto (fun p : W × Y => (p.1 : Y)) (𝓝 (0, 0)) (𝓝 0) :=
    (continuous_subtype_val.comp continuous_fst).tendsto' _ _ rfl
  have hsnd : Tendsto (fun p : W × Y => e p.2) (𝓝 (0, 0)) (𝓝 1) := by
    rw [← h0]
    exact he.tendsto.comp continuousAt_snd
  filter_upwards [hfst.eventually hU, hsnd.eventually (near_one Γ hΓ M)] with p hp hk
  obtain ⟨k, hkm, hk⟩ := hk
  exact ⟨k, hkm, p.1, ⟨p.1.property, hp⟩, ((hk _).trans (smul_inv_smul _ _)).symm⟩

include hΓ he h0 hd in
theorem shift (v : Y) :
    ∃ U ∈ 𝓝 z, ∀ᶠ a : F in 𝓝 0, ∀ s ∈ U, ∃ k, LevelSymmetry Γ M k ∧
      ∃ m ∈ M.group, k s = s + a • (d v + m) := by
  let q := fun p : Y × F => ((p.1, p.2 • v), (p.1, (0 : Y)))
  have hq : Tendsto q (𝓝 (z, 0)) (𝓝 ((z, 0), (z, 0))) := by
    apply Continuous.tendsto' (by unfold q; fun_prop)
    simp [q]
  let r := fun p : Y × F => (e (p.2 • v))⁻¹ • p.1 - p.1 - p.2 • d v
  have hr : r =o[𝓝 (z, 0)] fun p : Y × F => p.2 := by
    have hb : (fun p : Y × F => ((0 : Y), p.2 • v)) =O[𝓝 (z, 0)] fun p => p.2 := by
      apply isBigO_of_le' _ (c := ‖v‖)
      intro p
      simp [Prod.norm_def, norm_smul, mul_comm]
      positivity
    refine IsLittleO.trans_isBigO ?_ hb
    simpa [Function.comp_def, q, h0, r, Prod.mk_sub_mk] using hd.isLittleO.comp_tendsto hq
  have he' : Tendsto (fun p : Y × F => (e (p.2 • v))⁻¹) (𝓝 (z, 0)) (𝓝 1) := by
    have h : Tendsto (fun p : Y × F => p.2 • v) (𝓝 (z, 0)) (𝓝 0) :=
      (continuous_snd.smul continuous_const).tendsto' _ _ (zero_smul F v)
    simpa only [h0, inv_one, Function.comp_def] using (he.tendsto.comp h).inv
  have hm := hr.tendsto_inv_smul_nhds_zero.eventually
    (M.isOpen.eventually_mem M.group.zero_mem)
  obtain ⟨U, hU, B, hB, hUB⟩ := mem_nhds_prod_iff.mp
    (hm.and (he'.eventually (near_one Γ hΓ M)))
  refine ⟨U, hU, ?_⟩
  filter_upwards [hB] with a ha
  intro s hs
  obtain ⟨hm', k, hk, hke⟩ := hUB (show (s, a) ∈ U ×ˢ B from ⟨hs, ha⟩)
  refine ⟨k, hk, a⁻¹ • r (s, a), hm', ?_⟩
  rw [hke]
  by_cases h : a = 0
  · simp [h, h0]
  · rw [smul_add, smul_inv_smul₀ h]
    dsimp [r]
    abel

end Abstract

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances Matrix

set_option maxHeartbeats 1800000 in
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation AmbientExponentialProof
  CharZeroLocalField CartanExponentialProof Weighted.LocalExp GroupScheme.Lie in
/-- Use the same generating representation and exponential chart as in
`WeylConcrete.map_orbit_cartan`, with an arbitrary center for the derivative. -/
theorem both {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (Γ : Set (Space G ≃ₜ+ Space G))
    (hΓ : ∀ g : rationalPoints G, ∃ k ∈ Γ, ∀ y, k y = g • y)
    (z : Space G) (M : CosetLevel (Space G)) :
    (∀ W : Submodule F (Space G), IsCompl (LieAlgebra.ad F (Space G) z).range W →
      ∀ U ∈ 𝓝 (0 : Space G), ∀ᶠ y in 𝓝 z, ∃ k, LevelSymmetry Γ M k ∧
        k y ∈ (fun w => z + w) '' ((W : Set (Space G)) ∩ U)) ∧
    (∀ t ∈ (LieAlgebra.ad F (Space G) z).range,
      ∃ U ∈ 𝓝 z, ∀ᶠ a : F in 𝓝 0, ∀ s ∈ U, ∃ k, LevelSymmetry Γ M k ∧
        ∃ m ∈ M.group, k s = s + a • (t + m)) := by
  classical
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨n, ρ, hρ, hgen⟩ := exists_generating_representation G
  let := supRing F n
  let := supAlgebra F n
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) F) :=
    Langlands.UltrametricMatrix.isUltrametricDist
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) (supRing F n).toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  have hmono : Mono ρ.hom.hom := hρ.mono_overHom
  let d := ρ.kernelDifferential F
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hmono
  have hdi : Function.Injective d := kernelDifferential_injective ρ hmono
  let N0 : NormedAddCommGroup (Space G) :=
    NormedAddCommGroup.induced (Space G) (Matrix (Fin n) (Fin n) F) d hdi
  let metric : MetricSpace (Space G) := N0.toMetricSpace.replaceTopology hde.eq_induced
  let NG : NormedAddCommGroup (Space G) :=
    { N0 with toMetricSpace := metric, dist_eq := N0.dist_eq }
  let : NormedSpace F (Space G) := ⟨fun c v => by
    change ‖d (c • v)‖ ≤ ‖c‖ * ‖d v‖
    rw [map_smul]
    exact norm_smul_le c (d v)⟩
  let : IsUltrametricDist (Space G) := ⟨fun a b c => by
    change ‖d a - d c‖ ≤ max ‖d a - d b‖ ‖d b - d c‖
    simpa only [dist_eq_norm] using dist_triangle_max (d a) (d b) (d c)⟩
  -- the exponential chart
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hbd := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e, hsrc, -, he⟩ := exists_chart hgen hR hR1.le hbd hρ hp
  let ρ' : rationalPoints G →* Matrix (Fin n) (Fin n) F :=
    (Units.coeHom _).comp ρ.rationalMatrix
  let i : Space G →L[F] Matrix (Fin n) (Fin n) F := ⟨d, hde.continuous⟩
  have h0 : (0 : Space G) ∈ e.source := by
    rw [hsrc]
    change ‖d 0‖ < R
    rw [d.map_zero, norm_zero]
    exact hR
  have he0 : e 0 = 1 := eq_one_of_matrix_eq_exp_zero hgen (he 0 h0).2
  have hrep : ∀ y ∈ e.source, ρ' (e y) = NormedSpace.exp (i y) := fun y hy => (he y hy).2
  have hact : ∀ (g : rationalPoints G) (y : Space G), i (g • y) = ρ' g * i y * ρ' g⁻¹ :=
    fun g y => WeylConcrete.kernelDifferential_smul ρ g y
  have : ContinuousSMul (rationalPoints G) (Space G) := adjoint_continuous G
  let D := LinearMap.toContinuousLinearMap (LieAlgebra.ad F (Space G) z)
  have hd := WeylExpChart.hasStrictFDerivAt_orbit i ρ' e hde h0 hrep hact z D
    (fun m => ρ.kernelDifferential_commutator F z m)
  have hc := e.continuousAt h0
  refine ⟨slice Γ hΓ M hc he0 hd, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact shift Γ hΓ M hc he0 hd v

end AdjointSlice

theorem levelSlice : LevelSliceStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ Γ hΓ z W hc M U hU
  exact (AdjointSlice.both G Γ hΓ z M).1 W hc U hU

theorem levelShift : LevelShiftStatement.{u} := by
  intro F _ _ _ _ _ G _ _ _ Γ hΓ z M t ht
  exact (AdjointSlice.both G Γ hΓ z M).2 t ht

end Langlands.Endoscopy.LieTrace
