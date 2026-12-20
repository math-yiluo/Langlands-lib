import Langlands.Endoscopy.Tempered.RegularRayStatement
import Langlands.Endoscopy.Tempered.OrbitalLimitProof
import Langlands.Group.GL.LocalFieldTopology

/-! # The regular limit for dilating quotient integrals -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  Filter ActionOrbital QuotientIntegration MulAction

namespace RegularRay

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  {Y : Type*} [TopologicalSpace Y] [MulAction G Y]

private theorem invariant (T : OrbitTerm μ Y) (f h : SchwartzBruhat Y) (g : G)
    (he : ∀ y, h y = f (g • y)) : T.integral h = T.integral f := by
  let := T.space
  let := T.borel
  obtain ⟨_, _, _, ds, _, _, hc⟩ := T.compatible
  let e := rightTranslate (stabilizer G T.x) g⁻¹
  have hq : orbitFunction G T.x h = (orbitFunction G T.x f) ∘ e := by
    funext q
    induction q using Quotient.inductionOn with
    | _ x =>
      change h (x⁻¹ • T.x) = f ((x * g⁻¹)⁻¹ • T.x)
      rw [he, mul_inv_rev, inv_inv, mul_smul]
  change orbitalIntegral G T.x T.ν h = orbitalIntegral G T.x T.ν f
  rw [orbitalIntegral, hq, orbitalIntegral]
  exact (hc.right_invariant g⁻¹).integral_comp e.toMeasurableEquiv.measurableEmbedding _

private theorem miss (T : OrbitTerm μ Y) (f : SchwartzBruhat Y)
    (h : ∀ g : G, f (g⁻¹ • T.x) = 0) : T.integral f = 0 := by
  let := T.space
  change orbitalIntegral G T.x T.ν f = 0
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun q => ?_
  induction q using Quotient.inductionOn with
  | _ g => exact h g

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y] [IsModuleTopology F Y]

private def dilate (s : Fˣ) (n : ℕ) :=
  (scalarDilation (((s ^ 2) ^ n)⁻¹) (A := Y)).toLinearMap

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem dilate_apply (s : Fˣ) (n : ℕ) (φ : SchwartzBruhat Y) (x : Y) :
    dilate s n φ x = φ ((s ^ 2) ^ n • x) := by
  simp only [dilate, LinearEquiv.coe_coe, scalarDilation_apply, inv_inv]

private theorem ray_apply (A : OrbitRow μ Y) (s : Fˣ) (d n : ℕ) (φ : SchwartzBruhat Y) :
    A.ray d s n φ = (dilationRadius s ^ d) ^ n *
      ∑ i, (A.term i).weight * (A.term i).integral (dilate s n φ) := by
  simp only [OrbitRow.ray, OrbitRow.value, LinearMap.smul_apply, LinearMap.comp_apply,
    smul_eq_mul, LinearMap.sum_apply, dilate]

private theorem step (A : OrbitRow μ Y) (s : Fˣ) (d n : ℕ) (φ : SchwartzBruhat Y) :
    A.ray d s (n + 1) φ = A.ray d s n ((dilationRadius s ^ d) • dilate s 1 φ) := by
  have he : dilate s (n + 1) φ = dilate s n (dilate s 1 φ) := by
    ext x
    rw [dilate_apply, dilate_apply, dilate_apply, pow_one, pow_succ', mul_smul]
  change (dilationRadius s ^ d) ^ (n + 1) * A.value (dilate s (n + 1) φ) =
    (dilationRadius s ^ d) ^ n * A.value (dilate s n _)
  rw [he, map_smul, map_smul, smul_eq_mul, pow_succ, mul_assoc]

private theorem homogeneous (s : Fˣ) (d m : ℕ) (hm : m ≤ d) (L : Distribution Y)
    (hL : SquareHomogeneous F L m) (φ : SchwartzBruhat Y) :
    L ((dilationRadius s ^ d) • dilate s 1 φ) = dilationRadius s ^ (d - m) * L φ := by
  have he : scalarDilation (s ^ 2) (dilate s 1 φ) = φ := by
    ext x
    rw [scalarDilation_apply, dilate_apply, pow_one, smul_inv_smul]
  have hn : dilationRadius s ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr distribHaarChar_pos.ne')
  have h := hL s (dilate s 1 φ)
  rw [he] at h
  rw [map_smul, smul_eq_mul, pow_sub₀ _ hn hm, h, mul_assoc,
    inv_mul_cancel_left₀ (pow_ne_zero _ hn)]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem volume_eq [ContinuousSMul G Y] (T : OrbitTerm μ Y) (s : Fˣ) (n : ℕ)
    {U : Set Y} (ho : IsClopen U) (hk : IsCompact U) :
    T.integral (dilate s n (Hecke.TestFunction.characteristic ho hk)) = T.slice s n U := by
  let := T.space
  let := T.borel
  let p := fun q => (s ^ 2) ^ n • orbitFunction G T.x id q
  have hp : Continuous p := by
    apply (leftQuotient_isOpenQuotientMap (stabilizer G T.x)).isQuotientMap.continuous_iff.mpr
    exact (continuous_inv.smul (continuous_const (y := T.x))).const_smul ((s ^ 2) ^ n)
  let f := dilate s n (Hecke.TestFunction.characteristic ho hk)
  have he : orbitFunction G T.x f = (p ⁻¹' U).indicator (fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | _ g =>
      change dilate s n _ (g⁻¹ • T.x) = _
      rw [dilate_apply, Hecke.TestFunction.characteristic_apply]
      by_cases h : (s ^ 2) ^ n • (g⁻¹ • T.x) ∈ U
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ p ⁻¹' U from h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show _ ∉ p ⁻¹' U from h)]
  change orbitalIntegral G T.x T.ν f = _
  rw [orbitalIntegral, he, integral_indicator_const _ (ho.2.preimage hp).measurableSet,
    Complex.real_smul, mul_one]
  rfl

private theorem slices [ContinuousSMul G Y] {I O : Type*} (A : OrbitRow μ Y)
    (D : CharacterGerm I Y O) (s : Fˣ) (Δ : O → ℂ) (h : A.RegularSlices D s Δ) (r : O) :
    ∃ φ, D.regular r φ = 1 ∧ (∀ p, p ≠ r → D.regular p φ = 0) ∧
      Tendsto (fun n => A.ray D.dim s n φ) atTop (𝓝 (Δ r)) := by
  obtain ⟨U, ho, hk, j, a, m, hm, hr, hp, hw, hs⟩ := h r
  let f := Hecke.TestFunction.characteristic ho hk
  refine ⟨m⁻¹ • f, ?_, ?_, ?_⟩
  · rw [map_smul, smul_eq_mul, hr, inv_mul_cancel₀ hm]
  · intro p hpr
    rw [map_smul, hp p hpr, smul_zero]
  apply tendsto_const_nhds.congr'
  filter_upwards [hs] with n hn
  rw [map_smul, smul_eq_mul, ray_apply, Finset.sum_eq_single j]
  · rw [hw, volume_eq]
    calc
      Δ r = m⁻¹ * (Δ r * m) := by field_simp
      _ = _ := by rw [← hn.1]; ring
  · intro i _ hij
    rw [miss _ _ (fun g => by rw [dilate_apply, Hecke.TestFunction.characteristic_apply,
      Set.indicator_of_notMem (hn.2 i hij g)]), mul_zero]
  · simp

private theorem concentrates [ContinuousSMul G Y] [SMulCommClass G F Y]
    (A : OrbitRow μ Y) (s : Fˣ) (d : ℕ) {b : ℕ} (χ : Y → Fin b → F)
    (hs : Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0)) (hc : Continuous χ)
    (hi : ∀ (g : G) y, χ (g • y) = χ y) :
    Concentrates G (χ ⁻¹' {χ 0}) (A.ray d s) := by
  constructor
  · intro n g
    ext f
    rw [Distribution.pushforward_apply, ray_apply, ray_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    apply invariant _ _ _ g
    intro y
    rw [dilate_apply, dilate_apply, Hecke.TestFunction.pullback_apply, Homeomorph.smul_apply,
      Units.smul_def, Units.smul_def, smul_comm g]
  intro K hk hd
  have h0 : χ 0 ∈ (χ '' K)ᶜ := by
    rintro ⟨x, hx, he⟩
    exact Set.disjoint_left.mp hd hx (show x ∈ χ ⁻¹' {χ 0} from he)
  have havoid : ∀ᶠ n : ℕ in atTop, ∀ i,
      χ (((s : F) ^ 2) ^ n • (A.term i).x) ∈ (χ '' K)ᶜ := by
    apply eventually_all.mpr
    intro i
    have hlim : Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n • (A.term i).x) atTop (𝓝 0) := by
      simpa only [zero_smul] using hs.smul_const (A.term i).x
    exact (hc.continuousAt.tendsto.comp hlim).eventually
      ((hk.image hc).isClosed.isOpen_compl.mem_nhds h0)
  filter_upwards [havoid] with n hn
  intro f hf
  rw [ray_apply]
  suffices ∀ i, (A.term i).integral (dilate s n f) = 0 by simp [this]
  intro i
  apply miss
  intro g
  rw [dilate_apply, Units.smul_def, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    ← smul_comm g⁻¹]
  apply hf
  intro hy
  exact hn i ⟨_, hy, hi _ _⟩

end RegularRay

open RegularRay

universe g y f i o k

theorem regularRay : RegularRayStatement.{g,y,f,i,o,k} := by
  intro F _ _ _ _ G _ _ _ _ _ _ _ μ Y _ _ _ _ _ _ _ _ I O _ A D s Δ b χ
    hs hs' hc hi hN hr hl ha
  let := t2Space_of_finiteDimensional F Y
  let := locallyCompactSpace_of_finiteDimensional F Y
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.symm.totallyDisconnectedSpace
  refine orbitalLimit G D (χ ⁻¹' {χ 0}) (A.ray D.dim s)
    (dilationRadius s ^ D.dim • dilate s 1)
    (fun j => dilationRadius s ^ (D.dim - D.lowerDim j)) Δ hN
    (concentrates A s D.dim χ hs hc hi) (step A s D.dim) ?_ ?_ (slices A D s Δ ha)
  · intro r φ
    simpa only [Nat.sub_self, pow_zero, one_mul, LinearMap.smul_apply] using
      homogeneous s _ _ le_rfl _ (hr r) φ
  · intro j
    refine ⟨?_, homogeneous s _ _ (D.smaller j).le _ (hl j)⟩
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hs' (Nat.sub_pos_of_lt (D.smaller j)).ne'

end Langlands.Endoscopy.Tempered
