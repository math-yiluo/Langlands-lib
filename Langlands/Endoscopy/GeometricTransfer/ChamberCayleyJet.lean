import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyExtension
import Langlands.Representation.RealReductive.InvariantIntegralJumpDerivative

/-! # Continuous one-sided derivatives of invariant integrals -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Source
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup ChamberExtension
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] haar haarH right
universe p q
variable {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} (T : Source R H P)
open Langlands.Analysis
open scoped ENNReal NNReal
open MeasureTheory Langlands.QuotientIntegration

set_option maxHeartbeats 1000000

variable {c : Set T.imaginaryWalls.I}

/-- Limit of the indicated derivative of an imaginary-regular continuation
along a fixed sector ray. The test belongs to the Harish-Chandra Schwartz space. -/
def IsJet (v : T.imaginaryWalls.sector c) (w : List (R.cartanZeroLieAlgebra H))
    (f : schwartzSubmodule T.d) (z : ℂ) : Prop :=
  ∃ F : R.rhoCover H P → ℂ,
    R.IsRhoCoverSmoothOn H P (R.rhoCoverImaginaryRegularSet H P) F ∧
    (∀ y ∈ R.rhoCoverRegularSet H P, F y = R.invariantIntegral H P T.ν f.val y) ∧
    Tendsto (fun t : ℝ => R.rhoCoverIteratedDerivative H P w F (T.ray v.val t))
      (𝓝[>] 0) (𝓝 z)

theorem ray_imaginary (v : T.imaginaryWalls.sector c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), T.ray v.val t ∈ R.rhoCoverImaginaryRegularSet H P := by
  filter_upwards [(Source.tends v.val).eventually T.imaginary_regular_iff, self_mem_nhdsWithin]
    with t ht hp
  exact ht.mpr (Walls.smul_sector hp v.property).1

private theorem orbit_combination {Γ : Type*} [Group Γ] (A : Subgroup Γ) (y : Γ)
    (f g : Γ → ℂ) (b : ℂ) : centralizingOrbitFunction A y (f + b • g) =
      centralizingOrbitFunction A y f + b • centralizingOrbitFunction A y g := by
  by_cases ha : A ≤ Subgroup.centralizer {y}
  · funext q
    induction q using Quotient.inductionOn with
    | _ x => simp only [Pi.add_apply, Pi.smul_apply, centralizingOrbitFunction_mk ha]
  · simp [centralizingOrbitFunction, ha]

variable {T} {v : T.imaginaryWalls.sector c} {w : List (R.cartanZeroLieAlgebra H)}
  {f g : schwartzSubmodule T.d} {z u : ℂ}

theorem Extension.isJet (E : T.Extension f.val c) (v : T.imaginaryWalls.sector c) (n : ℕ)
    (a : Fin n → R.cartanZeroLieAlgebra H) :
    T.IsJet v (List.ofFn a) f (iteratedFDeriv ℝ n E.value 0 a) :=
  ⟨E.orbital, E.regular, E.agrees, E.tendsto_word v n a⟩

theorem IsJet.add_smul (hf : T.IsJet v w f z) (hg : T.IsJet v w g u) (b : ℂ) :
    T.IsJet v w (f + b • g) (z + b * u) := by
  obtain ⟨F, hF, eF, tF⟩ := hf
  obtain ⟨B, hB, eB, tB⟩ := hg
  refine ⟨_, Jump.smoothAdd T.connected T.cartan T.pos hF hB b, ?_, ?_⟩
  · intro y hy
    have hint := (invariantIntegralRegularity 𝔸 G R T.connected H T.cartan P T.pos
      T.d T.μ T.h T.ν T.compatible).1
    rw [Pi.add_apply, Pi.smul_apply, eF y hy, eB y hy, Submodule.coe_add, Submodule.coe_smul]
    unfold invariantIntegral cartanOrbitalIntegral
    simp only [orbit_combination, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      integral_add (hint f f.property y hy) ((hint g g.property y hy).const_mul b), integral_const_mul]
    ring
  · refine (tF.add (tB.const_mul b)).congr' ?_
    filter_upwards [T.ray_imaginary v] with t ht
    exact (Jump.wordAdd T.connected T.cartan T.pos w hF hB b ht).symm

/-- A fixed finite Schwartz estimate works for every sector and every choice
of continuation at the same base point, for a fixed word of derivatives. -/
theorem jet_bound (T : Source R H P) (w : List (R.cartanZeroLieAlgebra H)) :
    ∃ (C : ℝ≥0) (m : ℕ) (i : Fin m → List R.zeroGroupLieAlgebra ×
        List R.zeroGroupLieAlgebra × {r : ℝ // 0 ≤ r}),
      ∀ {c} (v : T.imaginaryWalls.sector c) (f : schwartzSubmodule T.d) (z : ℂ),
        T.IsJet v w f z → ‖z‖ ≤ (C : ℝ) * ∑ j, schwartzSeminormFamily T.d (i j) f := by
  obtain ⟨C, m, l, r, s, hC⟩ := (invariantIntegralRegularity 𝔸 G R T.connected H T.cartan P T.pos
    T.d T.μ T.h T.ν T.compatible).2.2.1 w 0 le_rfl
  let i := fun j => (l j, r j, (⟨max (s j) 0, le_max_right _ _⟩ : {r : ℝ // 0 ≤ r}))
  refine ⟨C, m, i, fun {c} v f z hf => ?_⟩
  obtain ⟨F, hF, he, ht⟩ := hf
  apply le_of_tendsto ht.norm
  filter_upwards [T.ray_imaginary v] with t h
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg C.coe_nonneg (Finset.sum_nonneg
    fun j _ => apply_nonneg (schwartzSeminormFamily T.d (i j)) f))).mp
  refine le_trans ?_ ((hC f f.property F hF he).trans ?_)
  · unfold rhoCoverSchwartzSeminorm
    apply le_iSup_of_le (T.ray v.val t)
    apply le_iSup_of_le h
    simp only [Real.rpow_zero, one_mul, le_refl]
  rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_sum_of_nonneg (fun j _ => apply_nonneg (schwartzSeminormFamily T.d (i j)) f)]
  refine mul_le_mul_right (Finset.sum_le_sum fun j _ => ?_) _
  change _ ≤ ENNReal.ofReal (schwartzDerivativeSeminorm T.d (l j) (r j) (max (s j) 0) f).toReal
  rw [ENNReal.ofReal_toReal (schwartzDerivativeSeminorm_lt_top (mem_schwartzSubmodule_iff.mp
    f.property) _ _ _).ne]
  exact Langlands.HarishChandraSchwartz.nu_mono (fun _ => R.cartanLength_nonneg _)
    (le_max_left (s j) 0) _

theorem IsJet.zero (hf : T.IsJet v w 0 z) : z = 0 := by
  obtain ⟨C, m, i, h⟩ := T.jet_bound w
  simpa using h v 0 z hf

theorem IsJet.unique (hf : T.IsJet v w f z) (hg : T.IsJet v w f u) : z = u := by
  have h : T.IsJet v w 0 (z - u) := by
    have hn : (-1 : ℂ) • f = -f := by
      apply Subtype.ext
      funext x
      exact neg_one_mul (f.val x)
    have he := hf.add_smul hg (-1)
    rw [hn, add_neg_cancel, neg_one_mul, ← sub_eq_add_neg] at he
    exact he
  exact sub_eq_zero.mp h.zero

private theorem continuous_jet (L : schwartzSubmodule T.d →ₗ[ℂ] ℂ)
    (hL : ∀ f, T.IsJet v w f (L f)) : Continuous[schwartzTopology T.d, _] L := by
  let := schwartzTopology T.d
  have := (schwartzWithSeminorms T.d).isTopologicalAddGroup
  obtain ⟨C, m, i, h⟩ := T.jet_bound w
  have hb : Continuous (fun f => (C : ℝ) * ∑ j, schwartzSeminormFamily T.d (i j) f) :=
    continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (schwartzWithSeminorms T.d).continuous_seminorm (i j))
  apply continuous_of_tendsto_nhds_zero
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) (fun f => h v f (L f) (hL f))
  simpa only [map_zero, Finset.sum_const_zero, mul_zero] using hb.tendsto 0

variable (T)

/-- Choose a smooth extension per test for working with values away from zero. -/
def extend (c : Set T.imaginaryWalls.I) (f : schwartzSubmodule T.d) : T.Extension f.val c :=
  (T.extension (mem_schwartzSubmodule_iff.mp f.property) c).some

/-- Evaluation of the Taylor differential on a tuple of directions. Only the
sector of the approach vector enters the evaluation. -/
def jet (v : T.imaginaryWalls.sector c) (n : ℕ) (a : Fin n → R.cartanZeroLieAlgebra H) :
    letI := schwartzTopology T.d
    schwartzSubmodule T.d →L[ℂ] ℂ := by
  letI := schwartzTopology T.d
  let L := fun f => iteratedFDeriv ℝ n (T.extend c f).value 0 a
  have hL : ∀ f, T.IsJet v (List.ofFn a) f (L f) :=
    fun f => (T.extend c f).isJet v n a
  have hcomb (f g : schwartzSubmodule T.d) (b : ℂ) : L (f + b • g) = L f + b * L g :=
    (hL _).unique ((hL f).add_smul (hL g) b)
  let l : schwartzSubmodule T.d →ₗ[ℂ] ℂ :=
    { toFun := L
      map_add' := fun f g => by simpa using hcomb f g 1
      map_smul' := fun b f => by simpa only [(hL 0).zero, zero_add, smul_eq_mul, RingHom.id_apply]
                                   using hcomb 0 f b }
  exact ⟨l, continuous_jet l hL⟩

theorem jet_eq (v : T.imaginaryWalls.sector c) (n : ℕ) (a : Fin n → R.cartanZeroLieAlgebra H)
    (f : schwartzSubmodule T.d) (E : T.Extension f.val c) :
    T.jet v n a f = iteratedFDeriv ℝ n E.value 0 a :=
  ((T.extend c f).isJet v n a).unique (E.isJet v n a)

theorem continuous_homogeneous (v : T.imaginaryWalls.sector c) (n : ℕ)
    (X : R.cartanZeroLieAlgebra H) :
    Continuous[schwartzTopology T.d, _] (fun f =>
      RayJet.homogeneous (T.extend c f).value n X) := by
  let := schwartzTopology T.d
  exact (continuous_const (y := (n.factorial : ℝ)⁻¹)).smul (T.jet v n (fun _ => X)).continuous

end Langlands.Endoscopy.GeometricTransfer.Cayley.Source
