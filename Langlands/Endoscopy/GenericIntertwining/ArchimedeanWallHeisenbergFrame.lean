import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergVolume
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRootModulus
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallFiber
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallQuotients

/-! # Exponential coordinates and the half-sum on a multipliable wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Archimedean Langlands.Archimedean.RealBlockFourierFinite
open Langlands.LinearLieGroup Module
open ComplexKernel (SU)
open _root_.MeasureTheory _root_.MeasureTheory.Measure Set
open scoped Real NNReal ENNReal

universe u v d

/-- Dilation with real weights one and two. -/
def dilation : ℂ × ℝ → ℂ × ℝ := Prod.map (Real.exp 1 • ·) (Real.exp 2 • ·)

theorem dilation_volume :
    (volume.prod volume).map dilation = ENNReal.ofReal (Real.exp (-(2 * 2))) • (volume.prod volume) := by
  rw [dilation, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    map_addHaar_smul _ (Real.exp_pos 1).ne', map_addHaar_smul _ (Real.exp_pos 2).ne',
    Complex.finrank_real_complex, Module.finrank_self, pow_one, ← Real.exp_nat_mul,
    ← Real.exp_neg, ← Real.exp_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _),
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  norm_num

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {m : ℤ} {r : SU →ₜ* R.maximalCompact}

/-- Ordering of the inversion basis, with orthonormal coordinates on the plane and line. -/
structure Frame (w : WeylLift P Q) where
  plane : OrthonormalBasis (Fin 2) ℝ ℂ
  axis : OrthonormalBasis Unit ℝ ℝ
  order : (Fin 2 ⊕ Unit) ≃ Fin (finrank ℝ w.reverseSpace)

namespace Frame

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
private local instance (w : WeylLift P Q) : MeasurableSpace w.reverseSpace := borel _
private local instance (w : WeylLift P Q) : BorelSpace w.reverseSpace := ⟨rfl⟩

variable (c : Frame w) (B : RootBases S) (b : WeylLift S Q)

include c in
theorem dimension : finrank ℝ w.reverseSpace = 3 := by
  simpa using Fintype.card_congr c.order.symm

/-- Map the chosen basis of the product to the ordered inversion basis. -/
def linear : (ℂ × ℝ) ≃ₗ[ℝ] w.reverseSpace :=
  (c.plane.toBasis.prod c.axis.toBasis).equiv (B.inversionBasis b w) c.order

/-- Representative obtained by exponentiating the linear coordinates. -/
def rep (x : ℂ × ℝ) : radical Q := (w.reverseExpHomeomorph (c.linear B b x)).val

/-- Exponential coordinates on the quotient. -/
def quotient (x : ℂ × ℝ) : w.domain := w.expDomain (c.linear B b x)

theorem continuous_quotient : Continuous (c.quotient B b) :=
  w.expDomain.continuous.comp (c.linear B b).toContinuousLinearEquiv.continuous

variable [MeasurableSpace w.domain] [BorelSpace w.domain]

set_option maxHeartbeats 600000 in
theorem volume_quotient : MeasurePreserving (c.quotient B b) (volume.prod volume)
    (B.rootVolume 1 b w) := by
  let e := c.linear B b
  let u := c.plane.toBasis.prod c.axis.toBasis
  have he : u.map e = (B.inversionBasis b w).reindex c.order.symm := by
    ext i : 1
    rw [Basis.map_apply, Basis.reindex_apply]
    exact Basis.equiv_apply u i (B.inversionBasis b w) c.order
  have hv : (volume.prod volume).map e = (B.inversionBasis b w).addHaar := by
    rw [← c.plane.addHaar_eq_volume, ← c.axis.addHaar_eq_volume, ← Basis.prod_addHaar]
    exact (u.map_addHaar e.toContinuousLinearEquiv).trans
      ((congrArg Basis.addHaar he).trans (Basis.addHaar_reindex _ _))
  refine ⟨(c.continuous_quotient B b).measurable, ?_⟩
  have hm : Measurable e := e.toContinuousLinearEquiv.continuous.measurable
  rw [RootBases.rootVolume, one_pow, one_smul, ← hv,
    Measure.map_map w.expDomain.measurable hm]
  rfl

/-- A compact factorization and the character on its compact Levi factor, evaluated
only on the specified exponential representatives. -/
def Factors (c : Frame w) (B : RootBases S) (b : WeylLift S Q) (r : SU →ₜ* R.maximalCompact)
    (H : P.splitPart) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup) (m : ℤ) : Prop :=
  ∀ u : ℂ × ℝ, u.2 ∈ Ioo 0 π → ∃ (l : R.maximalCompact) (a : radical P) (j : P.zeroLeviSubgroup),
    (c.rep B b (coordinates reflection u) : G)⁻¹ * w.rep = ((r (chart u) * l : R.maximalCompact) : G) *
      P.coverA (MonoidHom.id G) (logScale u • H) * (a : G) ∧
    (l : G) = j ∧ ∀ v, σ.action j⁻¹ v = expMode m (u.2 - π / 2) • v

variable {c B b}

/-- Construct a measured chart from a basis factorization. -/
def Factors.angleChart (h : c.Factors B b r H σ m) (hρ : P.rho H = 2) :
    AngleChart w (B.rootVolume 1 b w) r H σ m where
  coord := c.quotient B b ∘ coordinates reflection
  measurable := ((c.volume_quotient B b).comp reflection_volume).measurable
  volume_eq := ((c.volume_quotient B b).comp reflection_volume).map_eq
  rho := hρ
  factor u hu := by
    obtain ⟨l, a, j, hj⟩ := h u hu
    exact ⟨c.rep B b (coordinates reflection u), l, a, j, rfl, hj⟩

open Langlands.Archimedean.RealSwapLandingRankOne in
omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
theorem exists_angle (c : Frame w) (B : RootBases S) (b : WeylLift S Q) (y : w.domain) :
    ∃ u : ℂ × ℝ, u.2 ∈ Ioo 0 π ∧ c.quotient B b (coordinates reflection u) = y := by
  obtain ⟨X, rfl⟩ := w.expDomain.surjective y
  obtain ⟨⟨z,t⟩, rfl⟩ := (c.linear B b).surjective X
  let v := (2 : ℝ)⁻¹ • z
  obtain ⟨θ, hθ, ht⟩ := show t / (1 + ‖v‖ ^ 2) ∈ cotan '' Ioo 0 π by rw [cotan_image]; trivial
  refine ⟨((reflection θ).symm v, θ), hθ, ?_⟩
  have he : coordinates reflection ((reflection θ).symm v, θ) = (z,t) := by
    simp only [coordinates, center, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.norm_map, ht, mul_div_cancel₀ _ (by positivity : 1 + ‖v‖ ^ 2 ≠ 0)]
    rw [show (2 : ℝ) • v = z from smul_inv_smul₀ two_ne_zero z]
  rw [he]
  rfl

theorem Factors.heightAlong (h : c.Factors B b r H σ m) (hρ : P.rho H = 2) :
    w.HeightAlong H := by
  intro y
  obtain ⟨u, hu, rfl⟩ := c.exists_angle B b y
  change w.height ((h.angleChart hρ).coord u) ∈ _
  rw [(h.angleChart hρ).height hu]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

/-- A single split element acts on the returning representatives by dilation. -/
def Dilates (c : Frame w.inverseLift) (B : RootBases S) (a : WeylLift S P) (H : P.splitPart) : Prop :=
  ∀ x, P.coverA (MonoidHom.id G) H * (c.rep B a x : G) * (P.coverA (MonoidHom.id G) H)⁻¹ =
    (c.rep B a (dilation x) : G)

omit [MeasurableSpace w.domain] [BorelSpace w.domain] in
set_option maxHeartbeats 900000 in
theorem Dilates.difference [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
    {c : Frame w.inverseLift} (h : c.Dilates B a H) {η : Measure w.inverseLift.domain}
    [IsFiniteMeasureOnCompacts η] (hm : η = B.rootVolume 1 a w.inverseLift)
    (hη : w.inverseLift.MeasureLaw η) :
    Q.rho (w.split.symm H) - P.rho H = -(2 * 2) := by
  obtain ⟨φ, hφ, hc, he⟩ := hη.conj 1 H
  have hd : φ ∘ c.quotient B a = c.quotient B a ∘ dilation := by
    funext x
    obtain ⟨y, hy, hy'⟩ := hc (c.rep B a x)
    have : y = c.rep B a (dilation x) := by
      apply Subtype.ext
      rw [hy, Subgroup.coe_one, one_mul, h x]
    exact hy'.trans (congrArg (Quotient.mk _) this)
  have hf := (c.continuous_quotient B a).measurable
  have hv := (c.volume_quotient B a).map_eq.trans hm.symm
  have hs : η.map φ = ENNReal.ofReal (Real.exp (-(2 * 2))) • η := by
    rw [← hv, Measure.map_map hφ hf, hd,
      ← Measure.map_map hf (show Measurable dilation by unfold dilation; fun_prop),
      dilation_volume, Measure.map_smul _ hf.aemeasurable]
  let K := c.quotient B a '' Metric.closedBall 0 1
  have := w.inverseLift.hausdorff_domain
  have hk : IsCompact K := (isCompact_closedBall _ _).image (c.continuous_quotient B a)
  have hk₀ : η K ≠ 0 := by
    rw [← hv, Measure.map_apply hf hk.measurableSet]
    exact (lt_of_lt_of_le (Metric.measure_ball_pos (volume.prod volume) (0 : ℂ × ℝ) one_pos)
      (measure_mono (Metric.ball_subset_closedBall.trans (subset_preimage_image _ _)))).ne'
  have hm' := congrArg (fun m : Measure w.inverseLift.domain => m K) (he.symm.trans hs)
  simp only [Measure.smul_apply, smul_eq_mul] at hm'
  have hreal := congrArg ENNReal.toReal ((ENNReal.mul_left_inj hk₀ hk.measure_lt_top.ne).mp hm')
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hreal
  exact Real.exp_injective hreal

end Frame
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
