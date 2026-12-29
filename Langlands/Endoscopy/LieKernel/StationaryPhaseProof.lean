import Langlands.Endoscopy.LieKernel.StationaryCutoff

/-! # Stationary phase at regular rational pairs -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter _root_.Topology Set Metric
open GroupScheme.Lie CharZeroLocalField Stationary Stationary.Norms StationaryAlgebra
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {x y z : Space G}

private theorem cancel_factors {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (s : ℂ) :
    (↑(b / c * d) : ℂ) * ((c / b) • ((↑d : ℂ)⁻¹ * s)) = s := by
  have hb' := Complex.ofReal_ne_zero.mpr hb.ne'
  have hc' := Complex.ofReal_ne_zero.mpr hc.ne'
  have hd' := Complex.ofReal_ne_zero.mpr hd.ne'
  rw [Complex.real_smul]
  push_cast
  field_simp

omit [CharZero F] in
private theorem factor_conj (g : rationalPoints G) (x : Space G) :
    lieDiscriminantFactor F (g • x) = lieDiscriminantFactor F x := by
  unfold lieDiscriminantFactor
  rw [LeviDescentActual.lieDiscriminant_smul_rational]

private theorem normalize_term (hP : P.IsKernel) (N : P.Normalization)
    (hx : Regular G x) (hy : Regular G y) (hzy : z ∈ Cartan G y)
    (hzx : ∃ g : rationalPoints G, g • x = z) {a : F} (ha : a ≠ 0)
    (q : LinearMap.BilinForm F (Space G ⧸ Cartan G y)) :
    (↑(N.b y / N.a * (lieDiscriminantFactor F (a • x) * lieDiscriminantFactor F y)) : ℂ) *
      contribution P N y z q a = term P y z q a ∧
    (↑(N.b y / N.a * (lieDiscriminantFactor F x * lieDiscriminantFactor F (a • y))) : ℂ) *
      contribution P N y z q a = term P y z q a := by
  obtain ⟨g, rfl⟩ := hzx
  have hz := regular_smul g hx
  have h₁ : lieDiscriminantFactor F (a • x) * lieDiscriminantFactor F y =
      lieDiscriminantFactor F (g • x) * lieDiscriminantFactor F (a • y) := by
    rw [← factor_conj g (a • x), ← scale_comm, factor_scale ha, factor_scale ha y,
      cartan_eq hy hz hzy]
    ring
  have hc := cancel_factors (N.toralPositive y hy) N.positive
    (mul_pos (factor_pos hz) (factor_pos (regular_scale hP.reductive ha hy)))
    (term P y (g • x) q a)
  rw [h₁, ← factor_conj g x]
  exact ⟨hc, hc⟩

/-- The fixed-pair stationary phase formula for the Fourier kernel. -/
theorem stationaryPhase : StationaryPhaseStatement.{u} := by
  intro F _ _ _ _ _ G _ _ ψ P hP x y hx hy
  obtain ⟨N⟩ := hP.normalization
  obtain ⟨S, q, hS, hq⟩ := exists_forms hP.reductive P.pairing hx hy
  obtain ⟨R, hR, he⟩ := reduce_to_sum hP N hx hy hS hq
  refine ⟨S, q, hS, hq, R, hR, ?_⟩
  intro a ha
  rw [← field_norm] at ha
  have ha' := norm_pos_iff.mp (hR.trans ha)
  have hn := fun z (hz : z ∈ S) => normalize_term hP N hx hy
    ((hS z).mp hz).1 ((hS z).mp hz).2 ha' (q z)
  obtain ⟨h₁, h₂⟩ := he a ha
  rw [Finset.mul_sum] at h₁ h₂
  have hx' : P.iHat (a • x) y = ∑ z ∈ S, term P y z (q z) a :=
    h₁.trans (Finset.sum_congr rfl fun z hz => (hn z hz).1)
  have hy' : P.iHat x (a • y) = ∑ z ∈ S, term P y z (q z) a :=
    h₂.trans (Finset.sum_congr rfl fun z hz => (hn z hz).2)
  exact ⟨hx'.trans hy'.symm, hy'⟩

/-- If the orbit misses the Cartan, both dilations give zero past one threshold. -/
theorem stationaryPhase_vanishes (hP : P.IsKernel) (hx : Regular G x) (hy : Regular G y)
    (hempty : ∀ g : rationalPoints G, g • x ∉ Cartan G y) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : F, R < LocalField.residueNormalizedAbsoluteValue F a →
      P.iHat (a • x) y = 0 ∧ P.iHat x (a • y) = 0 := by
  obtain ⟨S, q, hS, -, R, hR, h⟩ := stationaryPhase G ψ P hP x y hx hy
  have hs : S = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
    obtain ⟨hyz, g, rfl⟩ := (hS z).mp hz
    exact hempty g hyz
  refine ⟨R, hR, fun a ha => ?_⟩
  obtain ⟨he, hv⟩ := h a ha
  rw [hs, Finset.sum_empty] at hv
  exact ⟨he.trans hv, hv⟩

end Langlands.Endoscopy.LieKernel
