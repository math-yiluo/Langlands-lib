import Langlands.Stabilization.Spectral.RadiusInterchange
import Langlands.Stabilization.Spectral.HeightSupportProof
import Langlands.Stabilization.Spectral.CharacterSpectrumProof
import Langlands.Stabilization.Spectral.InvariantSupportProof
import Langlands.Stabilization.Spectral.GeometricSelectionProof
import Langlands.Stabilization.Spectral.InducedSliceProof
import Langlands.Stabilization.Spectral.FixedRadiusProof
import Langlands.TraceFormula.Ordinary.HeckeSlices
import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum
import Langlands.TraceFormula.TwistedDiscrete.EllipticRows
import Langlands.TraceFormula.TwistedDiscrete.SelectedFourier
import Langlands.Analysis.OperatorTraceProof
import Langlands.Global.AdelicLocalInclusion
import Langlands.Global.AdelicL2CommonLevel
import Langlands.Global.AdelicIntertwiningNormalizedLevi

/-! # Uniform absolute convergence and Fourier interchange over the Hecke pairs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct RealInnerProductSpace FourierTransform
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u w

open Langlands.Analysis

/-- The compact away subgroup for the empty exceptional set imposes
uniform integrality on the local level family. -/
private theorem AdelicLevels.isRestrictedLevel {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] (L : AdelicLevels F G) :
    IsRestrictedLevel (G := G) L.L := by
  refine ⟨L.compact, ?_, L.eventual⟩
  let K := CanonicalSelectedTrace.outside (G := G) L.L ∅
  let C := K.map (finite F G).toMonoidHom
  have hc : IsCompact (C : Set (FiniteAdelicGroupPoints F G)) :=
    (compact_outside L ∅).image (finite F G).continuous
  apply isUniformlyIntegral_of_le_finiteLocalImage hc
  intro v k hk
  let g := ofPlace F G (.inr v) k
  have he : ofFinite F G (finite F G g) = g :=
    ofFinite_finite_of_atPlace_inl fun w => atPlace_ofPlace_of_ne F G _ _ (by simp) k
  have hg : g ∈ K := by
    refine ⟨?_, fun w hw => (Finset.notMem_empty w hw).elim, fun w _ => ?_⟩
    · rw [← he, infinite_ofFinite]
    · by_cases hw : w = v
      · subst w
        rw [show atPlace F G (.inr v) g = k from atPlace_ofPlace_same F G _ k]
        exact hk
      · rw [show atPlace F G (.inr w) g = 1 from atPlace_ofPlace_of_ne F G _ _ (by simpa) k]
        exact (L.L w).one_mem
  refine ⟨finite F G g, ⟨g, hg, rfl⟩, ?_⟩
  change atPlace F G (.inr v) (ofFinite F G (finite F G g)) = k
  rw [he]
  exact atPlace_ofPlace_same F G _ k

section Bounds

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom}
  {hG : IsConnectedReductive G} {A : Type u} [NormedAddCommGroup A]
  [InnerProductSpace ℝ A] [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A]
  {B : Datum hG A} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
  (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
  {J : Type} {W : J → Submodule ℂ E} [∀ j, CompleteSpace (W j)] (U : E ≃ₗᵢ[ℂ] E)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsCompact (K : Set (AdelicGroupPoints F G)))
  (f : CompactTest F G) (hf : ∀ k ∈ K, ∀ g, f.val (k * g) = f.val g)

omit [MeasurableSpace A] [BorelSpace A] in
/-- At any frequency the norm of the test is that of the test at zero. -/
private theorem compressed_bound (j : J) (p : A) (x : W j) :
    ‖Slice.compressedTest (B := B) f.integrable hρ hm W U j p x‖ ≤
      (∫ g, ‖B.test f.val 0 g‖ ∂Measure.haar) * ‖x‖ := by
  refine ((W j).norm_orthogonalProjectionOnto_apply_le _).trans ?_
  change ‖integratedOperator Measure.haar hρ hm (B.test f.val p)
    (B.integrable_test f.integrable p) (U (x : E))‖ ≤ _
  rw [integratedOperator_apply]
  apply (norm_integral_le_integral_norm _).trans
  simp only [norm_smul, hρ, U.norm_map, Submodule.norm_coe, Datum.test_apply,
    norm_mul, Circle.norm_coe, integral_mul_const, le_refl]

include hK hf in
private theorem uniform_trace_bound (R : EllipticRows hs B ρ W K) (S : Slice B)
    (hz : ∀ x y, ρ (B.lift x) y = y) :
    ∃ w : J → ℝ, Summable w ∧ ∀ j p,
      ‖operatorTrace (Slice.compressedTest (B := B) f.integrable hρ hm W U j p)‖ ≤ w j := by
  let g := (ellipticTest hs R.X)^[2 * (R.exponent + 1)] f
  let Q := R.counting.rows (Nat.lt_succ_self R.exponent) R.basis
  let m := ∫ a, ‖B.test g.val 0 a‖ ∂Measure.haar
  refine ⟨fun j => (∑' i, Q.weight j i) * m, Q.labels.mul_right m, ?_⟩
  intro j p
  have ht := (R.traceNormEstimate hρ hm U hK f hf S hz).2.1 j p
  have h := operatorTraceBasis (W j) _ _ (Q.basis j) ht
  dsimp only
  rw [h.2, traceIn, ← tsum_mul_right]
  refine (norm_tsum_le_tsum_norm h.1).trans
    (h.1.tsum_le_tsum (fun i => ?_) ((Q.rows j).mul_right m))
  have hn := (Q.basis j).orthonormal.norm_eq_one i
  refine (R.comparison hρ hm U hK f hf j i p (Q.basis j i)).trans
    (mul_le_mul_of_nonneg_left ?_ (Q.nonneg j i))
  refine (norm_inner_le_norm (Q.basis j i) _).trans ?_
  rw [hn, one_mul]
  simpa only [hn, mul_one] using
    compressed_bound (B := B) (W := W) hρ hm U g j p (Q.basis j i)

end Bounds

private theorem uniform_weighted {J A I : Type*} [Fintype I]
    {t : J → A → ℂ} {r : I → J → A → ℂ}
    (ht : ∃ w : J → ℝ, Summable w ∧ ∀ j p, ‖t j p‖ ≤ w j)
    (hr : ∀ i, ∃ w : J → ℝ, Summable w ∧ ∀ j p, ‖r i j p‖ ≤ w j)
    (c : I → ℂ) : ∃ w : J → ℝ, Summable w ∧
      ∀ j p, ‖t j p + ∑ i, c i * r i j p‖ ≤ w j := by
  obtain ⟨a, ha, ha'⟩ := ht
  choose b hb hb' using hr
  refine ⟨fun j => a j + ∑ i, ‖c i‖ * b i j,
    ha.add (summable_sum (s := Finset.univ) fun i _ => (hb i).mul_left ‖c i‖), ?_⟩
  intro j p
  refine (norm_add_le _ _).trans (add_le_add (ha' j p) ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hb' i j p) (norm_nonneg _)

/-- The summable majorant has countable support. Each trace vanishes outside
this same support simultaneously at every frequency. -/
private theorem exchange_uniform {J A : Type*} [MeasureSpace A] (t : J → A → ℂ)
    {w : J → ℝ} (hw : Summable w) (ht : ∀ j p, ‖t j p‖ ≤ w j)
    (hi : ∀ j, Integrable (t j)) (hb : Summable (fun j => ∫ p, ‖t j p‖)) :
    Integrable (fun p => ∑' j, t j p) ∧
    HasSum (fun j => ∫ p, t j p) (∫ p, ∑' j, t j p) := by
  let s := Function.support w
  have : Countable s := hw.countable_support.to_subtype
  have h0 (j : J) (hj : j ∉ s) (p : A) : t j p = 0 :=
    norm_le_zero_iff.mp ((ht j p).trans (le_of_eq (not_ne_iff.mp hj)))
  have hs (p : A) : HasSum (fun j : s => t j.val p) (∑' j, t j p) := by
    refine (hasSum_subtype_iff_of_support_subset (f := fun j => t j p)
      (Function.support_subset_iff'.mpr (fun j hj => h0 j hj p))).mpr ?_
    exact (Summable.of_norm (hw.of_nonneg_of_le (fun j => norm_nonneg (t j p))
      (fun j => ht j p))).hasSum
  have h := SelectedFourier.exchange volume (fun j : s => t j.val) _ hs (fun j => hi j.val)
    (hb.comp_injective Subtype.val_injective)
  refine ⟨h.1, (hasSum_subtype_iff_of_support_subset (s := s) ?_).mp h.2⟩
  apply Function.support_subset_iff'.mpr
  intro j hj
  simp only [h0 j hj, integral_zero]

private theorem fourier_exchange {J A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] [MeasurableSpace A] [BorelSpace A] (t : J → A → ℂ)
    {w : J → ℝ} (hw : Summable w) (ht : ∀ j p, ‖t j p‖ ≤ w j)
    (hb : Summable (fun j => ∫ p, ‖t j p‖)) (X : A)
    (hi : ∀ j, Integrable (fun p => (𝐞 ⟪X, p⟫ : ℂ) * t j p)) :
    let value := fun j => ∫ p, (𝐞 ⟪X, p⟫ : ℂ) * t j p
    Summable (fun j => ‖value j‖) ∧ HasSum value (∫ p, (𝐞 ⟪X, p⟫ : ℂ) * ∑' j, t j p) := by
  let u := fun j p => (𝐞 ⟪X, p⟫ : ℂ) * t j p
  have hn (j : J) (p : A) : ‖u j p‖ = ‖t j p‖ := by
    simp only [u, norm_mul, Circle.norm_coe, one_mul]
  have hu : Summable (fun j => ∫ p, ‖u j p‖) := by simpa only [hn] using hb
  refine ⟨hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => norm_integral_le_integral_norm _), ?_⟩
  have he := (exchange_uniform u hw (fun j p => (hn j p).le.trans (ht j p)) hi hu).2
  simpa only [u, tsum_mul_left] using he

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 11000000 in
/-- Sum before Fourier integration on the full fixed-radius family. -/
theorem radiusInterchange : RadiusInterchangeStatement.{u,w} := by
  classical
  intro F _ _ G _ _ _ A _ _ _ _ _ D B κ R h m n R₀ R₁ L V K hθK hωK s C f P label labels radius T
  have hd : DistinctLabels labels V := by
    apply distinctLabels_of_zero_extension
    rintro ⟨i, a, ha, rfl⟩ x hx
    simp only [label, heckeLabel, awayHeckeValue, dite_eq_right hx]
  have hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G := by
    obtain ⟨e, he⟩ := R.geometric.1
    intro g hg
    rw [he]
    exact map_mem_canonicalSubgroup e hg
  have hz : ∀ l x y, P.ρP l (B.lift x) y = y := fun l x =>
    (inducedSlice (R.P l)).2 (R.source h l) _ (B.lift_mem x)
      (B.fixed _ (B.lift_mem x) (B.theta_lift hθ x))
  let Q₀ : CountedDiscreteSpectrum D.hsmooth B.action :=
    ((characterSpectrum D.hsmooth _ B.ξ B.continuous_ξ B.normOne).2.2 R₀).choose
  let Q₁ : ∀ l, CountedDiscreteSpectrum D.hsmooth (P.ρP l) := fun l =>
    ((characterSpectrum D.hsmooth _ B.ξ B.continuous_ξ B.normOne).2.2 (R₁ l)).choose
  have hb := (traceable_and_labelTraceBound B L.L V hd (compact_outside L V)
    L.eventual P hθ hz Q₀ Q₁ f).2
  have hbound : ∃ w : labels → ℝ, Summable w ∧ ∀ j p, ‖T j.val p‖ ≤ w j := by
    obtain ⟨U, hU, hf⟩ := f.exists_level
    obtain ⟨S⟩ := nonempty_slice B
    obtain ⟨E⟩ := Q₀.rows B.norm_action B L.L V hd (compact_outside L V) L.eventual hU
    have E' := fun l => (Q₁ l).rows (P.norm_ρP l) B L.L V hd (compact_outside L V) L.eventual hU
    exact uniform_weighted
      (t := fun (j : labels) p => operatorTrace (mainOp j.val L.L V B f.integrable p))
      (r := fun (i : R.Pair) (j : labels) p => operatorTrace
        ((piDisc j.val L.L V B P f.integrable p).proper i))
      (uniform_trace_bound B.norm_action B.orbit B.U (finiteLevel_compact hU) f hf E S
        (B.action_lift hθ))
      (fun i : R.Pair => uniform_trace_bound (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
        (P.twistOp i) (finiteLevel_compact hU) f hf (E' i.1).some S (hz i.1))
      (fun i => ((R.levi i.1).coefficient i.2.val : ℂ))
  refine ⟨hbound, ?_⟩
  obtain ⟨w, hw, hw'⟩ := hbound
  obtain ⟨_, _, z, hgen, _, hheight⟩ := heightSupport R h s L.L V
  have geo := geometricSelection.{0} D.hG D.hsmooth B.θ R.geometric.1 B.ω R.continuous V
  have hinv := (invariantSupport D.hsmooth L.L L.isRestrictedLevel V B (compact_outside L V) hθK
    (fun g hg => (geo.1 g).mpr hg) hωK P f.integrable).2
  refine ⟨z, hgen, ?_⟩
  intro t pairs term total
  let inc : pairs → labels := fun i => ⟨label i.val, i.val, Set.mem_univ _, rfl⟩
  have hlabel : Function.Injective label := heckeLabel_injective D.hsmooth V (L.away V)
  have hinc : Function.Injective inc := fun _ _ he =>
    Subtype.ext (hlabel (congrArg Subtype.val he))
  have hm : Summable (fun i : pairs => w (inc i)) := hw.comp_injective hinc
  have hm' (i : pairs) (p : A) : ‖term i p‖ ≤ w (inc i) := hw' (inc i) p
  have hi (i : pairs) : Integrable (term i) :=
    (coefficient_zero_split (label i.val) L.L V B P f.integrable (hb.1 (label i.val) (inc i).property)).1
  have hs : Summable (fun i : pairs => ∫ p, ‖term i p‖) := by
    have hres := hb.2.comp_injective hinc
    exact hres
  have he := exchange_uniform term hm hm' hi hs
  refine ⟨fun p => hm.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hm' i p),
    tendstoUniformly_tsum hm hm', he.1, ?_, ?_⟩
  · rw [hinv labels radius t, hheight f.integrable _ radius t]
    let admissible := {j ∈ labels | IsInvariantLabel V B.θ B.ω j}
    let Y := {j : Label F G D.hsmooth // (j ∈ admissible ∧ ∀ x, j.ν (z x) = 0) ∧ radius j.ν = t}
    let e : pairs → Y := fun i => ⟨label i.val,
      ⟨⟨(inc i).property, i.property.1⟩, i.property.2.1⟩, i.property.2.2⟩
    have he' : Function.Bijective e := by
      constructor
      · exact fun _ _ heq => Subtype.ext (hlabel (congrArg Subtype.val heq))
      · rintro ⟨j, ⟨⟨⟨a, _, rfl⟩, hj⟩, hz'⟩, ht⟩
        exact ⟨⟨a, hj, hz', ht⟩, rfl⟩
    change (∫ p, ∑' i, term i p) = ∑' j : Y, coefficient j.val L.L V B P f.integrable 0
    rw [← he.2.tsum_eq]
    simp_rw [coefficient_zero]
    exact (Equiv.ofBijective e he').tsum_eq (fun j : Y => ∫ p, T j.val p)
  · intro X
    exact fourier_exchange term hm hm' hs X (fun i =>
      integrable_coefficient (label i.val) L.L V B P f.integrable (hb.1 (label i.val) (inc i).property) X)

end Langlands.Stabilization.Spectral
