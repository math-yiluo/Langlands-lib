import Langlands.Endoscopy.Classification.TemperedForms
import Langlands.Analysis.LpLimitNorm
import Langlands.Representation.CompactCoefficient.AdmissibleRetraction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SquareIntegrableSemisimplicity
import Langlands.Representation.OrbitSpan
import Langlands.Representation.Unitary.SquareIntegrableProof
import Langlands.Topology.LocallyProfiniteProof

/-! # Unitarity from analytic temperedness via the smooth dual -/

noncomputable section
open MeasureTheory Filter Langlands.Analysis
open scoped InnerProductSpace

namespace Langlands.Endoscopy.Classification
universe g r

namespace TemperedForms

/-- The norms of translates coincide. Irreducibility then gives a bound
uniform in the exponent by spanning with translates of any nonzero vector. -/
private theorem of_invariant_norms {G Ω V : Type*} [Group G] [MeasurableSpace Ω]
    (μ : Measure Ω) [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (hi : ρ.IsIrreducible) (T : V →ₗ[ℂ] (Ω → ℂ)) (v : V) (hv : v ≠ 0)
    (hm : ∀ x p, 2 < p → MemLp (T x) (.ofReal p) μ)
    (hp : ∀ p, 2 < p → 0 < lpNorm (T v) (.ofReal p) μ)
    (hinv : ∀ g x p, 2 < p → lpNorm (T (ρ g x)) (.ofReal p) μ = lpNorm (T x) (.ofReal p) μ) :
    IsUnitarizable ρ := by
  have hdom : ∀ x, x ≠ 0 → ∀ y, ∃ C : ℝ, ∀ p, 2 < p →
      lpNorm (T y) (.ofReal p) μ ≤ C * lpNorm (T x) (.ofReal p) μ := by
    intro x hx y
    have hy : y ∈ Submodule.span ℂ (Set.range fun g => ρ g x) := by
      rw [span_range_orbit_eq_top hi hx]
      exact Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g, rfl⟩ := hz
      exact ⟨1, fun p h => by rw [one_mul, hinv g x p h]⟩
    | zero => exact ⟨0, fun p _ => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨A, hA⟩ := ha
      obtain ⟨B, hB⟩ := hb
      refine ⟨A + B, fun p h => ?_⟩
      rw [map_add, add_mul]
      have h1 : 1 ≤ ENNReal.ofReal p := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (lpNorm_add_le (hm a p h) h1).trans (add_le_add (hA p h) (hB p h))
    | smul a y _ hy =>
      obtain ⟨C,hC⟩ := hy
      refine ⟨‖a‖ * C, fun p h => ?_⟩
      rw [map_smul, lpNorm_const_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC p h) (norm_nonneg _)
  obtain ⟨N⟩ := nonempty_lpLimitNorm T v hv hm hp hdom
  let : Norm V := N.norm
  let : NormedAddCommGroup V := NormedAddCommGroup.ofCore N.core
  let : NormedSpace ℂ V := NormedSpace.ofCore N.core
  let : InnerProductSpace ℂ V := InnerProductSpace.ofNorm ℂ N.parallelogram
  refine ⟨{ toInnerProductCore := InnerProductSpace.toCore, invariant := ?_ }⟩
  intro g x y
  have he (z : V) : ‖ρ g z‖ = ‖z‖ := by
    apply tendsto_nhds_unique (N.tendsto _)
    apply (N.tendsto z).congr'
    filter_upwards [eventually_two_lt] with p h
    rw [hinv g z p h]
  change ⟪ρ g x, ρ g y⟫_ℂ = ⟪x,y⟫_ℂ
  rw [inner_eq_sum_norm_sq_div_four, inner_eq_sum_norm_sq_div_four x y]
  simp only [← map_smul, ← map_add, ← map_sub, he]

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- Choose representatives modulo the image of a stabilizer. This gives a
continuous linear family of scalar coefficients with the descended norms. -/
private theorem exists_coefficients (c : UnitaryCentralCharacter ρ) (v : V)
    (hv : IsSmoothVector ρ v) :
    ∃ T : SmoothDual ρ →ₗ[ℂ] (G ⧸ Subgroup.center G → ℂ),
      (∀ ℓ, Continuous (T ℓ)) ∧ ∀ ℓ q, ‖T ℓ q‖ = c.coefficientNorm ℓ.val v q := by
  obtain ⟨K,hK⟩ := hv
  let Q := G ⧸ Subgroup.center G
  let J : Subgroup Q := K.toSubgroup.map (QuotientGroup.mk' (Subgroup.center G))
  let : DiscreteTopology (Q ⧸ J) := QuotientGroup.discreteTopology (by
    unfold J
    rw [Subgroup.coe_map]
    exact QuotientGroup.isOpenMap_coe _ K.isOpen)
  have hs (y : Q ⧸ J) : ∃ g : G, ((g : Q) : Q ⧸ J) = y := by
    obtain ⟨q,rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g,rfl⟩
  choose s hs using hs
  let T : SmoothDual ρ →ₗ[ℂ] (Q → ℂ) :=
    { toFun := fun ℓ q => ℓ.val (ρ (s (q : Q ⧸ J)) v)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨T, fun ℓ => ?_, fun ℓ q => ?_⟩
  · exact (continuous_of_discreteTopology (f := fun y => ℓ.val (ρ (s y) v))).comp
      QuotientGroup.continuous_mk
  · let g := s (q : Q ⧸ J)
    have hj : (g : Q)⁻¹ * q ∈ J := QuotientGroup.eq.mp (hs (q : Q ⧸ J))
    obtain ⟨k,hk,hq⟩ := hj
    have hq' : ((g*k : G) : Q) = q := by
      rw [QuotientGroup.mk_mul, ← QuotientGroup.mk'_apply, ← QuotientGroup.mk'_apply
        (Subgroup.center G) k, hq, QuotientGroup.mk'_apply, mul_inv_cancel_left]
    change ‖ℓ.val (ρ g v)‖ = _
    rw [← hq', c.coefficientNorm_mk]
    change _ = ‖ℓ.val (ρ (g*k) v)‖
    have hkv : ρ k v = v := hK ⟨k,hk⟩
    rw [map_mul, Module.End.mul_apply, hkv]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]

theorem of_tempered (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
    (hi : ρ.IsIrreducible) (ht : IsTemperedModCenter ρ μ) : IsUnitarizable ρ := by
  have hcof : ∀ K : OpenSubgroup G, ∃ L : OpenSubgroup G, IsCompact (L : Set G) ∧ L ≤ K :=
    fun K => ((Langlands.Topology.LocallyProfiniteProof.vanDantzig G).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 K K.mem_nhds_one
  obtain ⟨ha,c,hc⟩ := ht
  have hid := CompactSplitting.isIrreducible_smoothContragredient hcof ρ ha hi
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  obtain ⟨ℓ,hℓ⟩ := exists_smoothDual_apply_ne_zero_of_compact_cofinal hcof ρ ha.1 hv
  obtain ⟨T,hT,he⟩ := exists_coefficients c v (ha.1 v)
  have hm (a : SmoothDual ρ) (p : ℝ) (h : 2 < p) : MemLp (T a) (.ofReal p) μ := by
    have h' := hc a v (p - 2) (by linarith)
    rw [show 2 + (p - 2) = p by ring] at h'
    exact h'.of_le (hT a).aestronglyMeasurable (Eventually.of_forall fun q => by
      rw [he, Real.norm_of_nonneg (c.coefficientNorm_nonneg _ _ _)])
  have hu : IsUnitarizable (smoothContragredient ρ) := by
    refine of_invariant_norms μ hid T ℓ (fun h => hℓ (by rw [h]; rfl)) hm ?_ ?_
    · intro p h
      refine lt_of_le_of_ne lpNorm_nonneg fun hz => hℓ ?_
      have haez := (lpNorm_eq_zero (hm ℓ p h) (by positivity)).mp hz.symm
      have hz' := Measure.eq_of_ae_eq haez (hT ℓ) continuous_zero
      have h0 := he ℓ (QuotientGroup.mk (1 : G))
      rw [hz', Pi.zero_apply, norm_zero, c.coefficientNorm_mk] at h0
      simpa [matrixCoefficient] using h0.symm
    · intro g a p h
      have hn (b : SmoothDual ρ) :
          lpNorm (T b) (.ofReal p) μ = lpNorm (c.coefficientNorm b.val v) (.ofReal p) μ := by
        rw [← lpNorm_norm (hm b p h).aestronglyMeasurable, funext (he b)]
      rw [hn, hn]
      have heq : c.coefficientNorm (smoothContragredient ρ g a).val v =
          (c.coefficientNorm a.val v) ∘ (fun q => QuotientGroup.mk g⁻¹ * q) := by
        funext q
        obtain ⟨k,rfl⟩ := QuotientGroup.mk_surjective q
        rw [Function.comp_apply, ← QuotientGroup.mk_mul, c.coefficientNorm_mk, c.coefficientNorm_mk]
        change ‖a.val (ρ g⁻¹ (ρ k v))‖ = ‖a.val (ρ (g⁻¹ * k) v)‖
        rw [map_mul, Module.End.mul_apply]
      rw [heq]
      exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving
        (hc a v 1 one_pos).aestronglyMeasurable
        (measurePreserving_mul_left μ (QuotientGroup.mk g⁻¹)))
  exact (HarishChandraSchwartz.isUnitarizable_smoothContragredient_of_admissible hcof
    (isAdmissible_smoothContragredient_of_compact_cofinal hcof ρ ha) hu).of_injective
      (smoothBidual ha.1) (smoothBidual_injective_of_compact_cofinal hcof ρ ha.1)

end TemperedForms

theorem temperedForms : TemperedFormsStatement.{g,r} := by
  constructor
  · intro G _ _ _ _ _ _ _ _ μ _ V _ _ ρ hi ht
    exact TemperedForms.of_tempered μ hi ht
  · intro H c h
    let := borel (H.X ⧸ Subgroup.center H.X)
    have : BorelSpace (H.X ⧸ Subgroup.center H.X) := ⟨rfl⟩
    exact TemperedForms.of_tempered Measure.haar c.val.exists_eq.choose_spec.1 h

end Langlands.Endoscopy.Classification
