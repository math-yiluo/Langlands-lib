import Langlands.Stabilization.Local.Weighted.TwistedCorrectionStatement
import Langlands.Stabilization.Local.Weighted.RationalCharacterProof
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Cancellation in the twisted correction family -/

noncomputable section
open Classical Filter Topology Langlands.GMFamily Langlands.LocalField Finset
open Langlands.Endoscopy.Weighted.LogGerm Langlands.LocalGalois
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped ContDiff
universe u v

namespace Langlands.Stabilization.Local.Weighted
namespace CorrectionAtOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (a : Submodule ℝ E)

private def Pos (S : Finset E) (α : a) : Prop :=
  α ≠ 0 ∧ ∃ δ ∈ restrictedRoots a S, ∃ q : ℚ, 0 < q ∧ α = (q : ℝ) • δ

private def weight (S : Finset E) (b : a → ℝ) (β : E) : ℝ :=
  if Pos a S (restrictedRoot a β) then Real.log (b (restrictedRoot a β)) else 0

private def vector (T : Finset E) (ρ : E → E) (b : a → ℝ) (S : Finset E) : a :=
  ∑ β ∈ T, weight a S b β • restrictedRoot a (ρ β)

private lemma vector_eq (T : Finset E) (ρ : E → E) (b : a → ℝ) (S : Finset E) :
    vector a T ρ b S = ∑ α ∈ restrictedRoots a (centralizerPositive a T S),
      Real.log (b α) • projectedRho a T ρ α := by
  let P := centralizerPositive a T S
  have hp : ∀ β ∈ P, restrictedRoot a β ∈ restrictedRoots a P :=
    fun _ h => mem_image_of_mem _ h
  have h : vector a T ρ b S = ∑ β ∈ P,
      Real.log (b (restrictedRoot a β)) • restrictedRoot a (ρ β) := by
    have hp' : P = T.filter (fun β => Pos a S (restrictedRoot a β)) := by
      ext β
      unfold P centralizerPositive
      rw [mem_filter, mem_filter]
      rfl
    rw [hp', sum_filter]
    refine sum_congr rfl fun β _ => ?_
    by_cases hβ : Pos a S (restrictedRoot a β) <;> simp only [weight, hβ, ite_true, ite_false, zero_smul]
  rw [h, ← sum_fiberwise_of_maps_to hp]
  refine sum_congr rfl ?_
  intro α hα
  have ha : Pos a S α := by
    obtain ⟨δ, hd, rfl⟩ := mem_image.mp hα
    exact (mem_filter.mp hd).2
  unfold projectedRho
  rw [Finset.smul_sum]
  refine sum_congr ?_ ?_
  · ext β
    simp only [P, centralizerPositive, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1, h.2⟩
    · rintro ⟨ht, rfl⟩
      exact ⟨⟨ht, ha⟩, rfl⟩
  · intro β hβ
    rw [(mem_filter.mp hβ).2]

private lemma product_eq (T : Finset E) (ρ : E → E) (b : a → ℝ) (S : Finset E)
    (Λ : StrongDual ℝ a) :
    centralizerProduct a T ρ b S Λ =
      Complex.exp ((((2 : ℝ)⁻¹ • Λ) (vector a T ρ b S) : ℂ) * Complex.I) := by
  rw [vector_eq]
  simp only [centralizerProduct, correctionFamily, rootCorrection, map_sum, map_smul,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul, Complex.exp_sum]
  exact prod_congr rfl fun _ _ => congrArg Complex.exp (by ring)

private lemma pos_imp {R S S' : Finset E} {v α : a} (hs : S ⊆ R)
    (had : ∀ δ ∈ R, (∀ t : ℝ, restrictedRoot a δ ≠ t • v) → (δ ∈ S ↔ δ ∈ S'))
    (Λ : StrongDual ℝ a) (hv : Λ v = 0) (hn : Λ α ≠ 0) : Pos a S α → Pos a S' α := by
  rintro ⟨ha, δ, hd, q, hq, he⟩
  obtain ⟨γ, hg, rfl⟩ := mem_image.mp hd
  refine ⟨ha, _, mem_image_of_mem _ ((had γ (hs hg) ?_).mp hg), q, hq, he⟩
  intro t ht
  exact hn (by rw [he, ht, map_smul, map_smul, hv, smul_zero, smul_zero])

@[local fun_prop] private lemma smooth_real : ContDiff ℝ ∞ Complex.ofReal :=
  Complex.ofRealCLM.contDiff

private lemma family (R T : Finset E) (ρ : E → E) (b : a → ℝ)
    (hρ : ∀ β ∈ T, ∃ s : ℝ, ρ β = s • β) : IsFamily R a (centralizerProduct a T ρ b) := by
  constructor
  · intro S _
    simp_rw [funext (product_eq a T ρ b S)]
    simp only [smul_apply, smul_eq_mul, Complex.ofReal_mul]
    fun_prop
  intro S hs S' hs' v had Λ hv
  rw [product_eq, product_eq]
  congr 3
  simp only [vector, map_sum]
  refine sum_congr rfl ?_
  intro β hβ
  by_cases hn : Λ (restrictedRoot a β) = 0
  · obtain ⟨s, he⟩ := hρ β hβ
    have hz : Λ (restrictedRoot a (ρ β)) = 0 := by
      rw [he, restrictedRoot, map_smul, map_smul]
      exact (congrArg (s • ·) hn).trans (smul_zero _)
    simp only [map_smul, smul_apply, hz, smul_zero]
  · have he : Pos a S (restrictedRoot a β) ↔ Pos a S' (restrictedRoot a β) :=
      ⟨pos_imp a (mem_powerset.mp (mem_filter.mp hs).1) had.2.2 Λ hv hn,
       pos_imp a (mem_powerset.mp (mem_filter.mp hs').1)
         (fun δ hd ht => (had.2.2 δ hd ht).symm) Λ hv hn⟩
    simp only [weight, he]

private lemma nz (T : Finset E) (ρ : E → E) (b : a → ℝ) (S : Finset E) (Λ : StrongDual ℝ a) :
    centralizerProduct a T ρ b S Λ ≠ 0 := by
  rw [product_eq]
  exact Complex.exp_ne_zero _

private lemma quotient (R T U : Finset E) (ρ τ : E → E) (b : a → ℝ)
    (hρ : ∀ β ∈ T, ∃ s : ℝ, ρ β = s • β) (hτ : ∀ β ∈ U, ∃ s : ℝ, τ β = s • β) :
    IsFamily R a (centralizerProduct a T ρ b / centralizerProduct a U τ b) := by
  have h := family a R T ρ b hρ
  have k := family a R U τ b hτ
  constructor
  · intro S _
    change ContDiff ℝ ∞ (fun Λ => centralizerProduct a T ρ b S Λ / centralizerProduct a U τ b S Λ)
    simp only [product_eq, ← Complex.exp_sub, smul_apply, smul_eq_mul, Complex.ofReal_mul]
    fun_prop
  intro S hs S' hs' v had Λ hv
  simp only [Pi.div_apply, h.2 S hs S' hs' v had Λ hv, k.2 S hs S' hs' v had Λ hv]

section Avoidance

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I]

omit [FiniteDimensional ℝ E] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private lemma avoid (X : Finset a) (χ : a → I → ℚ) (hn : ∀ α ∈ X, χ α ≠ 0) :
    ∃ v : I → F, ∀ α ∈ X, ∑ i, (χ α i : F) * v i ≠ 0 := by
  let φ : X → Module.Dual F (I → F) := fun α =>
    ∑ i, (χ α.val i : F) • LinearMap.proj i
  have he (α : X) (x : I → F) : φ α x = ∑ i, (χ α.val i : F) * x i := by
    simp [φ, LinearMap.sum_apply]
  have hp : ∀ α : X, ∃ x, φ α x ≠ 0 := by
    intro α
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (hn _ α.property)
    change χ α.val i ≠ 0 at hi
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    rw [he]
    simp [hi]
  let _ : Infinite F := Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists φ hp
  exact ⟨v, fun α h => (he ⟨α, h⟩ v) ▸ hv ⟨α, h⟩⟩

private lemma lift_line (v : I → F) :
    ∃ t : F → Torus F I, Tendsto t (𝓝 0) (𝓝 1) ∧
      ∀ᶠ z in 𝓝 (0 : F), ∀ i, (scalarExpChart F).symm ((t z i : F) - 1) = v i * z := by
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let e := scalarExpChart F
  have hs : 0 ∈ e.source ∧ e 0 = 0 := by
    have h := (exponentialChart (F := F) (A := F) Set.univ isOpen_univ (Set.mem_univ _)).choose_spec
    have he : ∀ x, e x = NormedSpace.exp x - 1 := h.2.2.2.2
    exact ⟨h.1, by simp [he]⟩
  let x (z : F) (i : I) := e (v i * z) + 1
  let t (z : F) (i : I) := if h : x z i ≠ 0 then Units.mk0 (x z i) h else 1
  have hm (i : I) : Tendsto (fun z => v i * z) (𝓝 0) (𝓝 0) := by
    have h := (tendsto_id (α := F) (x := 𝓝 0)).const_mul (v i)
    rw [mul_zero] at h
    exact h
  have hx (i : I) : Tendsto (fun z => x z i) (𝓝 0) (𝓝 1) := by
    have h := ((e.continuousAt hs.1).tendsto.comp (hm i)).add_const 1
    rw [hs.2, zero_add] at h
    exact h
  have he (i : I) : ∀ᶠ z in 𝓝 (0 : F), (t z i : F) = x z i := by
    filter_upwards [(hx i).eventually (isOpen_ne.mem_nhds (show (1 : F) ≠ 0 from one_ne_zero))]
      with z hz
    change x z i ≠ 0 at hz
    simp only [t, dite_eq_left hz, Units.val_mk0]
  refine ⟨t, tendsto_pi_nhds.mpr (fun i => Units.isEmbedding_val₀.tendsto_nhds_iff.mpr
    ((hx i).congr' ((he i).mono (fun _ h => h.symm)))), Filter.eventually_all.mpr ?_⟩
  intro i
  filter_upwards [he i, (hm i).eventually (e.open_source.mem_nhds hs.1)] with z hz hzi
  rw [hz, show x z i = e (v i * z) + 1 from rfl, add_sub_cancel_right]
  exact e.left_inv hzi

private lemma general_position (T : Finset E) (χ : a → I → ℚ)
    (hn : ∀ α ∈ (restrictedRoots a T).erase 0, χ α ≠ 0) :
    (𝓝[offRationalWalls a F T χ] (1 : Torus F I)).NeBot := by
  let := localNormedField F
  let X := (restrictedRoots a T).erase 0
  obtain ⟨v, hv⟩ := avoid a F X χ hn
  obtain ⟨t, ht, he⟩ := lift_line F v
  have hb := (rationalCharacterLaws (I := I) F).2.2.2.1
  have hh : Tendsto t (𝓝[≠] 0) (𝓝[offRationalWalls a F T χ] 1) := by
    rw [nhdsWithin, nhdsWithin, tendsto_inf, tendsto_principal]
    refine ⟨ht.mono_left inf_le_left, ?_⟩
    change ∀ᶠ z in 𝓝[≠] (0 : F), ∀ α ∈ X, rationalBase F (χ α) (t z) ≠ 0
    refine (Finset.eventually_all X).mpr ?_
    intro α ha
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,
      (ht.eventually (hb (χ α))).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hbz hnz
    change z ≠ 0 at hnz
    have hlog : logPairing F (χ α) (t z) = (∑ i, (χ α i : F) * v i) * z := by
      simp only [logPairing, hz, Finset.sum_mul, mul_assoc]
    rw [hbz, hlog]
    exact (map_ne_zero _).mpr (mul_ne_zero two_ne_zero (mul_ne_zero (hv α ha) hnz))
  exact hh.neBot

end Avoidance

omit [FiniteDimensional ℝ E] in
private lemma ray_iff {W : Finset E} {x y : E} (hy : y ∈ W) :
    rationalRay W y = rationalRay W x ↔ ∃ q : ℚ, 0 < q ∧ y = (q : ℝ) • x := by
  constructor
  · intro h
    have he : y ∈ rationalRay W y := mem_filter.mpr ⟨hy, 1, one_pos, by simp⟩
    rw [h] at he
    exact (mem_filter.mp he).2
  · rintro ⟨q, hq, rfl⟩
    ext z
    simp only [rationalRay, mem_filter]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p * q, mul_pos hp hq, by rw [Rat.cast_mul, mul_smul]⟩
    · rintro ⟨p, hp, rfl⟩
      have hn : (q : ℝ) ≠ 0 := by positivity
      exact ⟨p / q, div_pos hp hq, by rw [Rat.cast_div, ← mul_smul, div_mul_cancel₀ _ hn]⟩

private lemma weighted_sum (T U : Finset E) (ρ τ : E → E) (w : E → ℝ)
    (hs : ∀ β ∈ T ∪ U, ∑ γ ∈ rationalRay T β, ρ γ = ∑ γ ∈ rationalRay U β, τ γ)
    (hw : ∀ x ∈ T ∪ U, ∀ y ∈ T ∪ U, ∀ q : ℚ, 0 < q → y = (q : ℝ) • x → w y = w x) :
    ∑ β ∈ T, w β • restrictedRoot a (ρ β) = ∑ β ∈ U, w β • restrictedRoot a (τ β) := by
  let W := T ∪ U
  have hm : ∀ V ⊆ W, ∀ β ∈ V, rationalRay W β ∈ W.image (rationalRay W) :=
    fun _ h _ hβ => mem_image_of_mem _ (h hβ)
  rw [← sum_fiberwise_of_maps_to (hm T subset_union_left),
    ← sum_fiberwise_of_maps_to (hm U subset_union_right)]
  refine sum_congr rfl ?_
  intro C hC
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hC
  have hv (V : Finset E) (hV : V ⊆ W) (f : E → E) :
      ∑ y ∈ V with rationalRay W y = rationalRay W x, w y • restrictedRoot a (f y) =
        w x • restrictedRoot a (∑ y ∈ rationalRay V x, f y) := by
    unfold restrictedRoot
    rw [map_sum, Finset.smul_sum]
    refine sum_congr ?_ ?_
    · ext y
      rw [mem_filter]
      unfold rationalRay
      rw [mem_filter]
      exact and_congr_right fun hy => ray_iff (x := x) (hV hy)
    · intro y hy
      obtain ⟨hy', q, hq, he⟩ := mem_filter.mp hy
      rw [hw x hx y (hV hy') q hq he]
  rw [hv T subset_union_left, hv U subset_union_right, hs x hx]

private lemma comparison (T U : Finset E) (ρ τ : E → E) (b d : a → ℝ)
    (hs : ∀ β ∈ T ∪ U, ∑ γ ∈ rationalRay T β, ρ γ = ∑ γ ∈ rationalRay U β, τ γ)
    (hw : ∀ S : Finset E, ∀ x ∈ T ∪ U, ∀ y ∈ T ∪ U, ∀ q : ℚ, 0 < q → y = (q : ℝ) • x →
      weight a S b y - weight a S d y = weight a S b x - weight a S d x) :
    centralizerProduct a T ρ b / centralizerProduct a U τ b =
    centralizerProduct a T ρ d / centralizerProduct a U τ d := by
  funext S Λ
  have h := weighted_sum a T U ρ τ (fun x => weight a S b x - weight a S d x) hs (hw S)
  simp only [sub_smul, Finset.sum_sub_distrib] at h
  have hv : vector a T ρ b S - vector a U τ b S = vector a T ρ d S - vector a U τ d S :=
    by
      unfold vector
      rw [← sub_eq_zero, sub_sub_sub_comm, h, sub_self]
  simp only [Pi.div_apply, product_eq, ← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub,
    ← map_sub, hv]

private lemma pos_scale (S : Finset E) (α : a) (q : ℚ) (hq : 0 < q) :
    Pos a S ((q : ℝ) • α) ↔ Pos a S α := by
  have hn : (q : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨ha, δ, hd, p, hp, he⟩
    refine ⟨fun hz => ha (by rw [hz, smul_zero]), δ, hd, q⁻¹ * p, mul_pos (inv_pos.mpr hq) hp, ?_⟩
    rw [Rat.cast_mul, Rat.cast_inv, mul_smul, ← he, inv_smul_smul₀ hn]
  · rintro ⟨ha, δ, hd, p, hp, he⟩
    exact ⟨smul_ne_zero hn ha, δ, hd, q * p, mul_pos hq hp, by rw [he, Rat.cast_mul, mul_smul]⟩

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I : Type} [Fintype I]

private lemma content_pos (m : I → ℚ) (hm : m ≠ 0) : 0 < characterContent m := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hm
  exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ _, abs_pos.mpr hi⟩

private lemma content_scale (m : I → ℚ) (q : ℚ) (hq : 0 < q) :
    characterContent (q • m) = q * characterContent m := by
  simp only [characterContent, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hq, Finset.mul_sum]

private def constantBase (m : I → ℚ) := residueNormalizedAbsoluteValue F (characterContent m : F)

private lemma log_scale (m : I → ℚ) (hm : m ≠ 0) (q : ℚ) (hq : 0 < q) :
    ∀ᶠ t in 𝓝 (1 : Torus F I), rationalBase F m t ≠ 0 →
      Real.log (rationalBase F (q • m) t) - Real.log (constantBase F (q • m)) =
        Real.log (rationalBase F m t) - Real.log (constantBase F m) := by
  let A := residueNormalizedAbsoluteValue F
  have hn : A (q : F) ≠ 0 := (map_ne_zero _).mpr (Rat.cast_ne_zero.mpr hq.ne')
  have hc : A (characterContent m : F) ≠ 0 :=
    (map_ne_zero _).mpr (Rat.cast_ne_zero.mpr (content_pos m hm).ne')
  filter_upwards [(rationalCharacterLaws F).2.2.2.2 m q] with t ht
  intro hb
  unfold constantBase
  rw [ht, content_scale m q hq, Rat.cast_mul, map_mul, Real.log_mul hn hb, Real.log_mul hn hc]
  ring

private lemma weight_scale (W : Finset E) (χ : a → I → ℚ)
    (hn : ∀ α ∈ (restrictedRoots a W).erase 0, χ α ≠ 0)
    (hc : ∀ α ∈ (restrictedRoots a W).erase 0, ∀ q : ℚ, 0 < q →
      (q : ℝ) • α ∈ (restrictedRoots a W).erase 0 → χ ((q : ℝ) • α) = q • χ α) :
    ∀ᶠ t in 𝓝[offRationalWalls a F W χ] (1 : Torus F I),
      ∀ x ∈ W, ∀ y ∈ W, ∀ q : ℚ, 0 < q → y = (q : ℝ) • x → ∀ S : Finset E,
        weight a S (fun α => rationalBase F (χ α) t) y - weight a S (fun α => constantBase F (χ α)) y =
        weight a S (fun α => rationalBase F (χ α) t) x - weight a S (fun α => constantBase F (χ α)) x := by
  refine (Finset.eventually_all W).mpr fun x hx => (Finset.eventually_all W).mpr fun y hy => ?_
  by_cases h : ∃ p : ℚ, 0 < p ∧ y = (p : ℝ) • x
  · obtain ⟨p, hp, he⟩ := h
    have he' : restrictedRoot a y = (p : ℝ) • restrictedRoot a x := by
      rw [he, restrictedRoot, map_smul]
      rfl
    by_cases hz : restrictedRoot a x = 0
    · exact Eventually.of_forall fun t _ _ _ S => by simp only [weight, he', hz, smul_zero]
    have ha : restrictedRoot a x ∈ (restrictedRoots a W).erase 0 :=
      mem_erase.mpr ⟨hz, mem_image_of_mem _ hx⟩
    have hb : (p : ℝ) • restrictedRoot a x ∈ (restrictedRoots a W).erase 0 :=
      mem_erase.mpr ⟨smul_ne_zero (by positivity) hz, he' ▸ mem_image_of_mem (restrictedRoot a) hy⟩
    have heχ := hc _ ha p hp hb
    filter_upwards [(log_scale F _ (hn _ ha) p hp).filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hw
    intro _ _ _ S
    have hne := (show t ∈ offRationalWalls a F W χ from hw) _ ha
    simp only [weight, he', pos_scale a S _ p hp, heχ]
    split_ifs
    · exact ht hne
    · rfl
  · exact Eventually.of_forall fun _ p hp he => (h ⟨p, hp, he⟩).elim

end CorrectionAtOne

open CorrectionAtOne

/-- The comparison of the scaled and ordinary families is constant near the identity
in general position, uniformly in the parabolic and spectral parameter. -/
theorem twistedCorrectionRegularity : TwistedCorrectionRegularity.{u, v} := by
  intro F _ _ _ _ _ I _ E _ _ _ R a T U ρ τ χ X r r₀ c c₁
  refine ⟨?_, ?_, ?_⟩
  · intro t
    funext S Λ
    exact (div_mul_cancel₀ (r t S Λ) (nz a U τ (fun α => rationalBase F (χ α) t) S Λ)).symm
  · intro hρ hτ
    refine ⟨quotient a R T U ρ τ (fun α => constantBase F (χ α)) hρ hτ, ?_⟩
    intro t
    let b := fun α => rationalBase F (χ α) t
    exact ⟨family a R T ρ b hρ, family a R U τ b hτ, quotient a R T U ρ τ b hρ hτ⟩
  · intro hn hc hs l
    refine ⟨general_position a F (T ∪ U) χ hn, ?_⟩
    filter_upwards [weight_scale a F (T ∪ U) χ hn hc] with t ht
    exact comparison a T U ρ τ (fun α => rationalBase F (χ α) t)
      (fun α => constantBase F (χ α)) hs (fun S x hx y hy q hq he => ht x hx y hy q hq he S)

end Langlands.Stabilization.Local.Weighted
