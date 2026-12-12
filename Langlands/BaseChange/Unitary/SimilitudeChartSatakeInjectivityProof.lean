import Langlands.BaseChange.Unitary.SimilitudeSortedCartan
import Langlands.BaseChange.Unitary.SimilitudeChartNormVanishing
import Langlands.BaseChange.Unitary.SimilitudeChartSatakeInjectivity

/-! # Proof of the injectivity of the product Satake transform of the relative similitude groups

See `SimilitudeChartSatakeInjectivityProof.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis MeasureTheory Topology
open Langlands.Shimura

namespace Langlands.BaseChange.Unitary

section Finiteness

variable {P N : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [Group N]

/-- For a function of compact support on a topological group, an open subgroup `K`, a
homomorphism `ρ : N →* P` and a point `y`, only finitely many classes of `N` modulo `ρ⁻¹ K`
contain a point `u` with `f (y ρ(u)) ≠ 0`. -/
theorem finite_classes_ne_zero {K : Subgroup P} (hK : IsOpen (K : Set P)) {f : P → ℂ}
    (hf : IsCompact (tsupport f)) (ρ : N →* P) (y : P) :
    {q : N ⧸ K.comap ρ | ∃ u : N, (u : N ⧸ K.comap ρ) = q ∧ f (y * ρ u) ≠ 0}.Finite := by
  classical
  obtain ⟨s, -, hs⟩ := hf.elim_nhds_subcover (fun x => {z : P | x⁻¹ * z ∈ K}) fun x _ => by
      refine (hK.preimage (by fun_prop : Continuous fun z : P => x⁻¹ * z)).mem_nhds ?_
      show x⁻¹ * x ∈ K
      rw [inv_mul_cancel]
      exact K.one_mem
  let S (x : P) : Set (N ⧸ K.comap ρ) :=
    {q | ∃ u : N, (u : N ⧸ K.comap ρ) = q ∧ x⁻¹ * (y * ρ u) ∈ K}
  have hS (x : P) : (S x).Subsingleton := by
    rintro _ ⟨u, rfl, h⟩ _ ⟨u', rfl, h'⟩
    refine QuotientGroup.eq.mpr ?_
    have h2 := K.mul_mem (K.inv_mem h) h'
    have e : (x⁻¹ * (y * ρ u))⁻¹ * (x⁻¹ * (y * ρ u')) = ρ (u⁻¹ * u') := by
      rw [map_mul, map_inv]
      group
    rw [e] at h2
    exact h2
  refine (s.finite_toSet.biUnion fun x _ => (hS x).finite).subset ?_
  rintro _ ⟨u, rfl, hu⟩
  have hmem := hs (subset_tsupport _ hu)
  rw [Set.mem_iUnion₂] at hmem
  obtain ⟨x, hx, hxu⟩ := hmem
  exact Set.mem_biUnion hx ⟨u, rfl, hxu⟩

end Finiteness

section Chart

set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

attribute [local instance high] SimilitudeModel.borelMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*} [Fintype I] [Nonempty I]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} [NeZero n] (D : SimilitudeChartDatum (F₀ := F₀) F n)

namespace SimilitudeChartDatum

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem cartanOrd₀_mul (s t : D.T₀) :
    D.cartanOrd₀ (s * t) = D.cartanOrd₀ s + D.cartanOrd₀ t := by
  funext i
  exact (D.relative i).base.diagonalOrd_mul (s i) (t i)

/-- The Cartan cocharacter of the product torus, as a homomorphism to the multiplicative group
of integer vectors. -/
def cartanOrdHom₀ :
    D.T₀ →* Multiplicative (∀ i, (D.relative i).base.unitary.W → Fin n → ℤ) :=
  MonoidHom.mk' (fun t => Multiplicative.ofAdd (D.cartanOrd₀ t)) fun s t => by
    rw [D.cartanOrd₀_mul, ofAdd_add]

omit [Fintype I] [Nonempty I] [NeZero n] in
theorem cartanOrdHom₀_apply (t : D.T₀) :
    D.cartanOrdHom₀ t = Multiplicative.ofAdd (D.cartanOrd₀ t) := rfl

omit [Fintype I] [Nonempty I] in
theorem cartanOrdHom₀_eq_one_of_mem {k : D.T₀} (hk : D.torusι₀ k ∈ D.K₀) :
    D.cartanOrdHom₀ k = 1 := by
  rw [cartanOrdHom₀_apply, ← ofAdd_zero]
  congr 1
  funext i
  exact ((D.relative i).base.mem_K_iff_diagonalOrd_eq_zero (k i)).mp (hk i (Set.mem_univ i))

omit [Fintype I] [Nonempty I] in
/-- Torus points in the same class modulo the product level have the same Cartan
cocharacter. -/
theorem cartanOrd₀_eq_of_mem {a b : D.T₀} (h : D.torusι₀ (a⁻¹ * b) ∈ D.K₀) :
    D.cartanOrd₀ a = D.cartanOrd₀ b := by
  have h1 := D.cartanOrdHom₀_eq_one_of_mem h
  rw [map_mul, map_inv, inv_mul_eq_one] at h1
  exact h1

omit [Fintype I] [Nonempty I] in
theorem apply_mul_mul_of_mem {f : SchwartzBruhat D.P₀}
    (hf : f ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀) {k k' : D.P₀} (hk : k ∈ D.K₀)
    (hk' : k' ∈ D.K₀) (y : D.P₀) : f (k * y * k') = f y :=
  calc f (k * y * k') = f (k * y) := hf.2 ⟨k', hk'⟩ (k * y)
    _ = f y := hf.1 ⟨k, hk⟩ y

omit [Nonempty I] in
/-- **Vanishing of the Satake coefficients.** If the Satake transform of a bi-`K₀`-invariant
test function vanishes at every unramified character of the product torus, then all its Satake
coefficients vanish: the transform at the characters factoring through the Cartan cocharacter
is a finite linear combination of distinct characters of the dual group, so Dedekind's
independence of characters applies. -/
theorem satakeCoefficient₀_eq_zero_of_satakeTransform₀ {f : SchwartzBruhat D.P₀}
    (hf : f ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀)
    (h : ∀ χ : D.UnramifiedProductCharacter, D.satakeTransform₀ f χ.val = 0) (t : D.T₀) :
    D.satakeCoefficient₀ f t = 0 := by
  classical
  have hsc := D.secondCountableTopology_T₀
  have hσ := fun i => (D.relative i).base.sigmaFinite_torusHaar
  have hB := D.borelSpace_T₀
  let Λ := Multiplicative (∀ i, (D.relative i).base.unitary.W → Fin n → ℤ)
  let U : Subgroup D.T₀ := D.K₀.comap D.torusι₀
  let c : D.T₀ → ℂ := D.satakeCoefficient₀ f
  have hc (a k : D.T₀) (hk : k ∈ U) : c (a * k) = c a :=
    D.satakeCoefficient₀_mul_of_mem_K hf a k hk
  have hord (a k : D.T₀) (hk : k ∈ U) : D.cartanOrdHom₀ (a * k) = D.cartanOrdHom₀ a := by
    rw [map_mul, D.cartanOrdHom₀_eq_one_of_mem hk, mul_one]
  let C : D.T₀ ⧸ U → ℂ := Quotient.lift c fun a b hab => by
    have hab' : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
    rw [← hc a (a⁻¹ * b) hab', mul_inv_cancel_left]
  let L : D.T₀ ⧸ U → Λ := Quotient.lift D.cartanOrdHom₀ fun a b hab => by
    have hab' : a⁻¹ * b ∈ U := QuotientGroup.leftRel_apply.mp hab
    rw [← hord a (a⁻¹ * b) hab', mul_inv_cancel_left]
  have hL : Function.Injective L := by
    intro p p' hpp
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective p
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective p'
    have hab : D.cartanOrd₀ a = D.cartanOrd₀ b := hpp
    exact QuotientGroup.eq.mpr (D.torusι₀_inv_mul_mem_K₀ hab)
  have hfin := D.finite_satakeCoefficient₀_ne_zero f
  let s := hfin.toFinset
  have hzero (q : D.T₀ ⧸ U) (hq : q ∉ s) : C q = 0 := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    by_contra h0
    exact hq ((Set.Finite.mem_toFinset _).mpr ⟨a, rfl, h0⟩)
  have hcountT : Countable (D.T₀ ⧸ U) := countable_quotient_of_isOpen D.isOpen_comap_K₀
  have : ∀ i, MeasurableMul (D.relative i).base.T := fun i => inferInstance
  have : ∀ i, (D.relative i).base.torusHaar.IsMulLeftInvariant := fun i => by
    unfold SimilitudeModel.torusHaar; infer_instance
  have := Measure.pi.isMulLeftInvariant (μ := fun i => (D.relative i).base.torusHaar)
  have hsum (ψ : Λ →* ℂˣ) : ∑ q ∈ s, C q * (ψ (L q) : ℂ) = 0 := by
    let χ : D.T₀ →* ℂˣ := ψ.comp D.cartanOrdHom₀
    have hχ : ∀ k, D.torusι₀ k ∈ D.K₀ → χ k = 1 := fun k hk => by
      simp only [χ, MonoidHom.comp_apply, D.cartanOrdHom₀_eq_one_of_mem hk, map_one]
    let ĝ : D.T₀ ⧸ U → ℂ := fun q => C q * (ψ (L q) : ℂ)
    have hĝ (x : D.T₀) : ĝ (x : D.T₀ ⧸ U) = c x * (χ x : ℂ) := rfl
    have hrhs : D.satakeTransform₀ f χ = ∑' p, ĝ p :=
      integral_eq_tsum_of_quotient _ D.isOpen_comap_K₀ D.pi_torusHaar_comap_K₀ hĝ
    have hts : ∑' p, ĝ p = ∑ q ∈ s, ĝ q := tsum_eq_sum fun q hq => by
      change C q * _ = 0
      rw [hzero q hq, zero_mul]
    change ∑ q ∈ s, ĝ q = 0
    rw [← hts, ← hrhs]
    exact h ⟨χ, hχ⟩
  let ev : Λ → ((Λ →* ℂˣ) →* ℂ) := fun l =>
    { toFun := fun ψ => (ψ l : ℂ)
      map_one' := by simp
      map_mul' := fun ψ ψ' => by simp }
  have hev : Function.Injective ev := by
    intro l l' hll
    by_contra hne
    have hne' : l * l'⁻¹ ∉ (⊥ : Subgroup Λ) := by
      rw [Subgroup.mem_bot, mul_inv_eq_one]
      exact hne
    obtain ⟨ψ, -, hψ⟩ := exists_character_ne_one ⊥ hne'
    apply hψ
    have h1 : (ψ l : ℂ) = ψ l' := DFunLike.congr_fun hll ψ
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact Units.ext h1
  have hli := (linearIndependent_monoidHom (Λ →* ℂˣ) ℂ).comp (ev ∘ L) (hev.comp hL)
  have hcomb : ∑ q ∈ s, C q •
      ((fun e : (Λ →* ℂˣ) →* ℂ => (e : (Λ →* ℂˣ) → ℂ)) ∘ (ev ∘ L)) q = 0 := by
    funext ψ
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
      Pi.zero_apply, ev, MonoidHom.coe_mk, OneHom.coe_mk]
    exact hsum ψ
  by_contra ht
  have hts : (t : D.T₀ ⧸ U) ∈ s := (Set.Finite.mem_toFinset _).mpr ⟨t, rfl, ht⟩
  exact ht (linearIndependent_iff'.mp hli s C hcomb _ hts)

omit [Fintype I] [Nonempty I] in
/-- The radical points of the ordinary product level form the product of the radical
levels. -/
theorem comap_radical_K₀_eq_pi :
    ((D.K₀.comap D.radicalι₀ : Subgroup D.N₀) : Set D.N₀) =
      Set.univ.pi fun i =>
        ((D.relative i).base.radicalLevel.subgroup : Set (D.relative i).base.N) := by
  ext u
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Set.mem_pi, Set.mem_univ, true_implies]
  exact ⟨fun h i => h i (Set.mem_univ i), fun h i _ => h i⟩

omit [Nonempty I] in
/-- If a bi-`K₀`-invariant function takes on the translated radical `y N₀` only the values
`0` and `f y ≠ 0`, its integral over the radical is a positive multiple of `f y`. -/
theorem integral_radical_ne_zero {f : SchwartzBruhat D.P₀}
    (hf : f ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀) (y : D.P₀) (hy : f y ≠ 0)
    (h : ∀ u : D.N₀, f (y * D.radicalι₀ u) ≠ 0 → f (y * D.radicalι₀ u) = f y) :
    ∫ u : D.N₀, f (y * D.radicalι₀ u) ∂Measure.pi (fun i => (D.relative i).base.radicalHaar) ≠
      0 := by
  classical
  let V : Subgroup D.N₀ := D.K₀.comap D.radicalι₀
  let g : D.N₀ → ℂ := fun u => f (y * D.radicalι₀ u)
  have hg (a v : D.N₀) (hv : v ∈ V) : g (a * v) = g a := by
    simp only [g, map_mul, ← mul_assoc]
    exact hf.2 ⟨D.radicalι₀ v, hv⟩ (y * D.radicalι₀ a)
  let ĝ : D.N₀ ⧸ V → ℂ := Quotient.lift g fun a b hab => by
    have hab' : a⁻¹ * b ∈ V := QuotientGroup.leftRel_apply.mp hab
    rw [← hg a (a⁻¹ * b) hab', mul_inv_cancel_left]
  have hĝ (x : D.N₀) : ĝ (x : D.N₀ ⧸ V) = g x := rfl
  have hsc (i : I) : SecondCountableTopology (D.relative i).base.N := by
    let := (D.relative i).base.secondCountableTopology_G
    exact IsEmbedding.subtypeVal.secondCountableTopology
  have hB : BorelSpace D.N₀ := inferInstance
  have hσ := fun i => (D.relative i).base.sigmaFinite_radicalHaar
  have : ∀ i, MeasurableMul (D.relative i).base.N := fun i => inferInstance
  have : ∀ i, (D.relative i).base.radicalHaar.IsMulLeftInvariant := fun i => by
    unfold SimilitudeModel.radicalHaar; infer_instance
  have := Measure.pi.isMulLeftInvariant (μ := fun i => (D.relative i).base.radicalHaar)
  have hVo : IsOpen (V : Set D.N₀) := by
    rw [D.comap_radical_K₀_eq_pi]
    exact isOpen_set_pi Set.finite_univ fun i _ =>
      (D.relative i).base.radicalLevel.openSubgroup.isOpen
  have hVμ : Measure.pi (fun i => (D.relative i).base.radicalHaar) (V : Set D.N₀) = 1 := by
    rw [D.comap_radical_K₀_eq_pi, Measure.pi_pi]
    exact Finset.prod_eq_one fun i _ => SimilitudeModel.radicalHaar_level _
  have hcount : Countable (D.N₀ ⧸ V) := countable_quotient_of_isOpen hVo
  have hfin := finite_classes_ne_zero D.isOpen_K₀ f.hasCompactSupport D.radicalι₀ y
  have hzero : ∀ q ∉ hfin.toFinset, ĝ q = 0 := by
    intro q hq
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    by_contra h0
    exact hq ((Set.Finite.mem_toFinset _).mpr ⟨u, rfl, h0⟩)
  have hval : ∀ q ∈ hfin.toFinset, ĝ q = f y := by
    intro q hq
    obtain ⟨u', hu', hne⟩ := (Set.Finite.mem_toFinset _).mp hq
    rw [← hu']
    exact h u' hne
  have hone : ((1 : D.N₀) : D.N₀ ⧸ V) ∈ hfin.toFinset :=
    (Set.Finite.mem_toFinset _).mpr ⟨1, rfl, by rwa [map_one, mul_one]⟩
  rw [integral_eq_tsum_of_quotient _ hVo hVμ hĝ, tsum_eq_sum hzero, Finset.sum_congr rfl hval,
    Finset.sum_const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr ⟨_, hone⟩)) hy

omit [Nonempty I] in
theorem prod_sqrt_borelModulus_ne_zero (t : D.T₀) :
    (∏ i, (Real.sqrt ((D.relative i).base.borelModulus (t i)) : ℂ)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  have hpos : 0 < (D.relative i).base.borelModulus (t i) := by
    let := (D.relative i).base.locallyCompactSpace_N
    change 0 < mulEquivHaarChar ((D.relative i).base.torusConj (t i))
    exact mulEquivHaarChar_pos _
  exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (NNReal.coe_pos.mpr hpos))

omit [Nonempty I] in
/-- **Nonvanishing of a Satake coefficient.** A nonzero bi-`K₀`-invariant test function has a
nonzero Satake coefficient. Among the sorted torus points where the function does not vanish,
take one whose vectors of suffix sums of diagonal orders are minimal. By the triangularity of
the sorted Cartan decomposition, on the translated radical the function then takes only the
values `0` and its value at that point, and its radical integral is a positive multiple of that
value. -/
theorem exists_satakeCoefficient₀_ne_zero {f : SchwartzBruhat D.P₀}
    (hf : f ∈ Hecke.TestFunction.biInvariant D.K₀ D.K₀) (hne : f ≠ 0) :
    ∃ t : D.T₀, D.satakeCoefficient₀ f t ≠ 0 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h0
    exact hne (Subtype.ext (funext h0))
  choose k₁ hk₁ t k₂ hk₂ hxe hs using fun i => (D.relative i).base.sorted_cartan (x i)
  have hK₁ : (k₁ : D.P₀) ∈ D.K₀ := fun i _ => hk₁ i
  have hK₂ : (k₂ : D.P₀) ∈ D.K₀ := fun i _ => hk₂ i
  have hxt : x = k₁ * D.torusι₀ t * k₂ := funext fun i => hxe i
  have hft : f (D.torusι₀ t) ≠ 0 := by
    rwa [hxt, D.apply_mul_mul_of_mem hf hK₁ hK₂] at hx
  let U : Subgroup D.T₀ := D.K₀.comap D.torusι₀
  let X : Set D.T₀ :=
    {s | (∀ i w, Antitone ((D.relative i).base.diagonalOrd (s i) w)) ∧ f (D.torusι₀ s) ≠ 0}
  let sfx : D.T₀ → ∀ i, (D.relative i).base.unitary.W → Fin (n + 1) → ℤ :=
    fun s i w j => SatakeAlgebra.suffixSum (D.cartanOrd₀ s i w) (j : ℕ)
  have hsfx (a b : D.T₀) (hab : (a : D.T₀ ⧸ U) = b) : sfx a = sfx b := by
    have hm : a⁻¹ * b ∈ U := QuotientGroup.eq.mp hab
    have he := D.cartanOrd₀_eq_of_mem hm
    simp only [sfx, he]
  have hQ := finite_classes_ne_zero D.isOpen_K₀ f.hasCompactSupport D.torusι₀ 1
  have hfinite : (sfx '' X).Finite := by
    refine (hQ.image fun q => sfx q.out).subset ?_
    rintro _ ⟨s, ⟨-, hs'⟩, rfl⟩
    refine ⟨(s : D.T₀ ⧸ U), ⟨s, rfl, by rwa [one_mul]⟩, ?_⟩
    exact hsfx _ _ (QuotientGroup.out_eq' _)
  obtain ⟨t₀, ⟨-, hf₀⟩, hmin⟩ :=
    Set.Finite.exists_minimalFor' sfx X hfinite ⟨t, fun i w => hs i w, hft⟩
  have hkey (u : D.N₀) (hu : f (D.torusι₀ t₀ * D.radicalι₀ u) ≠ 0) :
      f (D.torusι₀ t₀ * D.radicalι₀ u) = f (D.torusι₀ t₀) := by
    choose l₁ hl₁ t₁ l₂ hl₂ hue hs₁ using
      fun i => (D.relative i).base.sorted_cartan ((t₀ i).val * (u i).val)
    have hL₁ : (l₁ : D.P₀) ∈ D.K₀ := fun i _ => hl₁ i
    have hL₂ : (l₂ : D.P₀) ∈ D.K₀ := fun i _ => hl₂ i
    have hprod : D.torusι₀ t₀ * D.radicalι₀ u = l₁ * D.torusι₀ t₁ * l₂ :=
      funext fun i => hue i
    have hft₁ : f (D.torusι₀ t₁) = f (D.torusι₀ t₀ * D.radicalι₀ u) := by
      rw [hprod, D.apply_mul_mul_of_mem hf hL₁ hL₂]
    have hX₁ : t₁ ∈ X := ⟨fun i w => hs₁ i w, hft₁ ▸ hu⟩
    have hle : sfx t₁ ≤ sfx t₀ := fun i w j =>
      (D.relative i).base.suffixSum_le_of_mul_eq (u i).property (hl₁ i) (hl₂ i) (hue i) w
        (hs₁ i w) (Nat.lt_succ_iff.mp j.isLt)
    have hge := hmin hX₁ hle
    have heq : D.cartanOrd₀ t₁ = D.cartanOrd₀ t₀ := by
      funext i w
      exact eq_of_forall_suffixSum_eq fun j hj =>
        le_antisymm (hle i w ⟨j, by omega⟩) (hge i w ⟨j, by omega⟩)
    have hk := D.torusι₀_inv_mul_mem_K₀ heq
    have ht₀ : D.torusι₀ t₀ = D.torusι₀ t₁ * D.torusι₀ (t₁⁻¹ * t₀) := by
      rw [← map_mul, mul_inv_cancel_left]
    rw [← hft₁, ht₀]
    exact (hf.2 ⟨_, hk⟩ _).symm
  exact ⟨t₀, mul_ne_zero (D.integral_radical_ne_zero hf _ hf₀ hkey)
    (D.prod_sqrt_borelModulus_ne_zero t₀)⟩

/-- **Injectivity of the product Satake transform** (Cartier, Theorem 4.1): a
bi-`K₀`-invariant test function on the product of the base relative similitude groups whose
Satake transform vanishes at every unramified character of the product torus is zero. -/
theorem productSatakeInjectivity : ProductSatakeInjectivity D := by
  intro f hf h
  by_contra hne
  obtain ⟨t, ht⟩ := D.exists_satakeCoefficient₀_ne_zero hf hne
  exact ht (D.satakeCoefficient₀_eq_zero_of_satakeTransform₀ hf h t)

end SimilitudeChartDatum

end Chart

end Langlands.BaseChange.Unitary
