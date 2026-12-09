import Langlands.Covering.KazhdanPatterson.KPLocalSphericalJacquetIntegral
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelesLocallyCompactProof
import Langlands.Global.PrincipalAdelesDiscreteProof

/-!
# Splitting a Haar measure on the adeles at one finite place

For a finite place `v` of a number field `K`, every adele `x` is the sum of the adele
`x - x_v`, whose component at `v` is `0`, and of the adele `x_v` supported at `v`
(`kpAdeleSingle v (kpAdeleEval v x)`). This module proves that this decomposition splits a Haar
measure `μ` on `𝔸_K`: for a function `G` of the coordinates `Y : I → 𝔸_K` that does not change
when an adele supported at `v` is added to a coordinate, and any function `h` of the components
`Y_v`, the integral of `G(Y) h(Y_v)` for the product measure `μ^I` is the integral of
`G(Y) 1_{𝒪_v^I}(Y_v)` times the integral of `h` for `μ_v^I`, when `μ_v(𝒪_v) = 1`. The identity
holds for Bochner's integral without integrability assumptions.

It also proves that a continuous additive character of `𝔸_K` is trivial on `𝒪_v` (embedded at
`v`) for all but finitely many places `v`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Filter Langlands.Global KTheory NumberField IsDedekindDomain
open _root_.Topology
open scoped _root_.Topology
open scoped RestrictedProduct

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "V" => KTheory.NumberFieldPlace K
local notation "F" => KTheory.placeCompletion K
local notation "O" => kpNumberFieldIntegralRings (K := K)

local instance : T2Space (Adeles K) := adeles_t2Space K

section Continuity

/-- The component at a place is continuous on the adeles. -/
theorem continuous_kpAdeleEval (v : V) : Continuous (kpAdeleEval (K := K) v) := by
  change Continuous ((fun x : KPNumberFieldRestrictedAdeles (K := K) => x v) ∘
    (kpNumberFieldAdeleHomeomorph (K := K)).symm)
  exact (RestrictedProduct.continuous_eval v).comp (kpNumberFieldAdeleHomeomorph (K := K)).symm.continuous

/-- The adele supported at one place is continuous in its component. -/
theorem continuous_kpAdeleSingle (v : V) : Continuous (kpAdeleSingle (K := K) v) := by
  classical
  have hS : (cofinite : Filter V) ≤ 𝓟 ({v}ᶜ : Set V) := by
    rw [le_principal_iff]
    exact (Set.finite_singleton v).compl_mem_cofinite
  let g : F v → Πʳ w : V, [F w, (O w : Set (F w))]_[𝓟 ({v}ᶜ : Set V)] := fun c =>
    ⟨Pi.single v c, eventually_principal.mpr fun w hw => by
      rw [Pi.single_eq_of_ne hw]
      exact (O w).zero_mem⟩
  have hg : Continuous g :=
    RestrictedProduct.continuous_rng_of_principal.mpr (continuous_single v)
  have he : (kpAdeleSingle (K := K) v : F v → Adeles K) =
      kpNumberFieldAdeleHomeomorph ∘ RestrictedProduct.inclusion _ _ hS ∘ g := by
    funext c
    rfl
  rw [he]
  exact kpNumberFieldAdeleHomeomorph.continuous.comp
    ((RestrictedProduct.continuous_inclusion hS).comp hg)

/-- The adele supported at one place is a topological embedding of the completion. -/
theorem isEmbedding_kpAdeleSingle (v : V) : IsEmbedding (kpAdeleSingle (K := K) v) :=
  Function.LeftInverse.isEmbedding (f := kpAdeleEval v) (fun c => kpAdeleEval_kpAdeleSingle_self v c)
    (continuous_kpAdeleEval v) (continuous_kpAdeleSingle v)

end Continuity

section Away

/-- The adeles whose component at `v` is `0`. -/
def kpAdeleAway (v : V) : AddSubgroup (Adeles K) :=
  (kpAdeleEval v).toAddMonoidHom.ker

theorem mem_kpAdeleAway_iff (v : V) (x : Adeles K) :
    x ∈ kpAdeleAway v ↔ kpAdeleEval v x = 0 :=
  AddMonoidHom.mem_ker

theorem isClosed_kpAdeleAway (v : V) : IsClosed (kpAdeleAway (K := K) v : Set (Adeles K)) := by
  have h : (kpAdeleAway (K := K) v : Set (Adeles K)) = kpAdeleEval v ⁻¹' {0} := by
    ext x
    exact mem_kpAdeleAway_iff v x
  rw [h]
  have : T2Space (F v) := (isEmbedding_kpAdeleSingle v).t2Space
  exact isClosed_singleton.preimage (continuous_kpAdeleEval v)

theorem sub_kpAdeleSingle_mem_kpAdeleAway (v : V) (x : Adeles K) :
    x - kpAdeleSingle v (kpAdeleEval v x) ∈ kpAdeleAway v := by
  rw [mem_kpAdeleAway_iff, map_sub, kpAdeleEval_kpAdeleSingle_self, sub_self]

/-- The decomposition `Y ↦ (Y - Y_v, Y_v)` of families of adeles, as an isomorphism of topological
groups onto the families of adeles with component `0` at `v` times the families of elements of
the completion at `v`. -/
def kpAdelePlaceSplit (I : Type*) (v : V) :
    (I → Adeles K) ≃ₜ+ (I → kpAdeleAway (K := K) v) × (I → F v) where
  toFun Y := (fun i => ⟨Y i - kpAdeleSingle v (kpAdeleEval v (Y i)),
    sub_kpAdeleSingle_mem_kpAdeleAway v (Y i)⟩, fun i => kpAdeleEval v (Y i))
  invFun z := fun i => (z.1 i : Adeles K) + kpAdeleSingle v (z.2 i)
  left_inv Y := by
    funext i
    simp
  right_inv z := by
    have h (i : I) : kpAdeleEval v ((z.1 i : Adeles K) + kpAdeleSingle v (z.2 i)) = z.2 i := by
      rw [map_add, (mem_kpAdeleAway_iff v _).mp (z.1 i).2, kpAdeleEval_kpAdeleSingle_self,
        zero_add]
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => h i)
    change (z.1 i : Adeles K) + kpAdeleSingle v (z.2 i) -
      kpAdeleSingle v (kpAdeleEval v ((z.1 i : Adeles K) + kpAdeleSingle v (z.2 i))) = z.1 i
    rw [h, add_sub_cancel_right]
  map_add' Y Y' := by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => ?_)
    · change Y i + Y' i - kpAdeleSingle v (kpAdeleEval v (Y i + Y' i)) =
        (Y i - kpAdeleSingle v (kpAdeleEval v (Y i))) +
          (Y' i - kpAdeleSingle v (kpAdeleEval v (Y' i)))
      rw [map_add, map_add]
      abel
    · exact map_add (kpAdeleEval v) (Y i) (Y' i)
  continuous_toFun := by
    refine Continuous.prodMk (continuous_pi fun i => Continuous.subtype_mk ?_ _)
      (continuous_pi fun i => (continuous_kpAdeleEval v).comp (continuous_apply i))
    exact (continuous_apply i).sub
      ((continuous_kpAdeleSingle v).comp ((continuous_kpAdeleEval v).comp (continuous_apply i)))
  continuous_invFun := by
    refine continuous_pi fun i => Continuous.add ?_ ?_
    · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    · exact (continuous_kpAdeleSingle v).comp ((continuous_apply i).comp continuous_snd)

theorem kpAdelePlaceSplit_symm_apply (I : Type*) (v : V)
    (z : (I → kpAdeleAway (K := K) v) × (I → F v)) (i : I) :
    (kpAdelePlaceSplit I v).symm z i = (z.1 i : Adeles K) + kpAdeleSingle v (z.2 i) :=
  rfl

theorem kpAdelePlaceSplit_apply_snd (I : Type*) (v : V) (Y : I → Adeles K) (i : I) :
    (kpAdelePlaceSplit I v Y).2 i = kpAdeleEval v (Y i) :=
  rfl

end Away

section Measure

/-- **Splitting of a Haar measure on the adeles at a finite place.** Let `μ` be an additive Haar
measure on `𝔸_K`, `v` a finite place and `μ_v` a Haar measure on `K_v` with `μ_v(𝒪_v) = 1`. For a
function `G` of `Y : I → 𝔸_K` that is unchanged when an adele supported at `v` is added to each
coordinate, and a function `h` of the components at `v`,
`∫ G(Y) h(Y_v) dμ^I = (∫ G(Y) 1_{𝒪_v^I}(Y_v) dμ^I) · ∫ h dμ_v^I`. No integrability is assumed: the
integrals are Bochner integrals. -/
theorem integral_mul_kpAdeleEval_eq {I : Type*} [Fintype I] (v : HeightOneSpectrum (𝓞 K))
    (μ : @Measure (Adeles K) (borel (Adeles K)))
    (hμ : @Measure.IsAddHaarMeasure (Adeles K) _ _ (borel (Adeles K)) μ)
    (μv : @Measure (F (.inl v)) (borel (F (.inl v)))) (hμv : IsKPPlaceHaar (.inl v) μv)
    (G : (I → Adeles K) → ℂ)
    (hG : ∀ (Y : I → Adeles K) (b : I → F (.inl v)),
      G (Y + fun i => kpAdeleSingle (.inl v) (b i)) = G Y)
    (h : (I → F (.inl v)) → ℂ) :
    letI : MeasurableSpace (Adeles K) := borel _
    letI : MeasurableSpace (F (.inl v)) := borel _
    ∫ Y, G Y * h (fun i => kpAdeleEval (.inl v) (Y i)) ∂(Measure.pi fun _ => μ) =
      (∫ Y, G Y * (Set.univ.pi fun _ => (O (.inl v) : Set (F (.inl v)))).indicator 1
          (fun i => kpAdeleEval (.inl v) (Y i)) ∂(Measure.pi fun _ => μ)) *
        ∫ c, h c ∂(Measure.pi fun _ => μv) := by
  let : MeasurableSpace (Adeles K) := borel _
  have : BorelSpace (Adeles K) := ⟨rfl⟩
  let : MeasurableSpace (F (.inl v)) := borel _
  have : BorelSpace (F (.inl v)) := ⟨rfl⟩
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have := hμ
  have : μv.IsAddHaarMeasure := hμv.1
  have : SecondCountableTopology (F (.inl v)) :=
    (isEmbedding_kpAdeleSingle (.inl v)).secondCountableTopology
  have : T2Space (F (.inl v)) := (isEmbedding_kpAdeleSingle (.inl v)).t2Space
  have : LocallyCompactSpace (F (.inl v)) :=
    (isCompact_kpNumberFieldIntegralRings_inl v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((isOpen_kpNumberFieldIntegralRings (.inl v)).mem_nhds (O (.inl v)).zero_mem)
  let A₀ := kpAdeleAway (K := K) (.inl v)
  have : LocallyCompactSpace A₀ := (isClosed_kpAdeleAway (.inl v)).locallyCompactSpace
  have : SecondCountableTopology A₀ :=
    inferInstanceAs (SecondCountableTopology (A₀ : Set (Adeles K)))
  have : BorelSpace A₀ := Subtype.borelSpace _
  have : BorelSpace (I → A₀) := Pi.borelSpace
  have : BorelSpace (I → F (.inl v)) := Pi.borelSpace
  have : BorelSpace ((I → A₀) × (I → F (.inl v))) := Prod.borelSpace
  let ν₀ : Measure (I → A₀) := Measure.pi fun _ => Measure.addHaar
  let ν₁ : Measure (I → F (.inl v)) := Measure.pi fun _ => μv
  have : MeasurableAdd A₀ := ContinuousAdd.measurableAdd
  have : MeasurableAdd (F (.inl v)) := ContinuousAdd.measurableAdd
  have : ν₀.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : ν₁.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have : (ν₀.prod ν₁).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let Θ := kpAdelePlaceSplit (K := K) I (.inl v)
  let c := Measure.addHaarScalarFactor ((Measure.pi fun _ => μ).map Θ) (ν₀.prod ν₁)
  have hmap : (Measure.pi fun _ => μ).map Θ = c • ν₀.prod ν₁ :=
    Measure.isAddLeftInvariant_eq_smul _ _
  let e : (I → Adeles K) ≃ᵐ (I → A₀) × (I → F (.inl v)) :=
    Θ.toHomeomorph.toMeasurableEquiv
  let G' : (I → A₀) → ℂ := fun a => G (Θ.symm (a, 0))
  have hG' (Y : I → Adeles K) : G Y = G' (Θ Y).1 := by
    have hY : Y = Θ.symm ((Θ Y).1, 0) + fun i => kpAdeleSingle (.inl v) ((Θ Y).2 i) := by
      funext i
      change Y i = (Y i - kpAdeleSingle (.inl v) (kpAdeleEval (.inl v) (Y i)) +
        kpAdeleSingle (.inl v) 0) + kpAdeleSingle (.inl v) (kpAdeleEval (.inl v) (Y i))
      rw [map_zero, add_zero, sub_add_cancel]
    conv_lhs => rw [hY]
    exact hG _ _
  have hsplit (φ : (I → F (.inl v)) → ℂ) :
      ∫ Y, G Y * φ (fun i => kpAdeleEval (.inl v) (Y i)) ∂(Measure.pi fun _ => μ) =
        c.toReal • ((∫ a, G' a ∂ν₀) * ∫ b, φ b ∂ν₁) := by
    have h1 : ∫ Y, G Y * φ (fun i => kpAdeleEval (.inl v) (Y i)) ∂(Measure.pi fun _ => μ) =
        ∫ Y, (fun z : (I → A₀) × (I → F (.inl v)) => G' z.1 * φ z.2) (e Y)
          ∂(Measure.pi fun _ => μ) := by
      refine integral_congr_ae (Eventually.of_forall fun Y => ?_)
      change G Y * φ (fun i => kpAdeleEval (.inl v) (Y i)) = G' (Θ Y).1 * φ (Θ Y).2
      rw [hG' Y]
      rfl
    rw [h1, ← integral_map_equiv e (fun z : (I → A₀) × (I → F (.inl v)) => G' z.1 * φ z.2)]
    change ∫ z, G' z.1 * φ z.2 ∂((Measure.pi fun _ => μ).map Θ) = _
    rw [hmap, integral_smul_nnreal_measure, integral_prod_mul, NNReal.smul_def]
  have hO : MeasurableSet (Set.univ.pi fun _ : I => (O (.inl v) : Set (F (.inl v)))) :=
    MeasurableSet.univ_pi fun _ => (isOpen_kpNumberFieldIntegralRings (.inl v)).measurableSet
  have hind : ∫ b, (Set.univ.pi fun _ : I => (O (.inl v) : Set (F (.inl v)))).indicator
      (1 : (I → F (.inl v)) → ℂ) b ∂ν₁ = 1 := by
    rw [integral_indicator hO]
    simp only [Pi.one_apply]
    rw [setIntegral_const, measureReal_def]
    simp only [ν₁]
    rw [Measure.pi_pi, hμv.2, Finset.prod_const_one, ENNReal.toReal_one, one_smul]
  rw [hsplit h, hsplit, hind, mul_one, Complex.real_smul, Complex.real_smul]
  ring

end Measure

section Character

/-- **No small subgroups in the circle.** An element of the circle all of whose powers lie at
distance less than `1` from `1` is `1`: otherwise the geometric sums `∑_{m < N} z^m` would be
bounded while their real parts exceed `N / 2`. -/
theorem circle_eq_one_of_forall_norm_pow_sub_one_lt (z : Circle)
    (hz : ∀ m : ℕ, ‖((z : ℂ) ^ m) - 1‖ < 1) : z = 1 := by
  by_contra hne
  have hw : (z : ℂ) ≠ 1 := fun h => hne (Circle.coe_inj.mp (h.trans Circle.coe_one.symm))
  have hre (m : ℕ) : 1 / 2 < ((z : ℂ) ^ m).re := by
    have hn : ‖(z : ℂ) ^ m‖ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
    have h1 := hz m
    have hsq1 : ‖(z : ℂ) ^ m - 1‖ ^ 2 < 1 := by
      have := norm_nonneg ((z : ℂ) ^ m - 1)
      nlinarith
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq1
    have hsq2 : ‖(z : ℂ) ^ m‖ ^ 2 = 1 := by rw [hn, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq2
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hsq1
    nlinarith
  have hd : 0 < ‖(z : ℂ) - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  obtain ⟨N, hN⟩ := exists_nat_gt (4 / ‖(z : ℂ) - 1‖)
  have hsum : ∑ m ∈ Finset.range N, (z : ℂ) ^ m = ((z : ℂ) ^ N - 1) / ((z : ℂ) - 1) :=
    geom_sum_eq hw N
  have hle : ‖∑ m ∈ Finset.range N, (z : ℂ) ^ m‖ ≤ 2 / ‖(z : ℂ) - 1‖ := by
    rw [hsum, norm_div]
    refine div_le_div_of_nonneg_right ?_ hd.le
    calc ‖(z : ℂ) ^ N - 1‖ ≤ ‖(z : ℂ) ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, Circle.norm_coe, one_pow, norm_one]; norm_num
  have hNpos : 0 < N := by
    have : (0 : ℝ) < N := lt_trans (div_pos (by norm_num) hd) hN
    exact_mod_cast this
  have hge : (N : ℝ) / 2 < (∑ m ∈ Finset.range N, (z : ℂ) ^ m).re := by
    rw [Complex.re_sum]
    calc (N : ℝ) / 2 = ∑ m ∈ Finset.range N, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ < ∑ m ∈ Finset.range N, ((z : ℂ) ^ m).re :=
          Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hNpos.ne')
            fun m _ => hre m
  have hre_le := Complex.re_le_norm (∑ m ∈ Finset.range N, (z : ℂ) ^ m)
  have h4 : 4 / ‖(z : ℂ) - 1‖ = 2 * (2 / ‖(z : ℂ) - 1‖) := by ring
  linarith

/-- **A continuous character of the adeles is unramified at almost all places.** For a continuous
additive character `ψ` of `𝔸_K`, the set of places `v` such that `ψ` is nontrivial on the adeles
supported at `v` with component in `𝒪_v` is finite. -/
theorem finite_setOf_kpAdeleSingle_ne_one (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ) :
    {v : V | ∃ x ∈ O v, ψ (kpAdeleSingle v x) ≠ 1}.Finite := by
  classical
  let N : Set Circle := {z | ‖(z : ℂ) - 1‖ < 1}
  have hN : IsOpen N := isOpen_lt (continuous_norm.comp
    (continuous_subtype_val.sub continuous_const)) continuous_const
  let Φ : KPNumberFieldRestrictedAdeles (K := K) → Circle := ψ ∘ kpNumberFieldAdeleHomeomorph
  have hΦ : Continuous Φ := hψ.comp kpNumberFieldAdeleHomeomorph.continuous
  have hU : Φ ⁻¹' N ∈ 𝓝 (RestrictedProduct.structureMap F (fun w => (O w : Set (F w)))
      cofinite 0) := by
    refine (hN.preimage hΦ).mem_nhds ?_
    change ‖((ψ (kpNumberFieldAdeleHomeomorph _) : Circle) : ℂ) - 1‖ < 1
    have h0 : kpNumberFieldAdeleHomeomorph (K := K)
        (RestrictedProduct.structureMap F (fun w => (O w : Set (F w))) cofinite 0) = 0 :=
      map_zero (kpNumberFieldAdeleEquiv (K := K))
    rw [h0, AddChar.map_zero_eq_one, Circle.coe_one, sub_self, norm_zero]
    exact one_pos
  rw [RestrictedProduct.nhds_eq_map_structureMap isOpen_kpNumberFieldIntegralRings,
    Filter.mem_map, nhds_pi, Filter.mem_pi] at hU
  obtain ⟨T, hT, t, ht, hTt⟩ := hU
  refine hT.subset fun v hv => ?_
  by_contra hvT
  obtain ⟨x, hx, hψx⟩ := hv
  have hsmall (y : F v) (hy : y ∈ O v) : ‖((ψ (kpAdeleSingle v y) : Circle) : ℂ) - 1‖ < 1 := by
    let f : ∀ w : V, ((O w : Set (F w))) := fun w =>
      ⟨Pi.single v y w, by
        by_cases h : w = v
        · subst h
          rw [Pi.single_eq_same]
          exact hy
        · rw [Pi.single_eq_of_ne h]
          exact (O w).zero_mem⟩
    have hf : f ∈ T.pi t := by
      intro w hw
      have hwv : w ≠ v := fun h => hvT (h ▸ hw)
      have hfw : f w = (0 : ∀ w : V, ((O w : Set (F w)))) w :=
        Subtype.ext (by
          change Pi.single v y w = 0
          rw [Pi.single_eq_of_ne hwv])
      rw [hfw]
      exact mem_of_mem_nhds (ht w)
    have hmem := hTt hf
    change ‖((ψ (kpNumberFieldAdeleHomeomorph
      (RestrictedProduct.structureMap F (fun w => (O w : Set (F w))) cofinite f)) : Circle) : ℂ)
        - 1‖ < 1 at hmem
    have he : kpNumberFieldAdeleHomeomorph (K := K)
        (RestrictedProduct.structureMap F (fun w => (O w : Set (F w))) cofinite f) =
        kpAdeleSingle v y := by
      change kpNumberFieldAdeleEquiv _ = kpNumberFieldAdeleEquiv _
      congr 1
    rwa [he] at hmem
  apply hψx
  apply circle_eq_one_of_forall_norm_pow_sub_one_lt
  intro m
  have hpow : ((ψ (kpAdeleSingle v x) : Circle) : ℂ) ^ m =
      ((ψ (kpAdeleSingle v (m • x)) : Circle) : ℂ) := by
    rw [map_nsmul, AddChar.map_nsmul_eq_pow, Circle.coe_pow]
  rw [hpow]
  exact hsmall _ (nsmul_mem hx m)

end Character

end Langlands.KazhdanPatterson
