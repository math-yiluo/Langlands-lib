import Langlands.Endoscopy.Weighted.PolynomialMass
import Langlands.Endoscopy.Weighted.PolynomialMomentsProof
import Langlands.Endoscopy.Weighted.ExtremalCoordinatesProof
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Controlling corrected vector norms by positive Haar measure -/

noncomputable section
open Filter Topology MeasureTheory
open scoped ENNReal
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified
open TorusCancellation

universe t m e

/-- Choose a sublevel threshold for a normalized polynomial. Keeping the mass
in the extended reals also covers the case of an infinite lower bound. -/
private theorem exists_threshold {s : ℝ} (hs : 0 < s) {C δ : ℝ≥0∞} (hC : C < ∞) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ C < ENNReal.ofReal (ε ^ (-s)) * δ := by
  have ht : Tendsto (fun x : ℝ => ENNReal.ofReal (x ^ (-s)) * δ) (𝓝[>] 0) (𝓝 (∞ * δ)) :=
    ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_ofReal_atTop.comp (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hs)))
      (Or.inl ENNReal.top_ne_zero)
  rw [ENNReal.top_mul hδ.ne'] at ht
  exact (eventually_mem_nhdsWithin.and (ht.eventually (lt_mem_nhds hC))).exists

/-- A negative moment estimate for `p / p(y)` forces a uniform upper bound
at `y`, which can be outside the compact set. -/
theorem polynomialValueBound : PolynomialValueBoundStatement.{t} := by
  intro F _ _ _ _ _ ι _ μ _ K hK D δ hδ M hM y
  obtain ⟨s, hs, hmom⟩ := uniformPolynomialMoment F D
  obtain ⟨C, hC, hbound⟩ := hmom ι μ (insert y K) (hK.insert y) 1 zero_lt_one
  obtain ⟨ε, hε, hlarge⟩ := exists_threshold hs hC hδ
  refine ⟨M / ε, div_pos hM hε, fun p hp hmass => ?_⟩
  by_contra! hbig
  let a := MvPolynomial.eval y p
  have ha : 0 < ‖a‖ := (div_pos hM hε).trans hbig
  let q := a⁻¹ • p
  have hq : q.totalDegree ≤ D := (MvPolynomial.totalDegree_smul_le _ _).trans hp
  have hqy : MvPolynomial.eval y q = 1 := by
    rw [show q = a⁻¹ • p from rfl, MvPolynomial.smul_eval]
    exact inv_mul_cancel₀ (norm_pos_iff.mp ha)
  obtain ⟨hne, hint⟩ := hbound q hq ⟨y, Set.mem_insert _ _, by rw [hqy, norm_one]⟩
  let S := {z | z ∈ K ∧ ‖MvPolynomial.eval z p‖ ≤ M}
  have hS : MeasurableSet S := hK.isClosed.measurableSet.inter
    (isClosed_le (MvPolynomial.continuous_eval p).norm continuous_const).measurableSet
  apply hlarge.not_ge
  calc
    _ ≤ ENNReal.ofReal (ε ^ (-s)) * μ S := mul_le_mul' le_rfl hmass
    _ = ∫⁻ _ in S, ENNReal.ofReal (ε ^ (-s)) ∂μ := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ z in S, ENNReal.ofReal (‖MvPolynomial.eval z q‖ ^ (-s)) ∂μ := by
      apply setLIntegral_mono_ae' hS
      filter_upwards [hne] with z hz hzS
      have hsmall : ‖MvPolynomial.eval z q‖ ≤ ε := by
        rw [show q = a⁻¹ • p from rfl, MvPolynomial.smul_eval, norm_mul, norm_inv,
          inv_mul_le_iff₀ ha]
        exact hzS.2.trans ((div_lt_iff₀ hε).mp hbig).le
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos
        (norm_pos_iff.mpr hz) hsmall (neg_nonpos.mpr hs.le))
    _ ≤ ∫⁻ z in insert y K, ENNReal.ofReal (‖MvPolynomial.eval z q‖ ^ (-s)) ∂μ :=
      lintegral_mono_set fun z hz => Set.mem_insert_of_mem _ hz.1
    _ ≤ C := hint

namespace TorusCancellation

variable {I ι : Type} [Fintype I] {D : ℕ}

/-- Specializing the torus parameter preserves the bound on total degree. -/
theorem space_specialize {F : Type t} [Field F] {f : Torus F I → (ι → F) → F}
    (hf : f ∈ space F I ι D) (b : Torus F I) :
    ∃ p : MvPolynomial ι F, p.totalDegree ≤ D ∧ ∀ z, MvPolynomial.eval z p = f b z := by
  refine space_induction (fun f => ∃ p : MvPolynomial ι F, p.totalDegree ≤ D ∧
    ∀ z, MvPolynomial.eval z p = f b z) (fun β p hp => ?_) ?_ (fun f g hf hg => ?_)
    (fun c f hf => ?_) hf
  · exact ⟨(eval β b : F) • p, (MvPolynomial.totalDegree_smul_le _ _).trans hp,
      fun z => MvPolynomial.smul_eval _ _ _⟩
  · exact ⟨0, by simp, fun z => by simp⟩
  · obtain ⟨p, hp, hep⟩ := hf
    obtain ⟨q, hq, heq⟩ := hg
    exact ⟨p + q, (MvPolynomial.totalDegree_add _ _).trans (max_le hp hq),
      fun z => by rw [map_add, hep, heq]; rfl⟩
  · obtain ⟨p, hp, hep⟩ := hf
    exact ⟨c • p, (MvPolynomial.totalDegree_smul_le _ _).trans hp,
      fun z => by rw [MvPolynomial.smul_eval, hep]; rfl⟩

/-- Joint continuity in the torus and integration variables. -/
theorem space_continuous_uncurry {F : Type t} [NontriviallyNormedField F]
    {f : Torus F I → (ι → F) → F} (hf : f ∈ space F I ι D) :
    Continuous (fun z : Torus F I × (ι → F) => f z.1 z.2) := by
  refine space_induction (fun f => Continuous (fun z : Torus F I × (ι → F) => f z.1 z.2))
    (fun β p _ => ?_) continuous_const (fun f g hf hg => hf.add hg)
    (fun c f hf => continuous_const.mul hf) hf
  exact ((Units.continuous_val.comp (continuous_torusEval β)).comp continuous_fst).mul
    ((MvPolynomial.continuous_eval p).comp continuous_snd)

end TorusCancellation

/-- If the values near the limit agree with a jointly continuous function,
compactness turns the varying sets into a single point with a positive lower bound. -/
theorem PositiveMass.exists_lower_of_continuous {B X : Type*} [TopologicalSpace B]
    [TopologicalSpace X] [MeasurableSpace X] {l : Filter B} [l.NeBot] {b₀ : B}
    {μ : Measure X} {K : Set X} {W : B → X → ℝ} (hm : PositiveMass l μ K W)
    (hl : l ≤ 𝓝 b₀) (hK : IsCompact K) {g : B × X → ℝ} (hg : Continuous g)
    (he : ∀ᶠ b in l, ∀ z, W b z = g (b, z)) :
    ∃ y ∈ K, ∃ d : ℝ, 0 < d ∧ ∀ᶠ b in l, d ≤ W b y := by
  obtain ⟨δ, c, M, hδ, hc, _, hmass⟩ := hm
  have hlim : ∃ y ∈ K, c ≤ g (b₀, y) := by
    by_contra! hlt
    have hsmall : ∀ᶠ b in 𝓝 b₀, ∀ z ∈ K, g (b, z) < c :=
      hK.eventually_forall_of_forall_eventually (P := fun b z => g (b, z) < c)
        fun z hz => (hg.tendsto (b₀, z)).eventually (gt_mem_nhds (hlt z hz))
    obtain ⟨b, hb, hgb, hsb⟩ := (hmass.and (he.and (hsmall.filter_mono hl))).exists
    obtain ⟨z, hz, hcz, _⟩ := nonempty_of_measure_ne_zero (hδ.trans_le hb).ne'
    rw [hgb z] at hcz
    exact (hsb z hz).not_ge hcz
  obtain ⟨y, hy, hcy⟩ := hlim
  obtain ⟨d, hd, hdc⟩ := exists_between hc
  refine ⟨y, hy, d, hd, ?_⟩
  have ht : Tendsto (fun b => g (b, y)) l (𝓝 (g (b₀, y))) :=
    ((hg.comp (continuous_id.prodMk continuous_const)).tendsto b₀).mono_left hl
  filter_upwards [he, ht.eventually (lt_mem_nhds (hdc.trans_le hcy))] with b hb hdb
  rw [hb y]
  exact hdb.le

/-- Normalize each coordinate at a generic torus point, then cancel the
walls using the resulting pointwise upper bounds on the entire coordinate space. -/
theorem rationalMass : RationalMassStatement.{t} := by
  intro F _ _ _ _ _ I ι κ J _ _ _ _ μ _ K hK D α hα T hT hw u hu hu1 f hf W he hm
  have hup : ∀ y, ∃ B : ℝ, ∀ᶠ b in 𝓝[T] 1, W b y ≤ B := by
    intro y
    obtain ⟨δ, c, M, hδ, hc, hcM, hmass⟩ := hm
    obtain ⟨B, hB, hbound⟩ := polynomialValueBound F ι μ K hK D δ hδ M (hc.trans_le hcM) y
    refine ⟨B, ?_⟩
    filter_upwards [hmass, he, eventually_mem_nhdsWithin,
      (hu.eventually_ne hu1).filter_mono nhdsWithin_le_nhds] with b hb heb hbT hub
    let d := u b * walls α b
    have hd : d ≠ 0 := mul_ne_zero hub (hw b hbT)
    let v := fun z => d⁻¹ • fun k => f k b z
    have hv (z) : ‖v z‖ = W b z := by
      rw [show v z = d⁻¹ • fun k => f k b z from rfl, norm_smul, heb, norm_inv,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hd), one_mul]
    rw [← hv]
    refine (pi_norm_le_iff_of_nonneg hB.le).mpr fun k => ?_
    obtain ⟨p, hp, hpz⟩ := space_specialize ((space F I ι D).smul_mem d⁻¹ (hf k)) b
    have hpv (z) : MvPolynomial.eval z p = v z k := hpz z
    rw [← hpv]
    apply hbound p hp
    refine hb.trans (measure_mono fun z hz => ⟨hz.1, ?_⟩)
    rw [hpv]
    exact (norm_le_pi_norm (v z) k).trans ((hv z).le.trans hz.2.2)
  refine ⟨hup, ?_⟩
  have hw' : ∀ b ∈ T, ∀ j ∈ (Finset.univ : Finset J), wall (α j) b ≠ 0 :=
    fun b hb => Finset.prod_ne_zero_iff.mp (hw b hb)
  obtain ⟨g, hg, hge⟩ := polynomialNorm_of_walls hα hT hu hu1 isOpen_univ Set.univ_nonempty
    (fun y _ => hup y) Finset.univ hw' f hf he
  have : NeBot (𝓝[T] (1 : Torus F I)) := mem_closure_iff_nhdsWithin_neBot.mp (hT 1)
  have hcont : Continuous fun z : Torus F I × (ι → F) => ‖fun k => g k z.1 z.2‖ :=
    (continuous_pi fun k => space_continuous_uncurry (hg k)).norm
  exact hm.exists_lower_of_continuous nhdsWithin_le_nhds hK hcont hge

/-- The correction factors multiply the Laurent numerators without changing
the degree bound in the integration variables. -/
theorem orbitMass : OrbitMassStatement.{t,m,e} := by
  intro F _ _ _ _ I _ S hT R D C E _ _ _ Φ a A V w hden hm ω
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  have := LocalGalois.localNormedField_ultrametric F
  have : ProperSpace F := .of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨N, α, u, hα, hw, hu, hu1, f, hf, he⟩ := hden ω
  let g := fun k b z => V.factor ω b * f k b z
  have hg : ∀ k, g k ∈ space F I C.L.ι D :=
    fun k => multiplies_factor V.ψ (V.order ω) (f k) (hf k)
  have hnorm : ∀ᶠ b in 𝓝[positions F S] 1, ∀ z,
      ‖fun k => g k b z‖ = ‖u b * walls α b‖ * ‖V.factor ω b • w ω b z‖ := by
    filter_upwards [he] with b hb z
    rw [← norm_smul]
    congr 1
    funext k
    exact (congrArg (V.factor ω b * ·) (hb z k)).trans (mul_left_comm _ _ _)
  obtain ⟨hup, y, hy, hlower⟩ := rationalMass F I C.L.ι V.κ (Fin N) C.L.μ C.L.K C.L.compact
    D α hα (positions F S) hT hw u hu hu1 g hg (fun b z => ‖V.factor ω b • w ω b z‖)
    hnorm (hm ω)
  exact ⟨Set.univ, isOpen_univ, fun z _ => hup z, y, ⟨Set.mem_univ _, hy⟩, hlower⟩

/-- Positive Haar mass controls evaluation, rational norms and corrected extremal vectors. -/
theorem polynomialMass : PolynomialMassStatement.{t,m,e} :=
  ⟨polynomialValueBound, rationalMass, orbitMass⟩

end Langlands.Endoscopy.Weighted.Unramified
