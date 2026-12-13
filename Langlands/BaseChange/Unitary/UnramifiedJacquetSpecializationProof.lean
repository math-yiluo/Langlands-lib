import Langlands.BaseChange.Unitary.UnramifiedJacquetSpecialization
import Langlands.Representation.Jacquet.PositiveOrbit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Specializing Jacquet relations by compact averaging and analytic continuation -/

noncomputable section

set_option maxHeartbeats 800000

open Topology Filter

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

namespace JacquetSpecialization

open Jacquet

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem translate_test (ρ : Representation ℂ G V) (hρ : IsSmooth ρ)
    (U : Subgroup G) (hU : Localization.IsLimitOfCompactSubgroups U)
    (d : ℕ → U) (hd : DenseRange d) (v : V) :
    v ∈ Localization.relations ρ U 1 ↔
    ∃ (n : ℕ) (s : Fin n → ℕ), n ≠ 0 ∧ ∑ i, ρ (d (s i)) v = 0 := by
  classical
  constructor
  · intro hrel
    obtain ⟨K, hK, hvK⟩ := (Localization.mem_relations_iff_compact U hU 1 ρ v).mp hrel
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let τ : Representation ℂ K V := (ρ.comp U.subtype).comp K.subtype
    have hτ : IsSmooth τ := isSmooth_comp K.subtype continuous_subtype_val
      (isSmooth_comp U.subtype continuous_subtype_val hρ)
    have hvτ : v ∈ Representation.Coinvariants.ker τ := by
      simpa only [MonoidHom.one_comp, Localization.relations_one] using hvK
    let L : OpenSubgroup K := ⊤
    have hL : IsCompact (L : Set K) := isCompact_univ
    have hzero : Compact.averageMap τ hτ L hL v = 0 := by
      apply (Compact.averageMap_eq_zero_iff τ hτ L hL v).mpr
      change v ∈ relations τ ⊤
      rw [relations_top_eq_ker]
      exact hvτ
    let π : Representation ℂ L V := τ.comp L.toSubgroup.subtype
    let Ω := Compact.orbit π v
    have : Finite Ω := Compact.finite_orbit_of_smooth τ hτ L hL v
    let _ : Fintype Ω := Fintype.ofFinite Ω
    let z : Ω := ⟨v, ⟨1, by simp⟩⟩
    have : Nonempty Ω := ⟨z⟩
    have hc : (Fintype.card Ω : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change Compact.orbitMean π v = 0 at hzero
    rw [Compact.orbitMean_eq_finiteMean, Compact.finiteMean] at hzero
    have hz := (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero hc)
    have hx (x : Ω) : ∃ j, ρ (d j) v = x.val := by
      obtain ⟨k, hk⟩ := x.property
      have hop : IsOpen {a : U | ρ a v = x.val} := by
        obtain ⟨J, hJ⟩ := hρ v
        rw [isOpen_iff_mem_nhds]
        intro a ha
        have hmem : ∀ᶠ b : U in 𝓝 a, (a : G)⁻¹ * b ∈ J :=
          ((continuous_const.mul (continuous_subtype_val (p := fun b : G => b ∈ U))).tendsto a)
            (J.isOpen.mem_nhds (by simp))
        filter_upwards [hmem] with b hb
        have he := hJ ⟨_, hb⟩
        change ρ ((a : G)⁻¹ * b) v = v at he
        change ρ b v = x.val
        calc
          _ = ρ a (ρ ((a : G)⁻¹ * b) v) := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
          _ = _ := by rw [he]; exact ha
      exact hd.exists_mem_open hop ⟨k.val.val, hk⟩
    choose s hs using hx
    let e := (Fintype.equivFin Ω).symm
    refine ⟨_, s ∘ e, Fintype.card_ne_zero, ?_⟩
    simpa only [Function.comp_apply, hs, Equiv.sum_comp e] using
      (show ∑ i, (e i).val = (0 : V) from (e.sum_comp fun x => x.val).trans hz)
  · rintro ⟨n, s, hn, hs⟩
    let q := Jacquet.Localization.mk ρ U 1
    have he (i : Fin n) : q (ρ (d (s i)) v) = q v := by
      unfold q
      rw [Localization.mk_apply_subgroup, MonoidHom.one_apply, Units.val_one, one_smul]
    have hz := congrArg q hs
    rw [map_sum, map_zero] at hz
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hz
    rw [← Nat.cast_smul_eq_nsmul ℂ] at hz
    exact (Localization.mk_eq_zero ρ U 1 v).mp ((smul_eq_zero.mp hz).resolve_left (by exact_mod_cast hn))

private theorem dense_nonzero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℂ} (ha : ∀ x, AnalyticAt ℝ f x) {y : E} (hy : f y ≠ 0) :
    Dense {x | f x ≠ 0} := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  by_contra hn
  have hz : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [hU.mem_nhds hx] with z hz
    exact not_ne_iff.mp fun h => hn ⟨z, hz, h⟩
  have hf : AnalyticOnNhd ℝ f Set.univ := fun z _ => ha z
  exact hy (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) hz (Set.mem_univ _))

omit [IsTopologicalGroup G]
section Parameters
variable {B : BorelData G} (T : TorusCoordinates B)

private def phase (x : Fin T.rank → ℝ) : T.Lattice →+ ℝ where
  toFun l := ∑ i, (l i : ℝ) * x i
  map_zero' := by simp
  map_add' := by simp [add_mul, Finset.sum_add_distrib]

private def vary (χ : B.UnitaryParameters) (x : Fin T.rank → ℝ) : B.UnitaryParameters :=
  let ν := phase T x
  let ψ : B.borel.M →* ℂˣ :=
    { toFun := fun t => Units.mk0 (Complex.exp ((ν (T.valuation t).toAdd : ℂ) * Complex.I))
        (Complex.exp_ne_zero _)
      map_one' := Units.ext (by simp)
      map_mul' := fun a b => Units.ext (by simp [add_mul, Complex.exp_add]) }
  ⟨⟨χ.val.toMonoidHom * ψ, by
      intro t ht
      have hv : T.valuation t = 1 := by rw [← T.ker_valuation] at ht; exact ht
      change χ.val.toMonoidHom t * ψ t = 1
      rw [show χ.val.toMonoidHom t = 1 from χ.val.trivial_on_level ht, one_mul]
      apply Units.ext
      simp [ψ, hv]⟩, by
    intro t
    change ‖((χ.val.toMonoidHom t * ψ t : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, χ.property, one_mul]
    exact Complex.norm_exp_ofReal_mul_I _⟩

private theorem vary_zero (χ : B.UnitaryParameters) : vary T χ 0 = χ := by
  apply Subtype.ext
  have he : (vary T χ 0).val.toMonoidHom = χ.val.toMonoidHom := by
    ext t
    simp [vary, phase]
  generalize (vary T χ 0).val = a at he ⊢
  generalize χ.val = b at he ⊢
  cases a; cases b; exact BorelData.UnramifiedCharacter.mk.injEq .. |>.mpr he

private theorem analytic_vary (χ : B.UnitaryParameters) (t : B.borel.M) (x : Fin T.rank → ℝ) :
    AnalyticAt ℝ (fun y => ((vary T χ y).val.toMonoidHom t : ℂ)) x := by
  change AnalyticAt ℝ (fun y => (χ.val.toMonoidHom t : ℂ) *
    Complex.exp (Complex.ofRealCLM (phase T y (T.valuation t).toAdd) * Complex.I)) x
  apply AnalyticAt.mul analyticAt_const
  apply (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
  apply AnalyticAt.mul _ analyticAt_const
  apply (Complex.ofRealCLM.analyticAt _).comp
  refine Finset.analyticAt_fun_sum (f := fun i (y : Fin T.rank → ℝ) => ((T.valuation t).toAdd i : ℝ) * y i) Finset.univ fun i _ => ?_
  exact analyticAt_const.mul
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin T.rank => ℝ) i).analyticAt x)

private theorem analytic_row (χ : B.UnitaryParameters) {f : B.UnitaryParameters → ℂ}
    (hf : f ∈ B.laurentRows) (x : Fin T.rank → ℝ) :
    AnalyticAt ℝ (fun y => f (vary T χ y)) x := by
  induction hf using Submodule.span_induction with
  | mem f h => obtain ⟨t, rfl⟩ := h; exact analytic_vary T χ t x
  | zero => exact analyticAt_const
  | add _ _ _ _ h h' => exact h.add h'
  | smul a _ _ h => exact analyticAt_const.mul h

private theorem separate (χ : B.UnitaryParameters) (a b : B.borel.M)
    (hab : T.valuation a ≠ T.valuation b) :
    ∃ x, ((vary T χ x).val.toMonoidHom a : ℂ) ≠ ((vary T χ x).val.toMonoidHom b : ℂ) := by
  by_contra! h
  have h0 := h 0
  rw [vary_zero] at h0
  let l := (T.valuation a).toAdd - (T.valuation b).toAdd
  obtain ⟨i, hi⟩ : ∃ i, l i ≠ 0 := by
    by_contra! hn
    exact hab (Multiplicative.toAdd.injective (sub_eq_zero.mp (funext hn)))
  let x : Fin T.rank → ℝ := Pi.single i (Real.pi / (l i : ℝ))
  have hx : phase T x l = Real.pi := by
    change ∑ j, (l j : ℝ) * x j = _
    rw [Finset.sum_eq_single i]
    · simp [x, mul_div_cancel₀ _ (show (l i : ℝ) ≠ 0 by exact_mod_cast hi)]
    · intro j _ hj
      simp [x, Pi.single_eq_of_ne hj]
    · simp
  have he := h x
  change (χ.val.toMonoidHom a : ℂ) * Complex.exp ((phase T x (T.valuation a).toAdd : ℂ) * Complex.I) =
    (χ.val.toMonoidHom b : ℂ) * Complex.exp ((phase T x (T.valuation b).toAdd : ℂ) * Complex.I) at he
  rw [h0] at he
  have hd := (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mpr (mul_left_cancel₀ (Units.ne_zero _) he)
  rw [← Complex.exp_sub, ← sub_mul, ← Complex.ofReal_sub, ← map_sub, hx, Complex.exp_pi_mul_I] at hd
  norm_num at hd

private theorem choose_parameter (χ : B.UnitaryParameters)
    {ι : Type*} [Countable ι] (F : ι → B.UnitaryParameters → ℂ)
    (hF : ∀ i, F i ∈ B.laurentRows) (hne : ∀ i, ∃ x, F i (vary T χ x) ≠ 0) :
    ∃ ψ : B.UnitaryParameters, ∀ i, F i ψ ≠ 0 := by
  let U := fun i => {x | F i (vary T χ x) ≠ 0}
  have hd (i) : Dense (U i) := by
    obtain ⟨x, hx⟩ := hne i
    exact dense_nonzero (analytic_row T χ (hF i)) hx
  have ho (i) : IsOpen (U i) :=
    isOpen_ne_fun (continuous_iff_continuousAt.mpr fun x =>
      (analytic_row T χ (hF i) x).continuousAt) continuous_const
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  exact ⟨vary T χ x, Set.mem_iInter.mp hx⟩

open Langlands.Group.RelativeWeyl

private theorem keep_nonzero (R : RootData T) (hR : Function.Injective R.action)
    [Finite B.W] (χ : B.UnitaryParameters) {ι : Type*} [Countable ι]
    (F : ι → B.UnitaryParameters → ℂ) (hF : ∀ i, F i ∈ B.laurentRows)
    (hne : ∀ i, F i χ ≠ 0) :
    ∃ ψ : B.UnitaryParameters, Function.Injective ψ.val.weylCharacter ∧ ∀ i, F i ψ ≠ 0 := by
  classical
  let P := {p : B.W × B.W // p.1 ≠ p.2}
  have diff (p : P) : ∃ t : B.borel.M, T.valuation (torusAction B.borel.M p.val.1⁻¹ t) ≠
      T.valuation (torusAction B.borel.M p.val.2⁻¹ t) := by
    by_contra! h
    apply p.property
    apply inv_injective
    apply hR
    apply MulEquiv.ext
    intro m
    have e := h (T.uniformizer m)
    rwa [R.valuation_equivariant, R.valuation_equivariant, T.valuation_uniformizer] at e
  choose t ht using diff
  let Q : P → B.UnitaryParameters → ℂ := fun p ψ =>
    (ψ.val.weylCharacter p.val.1 (t p) : ℂ) - (ψ.val.weylCharacter p.val.2 (t p) : ℂ)
  have hQ (p : P) : Q p ∈ B.laurentRows := by
    exact B.laurentRows.sub_mem
      (Submodule.subset_span ⟨torusAction B.borel.M p.val.1⁻¹ (t p), rfl⟩)
      (Submodule.subset_span ⟨torusAction B.borel.M p.val.2⁻¹ (t p), rfl⟩)
  have hn : ∀ i, ∃ x, Sum.elim Q F i (vary T χ x) ≠ 0 := by
    rintro (p | i)
    · obtain ⟨x, hx⟩ := separate T χ _ _ (ht p)
      exact ⟨x, sub_ne_zero.mpr hx⟩
    · exact ⟨0, by rw [vary_zero]; exact hne i⟩
  obtain ⟨ψ, hψ⟩ := choose_parameter T χ (Sum.elim Q F) (by rintro (p | i); exact hQ p; exact hF i) hn
  refine ⟨ψ, ?_, fun i => hψ (.inr i)⟩
  intro w v hw
  by_contra h
  let p : P := ⟨(w, v), h⟩
  apply hψ (.inl p)
  change (ψ.val.weylCharacter w (t p) : ℂ) - (ψ.val.weylCharacter v (t p) : ℂ) = 0
  rw [hw, sub_self]

end Parameters

end JacquetSpecialization

open JacquetSpecialization

variable {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {T : TorusCoordinates B} (R : RootData T)
  [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]

/-- Laurent sections vanishing modulo unipotent differences at the free
unitary parameters vanish modulo these differences at every unitary parameter. -/
theorem unramifiedJacquetSpecialization : UnramifiedJacquetSpecialization R := by
  classical
  intro hW hR hU J f _ hf hfree χ
  let : SecondCountableTopology B.borel.U := IsEmbedding.subtypeVal.isInducing.secondCountableTopology
  let d := TopologicalSpace.denseSeq B.borel.U
  have hd : DenseRange d := TopologicalSpace.denseRange_denseSeq _
  let ι := Σ n : {n : ℕ // n ≠ 0}, Fin n.val → ℕ
  let z (i : ι) (ψ : B.UnitaryParameters) :=
    ∑ j, (B.principalSeries ψ.val).representation (d (i.2 j)) (f ψ)
  have hz (ψ : B.UnitaryParameters) :
      f ψ ∈ Jacquet.Localization.relations (B.principalSeries ψ.val).representation B.borel.U 1 ↔
      ∃ i : ι, z i ψ = 0 := by
    rw [translate_test _ (B.principalSeries ψ.val).isSmooth _ hU d hd]
    constructor
    · rintro ⟨n, s, hn, hs⟩; exact ⟨⟨⟨n, hn⟩, s⟩, hs⟩
    · rintro ⟨i, hi⟩; exact ⟨_, i.2, i.1.property, hi⟩
  rw [hz]
  by_contra! h
  have he (i : ι) : ∃ g, B.eval χ.val (z i χ) g ≠ 0 := by
    by_contra! h0
    apply h i
    apply Subtype.ext
    apply Subtype.ext
    funext g
    exact h0 g
  choose g hg using he
  let F (i : ι) (ψ : B.UnitaryParameters) := B.eval ψ.val (z i ψ) (g i)
  have hF (i : ι) : F i ∈ B.laurentRows := by
    have heq : F i = ∑ j, fun ψ : B.UnitaryParameters =>
        B.eval ψ.val (f ψ) (g i * d (i.2 j)) := by
      funext ψ
      let ℓ : B.principalSeries ψ.val →ₗ[ℂ] ℂ :=
        { toFun := fun v => B.eval ψ.val v (g i)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      change ℓ (∑ j, (B.principalSeries ψ.val).representation (d (i.2 j)) (f ψ)) = _
      rw [map_sum, Finset.sum_apply]
      rfl
    rw [heq]
    exact Submodule.sum_mem _ fun _ _ => hf _
  obtain ⟨ψ, hp, hn⟩ := keep_nonzero T R hR χ F hF hg
  obtain ⟨i, hi⟩ := (hz ψ).mp (hfree ψ hp)
  apply hn i
  unfold F
  rw [hi]
  rfl

end Langlands.BaseChange.Unitary.PrincipalSeries
