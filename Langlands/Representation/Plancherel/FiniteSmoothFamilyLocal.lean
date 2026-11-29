import Langlands.Representation.Plancherel.SmoothFamilyPrescribedValues
import Langlands.Representation.Plancherel.UnitaryRegularOperatorSections
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Local criteria for finite smooth families on a finite torus

Smooth bump functions on the compact torus `J → Circle` glue local finite smooth
expansions into one global finite smooth expansion. Consequently an operator
family that is locally a regular numerator over a nonvanishing regular
denominator maps finite smooth families to finite smooth families.
-/

noncomputable section

open scoped ContDiff Topology NNReal

namespace Langlands.Plancherel

open UnramifiedOperatorFamily

universe uG uI uJ uK uV uW uX

section Bump

variable {J : Type uJ} [Fintype J]

/-- The squared Euclidean distance between two points of the finite torus,
computed in `ℂ^J`. -/
def torusDistSq (c z : J → Circle) : ℝ :=
  ∑ j, ‖((z j : Circle) : ℂ) - ((c j : Circle) : ℂ)‖ ^ 2

theorem continuous_torusDistSq (c : J → Circle) : Continuous (torusDistSq c) :=
  continuous_finsetSum _ fun j _ =>
    ((continuous_subtype_val.comp (continuous_apply j)).sub continuous_const).norm.pow 2

theorem torusDistSq_self (c : J → Circle) : torusDistSq c c = 0 := by
  simp [torusDistSq]

theorem contDiff_torusDistSq_comp (c : J → Circle) :
    ContDiff ℝ ∞ fun x : J → ℝ => torusDistSq c (finiteTorusExp x) := by
  unfold torusDistSq
  refine ContDiff.sum fun j _ => ContDiff.norm_sq ℂ (ContDiff.sub ?_ contDiff_const)
  change ContDiff ℝ ∞ fun x : J → ℝ => Complex.exp ((x j : ℂ) * Complex.I)
  exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
    ((Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ ↦ ℝ) j)).mul contDiff_const)

/-- Small squared-distance balls form a neighborhood basis. -/
theorem exists_torusDistSq_lt_subset {c : J → Circle} {O : Set (J → Circle)}
    (hO : IsOpen O) (hc : c ∈ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z, torusDistSq c z < δ → z ∈ O := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hO c hc
  refine ⟨ε ^ 2, by positivity, fun z hz => hball ?_⟩
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  have hj : ‖((z j : Circle) : ℂ) - ((c j : Circle) : ℂ)‖ ^ 2 ≤ torusDistSq c z :=
    Finset.single_le_sum (f := fun j => ‖((z j : Circle) : ℂ) - ((c j : Circle) : ℂ)‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ j)
  have h2 : ‖((z j : Circle) : ℂ) - ((c j : Circle) : ℂ)‖ < ε :=
    lt_of_pow_lt_pow_left₀ 2 hε.le (lt_of_le_of_lt hj hz)
  change dist ((z j : Circle) : ℂ) ((c j : Circle) : ℂ) < ε
  rwa [dist_eq_norm]

/-- A smooth bump function on the finite torus: it is `1` near the given point and its
closed support lies in the given open neighborhood. -/
theorem exists_torusBump {c : J → Circle} {O : Set (J → Circle)} (hO : IsOpen O)
    (hc : c ∈ O) :
    ∃ (ρ : (J → Circle) → ℝ) (W : Set (J → Circle)),
      ContDiff ℝ ∞ (ρ ∘ finiteTorusExp) ∧ (∀ z, 0 ≤ ρ z) ∧
      IsOpen W ∧ c ∈ W ∧ (∀ z ∈ W, ρ z = 1) ∧ tsupport ρ ⊆ O := by
  obtain ⟨δ, hδ, hsub⟩ := exists_torusDistSq_lt_subset hO hc
  refine ⟨fun z => Real.smoothTransition (2 - 3 * torusDistSq c z / δ),
    {z | torusDistSq c z < δ / 3}, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp
      (contDiff_const.sub ((contDiff_const.mul (contDiff_torusDistSq_comp c)).div_const δ))
  · exact fun z => Real.smoothTransition.nonneg _
  · exact isOpen_lt (continuous_torusDistSq c) continuous_const
  · change torusDistSq c c < δ / 3
    rw [torusDistSq_self]
    positivity
  · intro z hz
    apply Real.smoothTransition.one_of_one_le
    have hz' : torusDistSq c z < δ / 3 := hz
    have : 3 * torusDistSq c z / δ < 1 := by
      rw [div_lt_one hδ]
      linarith
    linarith
  · refine (closure_minimal ?_ (isClosed_le (continuous_torusDistSq c)
      (continuous_const (y := 2 * δ / 3)))).trans ?_
    · intro z hz
      by_contra h
      have h' : 2 * δ / 3 < torusDistSq c z := lt_of_not_ge h
      apply hz
      apply Real.smoothTransition.zero_of_nonpos
      have : 2 ≤ 3 * torusDistSq c z / δ := by
        rw [le_div_iff₀ hδ]
        linarith
      linarith
    · intro z hz
      have hz' : torusDistSq c z ≤ 2 * δ / 3 := hz
      exact hsub z (by linarith)

/-- A bump times a function smooth on a neighborhood of the bump's closed
support is smooth on the whole torus. -/
theorem isSmoothFiniteTorusFunction_bump_mul {ρ : (J → Circle) → ℝ}
    {O : Set (J → Circle)} {f : (J → Circle) → ℂ}
    (hρ : ContDiff ℝ ∞ (ρ ∘ finiteTorusExp)) (hρO : tsupport ρ ⊆ O) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ (f ∘ finiteTorusExp) (finiteTorusExp ⁻¹' O)) :
    IsSmoothFiniteTorusFunction fun z => (ρ z : ℂ) * f z := by
  unfold IsSmoothFiniteTorusFunction
  have hexp : Continuous (finiteTorusExp (J := J)) :=
    (isOpenQuotientMap_finiteTorusExp J).continuous
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : finiteTorusExp x ∈ O
  · have hU : finiteTorusExp ⁻¹' O ∈ 𝓝 x := (hO.preimage hexp).mem_nhds hx
    exact (Complex.ofRealCLM.contDiff.comp hρ).contDiffAt.mul (hf.contDiffAt hU)
  · have hx' : finiteTorusExp x ∉ tsupport ρ := fun h => hx (hρO h)
    have hev : (fun z => (ρ z : ℂ) * f z) ∘ finiteTorusExp =ᶠ[𝓝 x] fun _ => 0 := by
      have hn : (tsupport ρ)ᶜ ∈ 𝓝 (finiteTorusExp x) :=
        (isClosed_tsupport ρ).isOpen_compl.mem_nhds hx'
      filter_upwards [hexp.continuousAt.preimage_mem_nhds hn] with y hy
      have h0 : ρ (finiteTorusExp y) = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [h0]
    exact contDiffAt_const.congr_of_eventuallyEq hev

end Bump

section Gluing

variable {J : Type uJ} [Fintype J]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {X : Type uX} [AddCommGroup X] [Module ℂ X]

/-- A finite expansion in fixed vectors with globally smooth coefficients is a
finite smooth family. -/
theorem sum_smul_mem_finiteSmoothFamilies {ι : Type*} [Fintype ι]
    (f : ι → (J → Circle) → ℂ) (hf : ∀ i, IsSmoothFiniteTorusFunction (f i))
    (v : ι → V) :
    (fun z => ∑ i, f i z • v i) ∈ finiteSmoothFamilies J V := by
  have h := (finiteSmoothFamilies J V).sum_mem (t := Finset.univ)
    (f := fun i => fun z => f i z • v i)
    (fun i _ => Submodule.subset_span ⟨⟨f i, hf i⟩, v i, rfl⟩)
  convert h using 1
  funext z
  simp [Finset.sum_apply]

/-- A function on the finite torus that agrees near every point with a finite
smooth family is a finite smooth family. The local families are glued by a
finite smooth partition of unity. -/
theorem mem_finiteSmoothFamilies_of_locallyEq (F : (J → Circle) → V)
    (h : ∀ c : J → Circle, ∃ O : Set (J → Circle), IsOpen O ∧ c ∈ O ∧
      ∃ G ∈ finiteSmoothFamilies J V, ∀ z ∈ O, F z = G z) :
    F ∈ finiteSmoothFamilies J V := by
  classical
  choose O hO hcO G hG hFG using h
  choose ρ U hρ hρ0 hU hcU hρ1 hρO using fun c => exists_torusBump (hO c) (hcO c)
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun z _ => Set.mem_iUnion.mpr ⟨z, hcU z⟩)
  let σ : (J → Circle) → ℝ := fun z => ∑ c ∈ t, ρ c z
  have hσ : ∀ z, 1 ≤ σ z := by
    intro z
    obtain ⟨c, hct, hzc⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
    calc (1 : ℝ) = ρ c z := (hρ1 c z hzc).symm
      _ ≤ σ z := Finset.single_le_sum (fun c _ => hρ0 c z) hct
  have hσs : ContDiff ℝ ∞ (σ ∘ finiteTorusExp) := by
    change ContDiff ℝ ∞ fun x => ∑ c ∈ t, (ρ c ∘ finiteTorusExp) x
    exact ContDiff.sum fun c _ => hρ c
  let f : (J → Circle) → (J → Circle) → ℂ := fun c z => ((ρ c z / σ z : ℝ) : ℂ)
  have hf : ∀ c, IsSmoothFiniteTorusFunction (f c) := by
    intro c
    unfold IsSmoothFiniteTorusFunction
    exact Complex.ofRealCLM.contDiff.comp
      ((hρ c).div hσs fun x => (zero_lt_one.trans_le (hσ _)).ne')
  have hsum : F = ∑ c ∈ t, fun z => f c z • G c z := by
    funext z
    rw [Finset.sum_apply]
    have hterm : ∀ c ∈ t, f c z • G c z = f c z • F z := by
      intro c _
      by_cases hz : ρ c z = 0
      · simp [f, hz]
      · rw [hFG c z (hρO c (subset_tsupport _ hz))]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    have hone : ∑ c ∈ t, f c z = 1 := by
      simp only [f]
      rw [← Complex.ofReal_sum, ← Finset.sum_div, div_self (zero_lt_one.trans_le (hσ z)).ne',
        Complex.ofReal_one]
    rw [hone, one_smul]
  rw [hsum]
  exact Submodule.sum_mem _ fun c _ => smul_mem_finiteSmoothFamilies (hf c) (hG c)

/-- Local finite expansions whose coefficients are smooth on the neighborhood
glue to a finite smooth family. -/
theorem mem_finiteSmoothFamilies_of_locally (F : (J → Circle) → V)
    (h : ∀ c : J → Circle, ∃ O : Set (J → Circle), IsOpen O ∧ c ∈ O ∧
      ∃ (ι : Type) (_ : Fintype ι) (f : ι → (J → Circle) → ℂ) (v : ι → V),
        (∀ i, ContDiffOn ℝ ∞ (f i ∘ finiteTorusExp) (finiteTorusExp ⁻¹' O)) ∧
        ∀ z ∈ O, F z = ∑ i, f i z • v i) :
    F ∈ finiteSmoothFamilies J V := by
  refine mem_finiteSmoothFamilies_of_locallyEq F fun c => ?_
  obtain ⟨O, hO, hc, ι, _, f, v, hf, hF⟩ := h c
  obtain ⟨ρ, U, hρ, -, hU, hcU, hρ1, hρO⟩ := exists_torusBump hO hc
  refine ⟨U ∩ O, hU.inter hO, ⟨hcU, hc⟩, fun z => ∑ i, ((ρ z : ℂ) * f i z) • v i,
    sum_smul_mem_finiteSmoothFamilies _
      (fun i => isSmoothFiniteTorusFunction_bump_mul hρ hρO hO (hf i)) v, ?_⟩
  intro z hz
  rw [hF z hz.2]
  simp [hρ1 z hz.1]

/-- Near every parameter, each fixed input has a finite expansion in fixed
vectors whose coefficients are smooth on that neighborhood. -/
def IsLocallySmoothFamily (T : (J → Circle) → V →ₗ[ℂ] W) : Prop :=
  ∀ (c : J → Circle) (x : V), ∃ O : Set (J → Circle), IsOpen O ∧ c ∈ O ∧
    ∃ (ι : Type) (_ : Fintype ι) (f : ι → (J → Circle) → ℂ) (w : ι → W),
      (∀ i, ContDiffOn ℝ ∞ (f i ∘ finiteTorusExp) (finiteTorusExp ⁻¹' O)) ∧
      ∀ z ∈ O, T z x = ∑ i, f i z • w i

/-- A locally smooth operator family maps finite smooth families to finite
smooth families. -/
theorem IsLocallySmoothFamily.apply_mem_finiteSmoothFamilies
    {T : (J → Circle) → V →ₗ[ℂ] W} (hT : IsLocallySmoothFamily T)
    {R : (J → Circle) → V} (hR : R ∈ finiteSmoothFamilies J V) :
    (fun z => T z (R z)) ∈ finiteSmoothFamilies J W := by
  classical
  obtain ⟨n, g, v, hg⟩ := (mem_finiteSmoothFamilies_iff J V R).mp hR
  refine mem_finiteSmoothFamilies_of_locally _ fun c => ?_
  choose O hO hcO ι hι f w hf hTw using fun k : Fin n => hT c (v k)
  have hexp : Continuous (finiteTorusExp (J := J)) :=
    (isOpenQuotientMap_finiteTorusExp J).continuous
  refine ⟨⋂ k, O k, isOpen_iInter_of_finite hO, Set.mem_iInter.mpr hcO,
    Σ k, ι k, inferInstance, fun p z => (g p.1).val z * f p.1 p.2 z, fun p => w p.1 p.2,
    fun p => ?_, fun z hz => ?_⟩
  · have hsub : finiteTorusExp ⁻¹' (⋂ k, O k) ⊆ finiteTorusExp ⁻¹' O p.1 :=
      Set.preimage_mono (Set.iInter_subset _ _)
    have hgp : IsSmoothFiniteTorusFunction (g p.1).val := (g p.1).property
    exact hgp.contDiffOn.mul ((hf p.1 p.2).mono hsub)
  · rw [hg z, map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, hTw k z (Set.mem_iInter.mp hz k), Finset.smul_sum]
    simp only [smul_smul]

theorem IsLocallySmoothFamily.const_comp {T : (J → Circle) → V →ₗ[ℂ] W}
    (hT : IsLocallySmoothFamily T) (L : W →ₗ[ℂ] X) :
    IsLocallySmoothFamily fun z => L.comp (T z) := by
  intro c x
  obtain ⟨O, hO, hc, ι, hι, f, w, hf, hT⟩ := hT c x
  refine ⟨O, hO, hc, ι, hι, f, fun i => L (w i), hf, fun z hz => ?_⟩
  simp [hT z hz, map_sum, map_smul]

theorem IsLocallySmoothFamily.comp_const {T : (J → Circle) → V →ₗ[ℂ] W}
    (hT : IsLocallySmoothFamily T) (L : X →ₗ[ℂ] V) :
    IsLocallySmoothFamily fun z => (T z).comp L :=
  fun c x => hT c (L x)

/-- Composition of locally smooth families is locally smooth. -/
theorem IsLocallySmoothFamily.comp {S : (J → Circle) → W →ₗ[ℂ] X}
    {T : (J → Circle) → V →ₗ[ℂ] W} (hS : IsLocallySmoothFamily S)
    (hT : IsLocallySmoothFamily T) :
    IsLocallySmoothFamily fun z => (S z).comp (T z) := by
  classical
  intro c x
  obtain ⟨O, hO, hc, ι, hι, f, w, hf, hTw⟩ := hT c x
  choose O' hO' hcO' κ hκ f' w' hf' hSw using fun i : ι => hS c (w i)
  refine ⟨O ∩ ⋂ i, O' i, hO.inter (isOpen_iInter_of_finite hO'),
    ⟨hc, Set.mem_iInter.mpr hcO'⟩, Σ i, κ i, inferInstance,
    fun p z => f p.1 z * f' p.1 p.2 z, fun p => w' p.1 p.2, fun p => ?_, fun z hz => ?_⟩
  · have h1 : finiteTorusExp ⁻¹' (O ∩ ⋂ i, O' i) ⊆ finiteTorusExp ⁻¹' O :=
      Set.preimage_mono Set.inter_subset_left
    have h2 : finiteTorusExp ⁻¹' (O ∩ ⋂ i, O' i) ⊆ finiteTorusExp ⁻¹' O' p.1 :=
      Set.preimage_mono (Set.inter_subset_right.trans (Set.iInter_subset _ _))
    exact ((hf p.1).mono h1).mul ((hf' p.1 p.2).mono h2)
  · rw [LinearMap.comp_apply, hTw z hz.1, map_sum, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, hSw i z (Set.mem_iInter.mp hz.2 i), Finset.smul_sum]
    simp only [smul_smul]

/-- A constant operator family is locally smooth. -/
theorem isLocallySmoothFamily_const (L : V →ₗ[ℂ] W) :
    IsLocallySmoothFamily fun _ : J → Circle => L := by
  intro c x
  exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, PUnit, inferInstance, fun _ _ => 1,
    fun _ => L x, fun _ => contDiffOn_const, fun z _ => by simp⟩

theorem IsLocallySmoothFamily.congr {T T' : (J → Circle) → V →ₗ[ℂ] W}
    (hT : IsLocallySmoothFamily T) (h : ∀ z, T z = T' z) : IsLocallySmoothFamily T' := by
  have : T = T' := funext h
  exact this ▸ hT

/-- Reindexing by an integer torus monomial preserves local smoothness. -/
theorem IsLocallySmoothFamily.comp_monomial {K : Type uK} [Fintype K]
    {T : (J → Circle) → V →ₗ[ℂ] W} (hT : IsLocallySmoothFamily T) (a : J → K → ℤ) :
    IsLocallySmoothFamily fun z => T (finiteTorusMonomial a z) := by
  intro c x
  obtain ⟨O, hO, hc, ι, hι, f, w, hf, hTw⟩ := hT (finiteTorusMonomial a c) x
  have hmono : Continuous (finiteTorusMonomial (K := K) a) :=
    continuous_pi fun j => continuous_finsetProd _ fun k _ =>
      (continuous_apply k).zpow (a j k)
  refine ⟨finiteTorusMonomial a ⁻¹' O, hO.preimage hmono, hc, ι, hι,
    fun i z => f i (finiteTorusMonomial a z), w, fun i => ?_, fun z hz => hTw _ hz⟩
  have hcomp : (fun z => f i (finiteTorusMonomial a z)) ∘ finiteTorusExp =
      (f i ∘ finiteTorusExp) ∘ finiteTorusMonomialLift a := by
    funext y
    simp only [Function.comp_apply, finiteTorusExp_monomialLift]
  rw [hcomp]
  refine (hf i).comp (contDiff_finiteTorusMonomialLift a).contDiffOn ?_
  intro y hy
  simpa only [Set.mem_preimage, finiteTorusExp_monomialLift] using hy

end Gluing

section Regular

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {I : Type uI} (ν : I → (G →* ℝ≥0ˣ))
  {J : Type uJ} [Fintype J] (e : unitaryUnramifiedCharacters ν ≃* (J → Circle))
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

set_option hygiene false in
local notation "χ" z => (⟨(e.symm z).val, (e.symm z).property.1⟩ : unramifiedCharacters ν)

/-- An operator family that near every point of the torus is a polynomial
numerator over a regular denominator nonvanishing on that neighborhood is
locally smooth in Laurent unitary coordinates. -/
theorem isLocallySmoothFamily_of_locallyRegular
    (he : HasLaurentUnitaryCoordinates ν e) (T : (J → Circle) → V →ₗ[ℂ] W)
    (hT : ∀ c : J → Circle, ∃ (O : Set (J → Circle)) (N : unramifiedCharacters ν → V →ₗ[ℂ] W)
      (d : unramifiedRegularFunctions ν),
      IsOpen O ∧ c ∈ O ∧ IsPolynomialOperatorOn Set.univ (fun z => N z.val) ∧
      ∀ z ∈ O, d.val (χ z) ≠ 0 ∧ T z = (d.val (χ z))⁻¹ • N (χ z)) :
    IsLocallySmoothFamily T := by
  intro c x
  obtain ⟨O, N, d, hO, hc, hN, hTO⟩ := hT c
  obtain ⟨n, b, w, hbw⟩ := hN x
  have hd := isSmoothFiniteTorusFunction_unramifiedRegularFunction ν e he d
  refine ⟨O, hO, hc, Fin n, inferInstance,
    fun i z => (d.val (χ z))⁻¹ * (b i).val (χ z), w, fun i => ?_, fun z hz => ?_⟩
  · have hinv : ContDiffOn ℝ ∞ (fun y => (d.val (χ (finiteTorusExp y)))⁻¹)
        (finiteTorusExp ⁻¹' O) :=
      hd.contDiffOn.inv fun y hy => (hTO _ hy).1
    exact hinv.mul
      (isSmoothFiniteTorusFunction_unramifiedRegularFunction ν e he (b i)).contDiffOn
  · have hval : N (χ z) x = ∑ i, (b i).val (χ z) • w i := hbw ⟨χ z, Set.mem_univ _⟩
    rw [(hTO z hz).2, LinearMap.smul_apply, hval, Finset.smul_sum]
    simp only [smul_smul]

/-- Regular functions stay smooth along any parameter map whose character
evaluations are smooth. -/
theorem isSmoothFiniteTorusFunction_regular_comp
    (κ : (J → Circle) → unramifiedCharacters ν)
    (hκ : ∀ g : G, IsSmoothFiniteTorusFunction (fun z => unramifiedEvaluation ν g (κ z)))
    (f : unramifiedRegularFunctions ν) :
    IsSmoothFiniteTorusFunction (fun z => f.val (κ z)) := by
  refine Algebra.adjoin_induction
    (p := fun a _ => (fun z => a (κ z)) ∈ smoothFiniteTorusFunctions J)
    ?_ ?_ ?_ ?_ f.property
  · rintro _ ⟨g, rfl⟩
    exact hκ g
  · intro c
    exact (smoothFiniteTorusFunctions J).algebraMap_mem c
  · intro a b ha hb hsa hsb
    exact (smoothFiniteTorusFunctions J).add_mem hsa hsb
  · intro a b ha hb hsa hsb
    exact (smoothFiniteTorusFunctions J).mul_mem hsa hsb

/-- An operator family that near every point of the torus is a polynomial
numerator over a regular denominator, both read along a parameter map with
smooth character evaluations, is locally smooth. -/
theorem isLocallySmoothFamily_of_locallyRegular_comp
    (κ : (J → Circle) → unramifiedCharacters ν)
    (hκ : ∀ g : G, IsSmoothFiniteTorusFunction (fun z => unramifiedEvaluation ν g (κ z)))
    (T : (J → Circle) → V →ₗ[ℂ] W)
    (hT : ∀ c : J → Circle, ∃ (O : Set (J → Circle)) (N : unramifiedCharacters ν → V →ₗ[ℂ] W)
      (d : unramifiedRegularFunctions ν),
      IsOpen O ∧ c ∈ O ∧ IsPolynomialOperatorOn Set.univ (fun z => N z.val) ∧
      ∀ z ∈ O, d.val (κ z) ≠ 0 ∧ T z = (d.val (κ z))⁻¹ • N (κ z)) :
    IsLocallySmoothFamily T := by
  intro c x
  obtain ⟨O, N, d, hO, hc, hN, hTO⟩ := hT c
  obtain ⟨n, b, w, hbw⟩ := hN x
  have hd := isSmoothFiniteTorusFunction_regular_comp ν κ hκ d
  refine ⟨O, hO, hc, Fin n, inferInstance,
    fun i z => (d.val (κ z))⁻¹ * (b i).val (κ z), w, fun i => ?_, fun z hz => ?_⟩
  · have hinv : ContDiffOn ℝ ∞ (fun y => (d.val (κ (finiteTorusExp y)))⁻¹)
        (finiteTorusExp ⁻¹' O) :=
      hd.contDiffOn.inv fun y hy => (hTO _ hy).1
    exact hinv.mul (isSmoothFiniteTorusFunction_regular_comp ν κ hκ (b i)).contDiffOn
  · have hval : N (κ z) x = ∑ i, (b i).val (κ z) • w i := hbw ⟨κ z, Set.mem_univ _⟩
    rw [(hTO z hz).2, LinearMap.smul_apply, hval, Finset.smul_sum]
    simp only [smul_smul]

end Regular

end Langlands.Plancherel
