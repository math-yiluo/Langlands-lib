import Langlands.Endoscopy.Tempered.HoweGermStatement
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Finite restriction turns pointwise vanishing into a neighborhood of expansion. -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis HarmonicAnalysis.Distribution HarmonicAnalysis.UnitConjugation
open MulAction MeasureTheory Filter

namespace HoweGerm

/-- In a finite-dimensional space `W` of linear forms on `V`, eventual
vanishing of a sequence `R n` at each vector satisfying `P` is simultaneous:
eventually every `R n` vanishes at all such vectors at once. -/
theorem simultaneous {V : Type*} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ (Module.Dual ℂ V)) [FiniteDimensional ℂ W]
    (R : ℕ → W) (P : V → Prop) (h : ∀ f, P f → ∀ᶠ n in atTop, (R n).val f = 0) :
    ∀ᶠ n in atTop, ∀ f, P f → (R n).val f = 0 := by
  let E (v : V) : Module.Dual ℂ W := (Module.Dual.eval ℂ V v).comp W.subtype
  obtain ⟨I, hI, _, hspan, _⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℂ (E '' {v | P v})
  have h' (e : Module.Dual ℂ W) (he : e ∈ I) : ∀ᶠ n in atTop, e (R n) = 0 := by
    obtain ⟨v, hv, rfl⟩ := hI he
    exact h v hv
  filter_upwards [(eventually_all_finset I).2 h'] with n hn
  let ev := Module.Dual.eval ℂ W (R n)
  have hk : Submodule.span ℂ (I : Set (Module.Dual ℂ W)) ≤ LinearMap.ker ev :=
    Submodule.span_le.mpr fun e he => hn e he
  rw [hspan] at hk
  exact fun f hf => hk (Submodule.subset_span (Set.mem_image_of_mem E hf))

variable {Y : Type} [TopologicalSpace Y] {I O : Type*} {G : Type*} [Group G]

/-- The tests killed eventually by the sequence `R`. The annihilator of this
submodule consists of invariant distributions on the limiting fiber. -/
private def eventualKernel (R : ℕ → Distribution Y) : Submodule ℂ (SchwartzBruhat Y) where
  carrier := {f | ∀ᶠ n in atTop, R n f = 0}
  zero_mem' := Eventually.of_forall fun _ => map_zero _
  add_mem' {f g} hf hg := (hf.and hg).mono fun n h => by rw [map_add, h.1, h.2, add_zero]
  smul_mem' c f hf := hf.mono fun n h => by rw [map_smul, h, smul_zero]

/-- Let `R n` be invariant distributions that eventually kill every test
vanishing on the finite cone `N` of `D`. Then every test killed by all the
regular and lower orbital distributions of `D` is eventually killed by
`R n`. -/
theorem vanishes [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MulAction G Y] [ContinuousSMul G Y]
    (D : CharacterGerm I Y O) {N : Set Y} (hN : D.FiniteCone G N)
    (R : ℕ → Distribution Y) (hi : ∀ n (g : G), pushforward (Homeomorph.smul g) (R n) = R n)
    (hz : ∀ f : SchwartzBruhat Y, (∀ x ∈ N, f x = 0) → ∀ᶠ n in atTop, R n f = 0)
    (f : SchwartzBruhat Y) (hr : ∀ o, D.regular o f = 0) (hl : ∀ j, D.lower j f = 0) :
    ∀ᶠ n in atTop, R n f = 0 := by
  obtain ⟨hclosed, s, L, hcover, hL⟩ := hN
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (eventualKernel R) f).mp
  intro E hE
  have ha := (Submodule.mem_dualAnnihilator E).mp hE
  have hsup : E ∈ supportedOn N := fun φ hφ => ha φ (hz φ hφ)
  have hinv (g : G) : pushforward (Homeomorph.smul g) E = E := by
    ext φ
    rw [pushforward_apply, ← sub_eq_zero, ← map_sub]
    apply ha
    exact Eventually.of_forall fun n => by
      rw [map_sub, ← pushforward_apply, hi, sub_self]
  have hspan := finiteOrbitDistributionSpanning G Y N s L hclosed hcover
    (fun x hx => (hL x hx).2) E hsup hinv
  let ev := Module.Dual.eval ℂ (SchwartzBruhat Y) f
  have hk : Submodule.span ℂ (L '' (s : Set Y)) ≤ LinearMap.ker ev := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, hx, rfl⟩
    change L x f = 0
    rcases (hL x hx).1 with ⟨o, h⟩ | ⟨j, h⟩
    · rw [← h]
      exact hr o
    · rw [← h]
      exact hl j
  exact hk hspan

/-- Let `r n` lie in a finite-dimensional space `W` of linear forms on `V`
and eventually kill each vector of the common kernel of finitely many forms
`A o` and `C j`. Then some `r n` is a linear combination of the `A o` and the
`C j`, with separate coefficient families for the two kinds of form. -/
theorem extractCoefficients {V O K : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype O] [Fintype K] (W : Submodule ℂ (Module.Dual ℂ V)) [FiniteDimensional ℂ W]
    (r : ℕ → W) (A : O → Module.Dual ℂ V) (C : K → Module.Dual ℂ V)
    (h : ∀ f : V, (∀ o, A o f = 0) → (∀ j, C j f = 0) → ∀ᶠ n in atTop, (r n).val f = 0) :
    ∃ (n : ℕ) (a : O → ℂ) (b : K → ℂ), ∀ f : V, (r n).val f =
      (∑ o, a o * A o f) + ∑ j, b j * C j f := by
  let B : O ⊕ K → Module.Dual ℂ V := Sum.elim A C
  have ht (f : V) (hf : ∀ i, B i f = 0) : ∀ᶠ n in atTop, (r n).val f = 0 :=
    h f (fun o => hf (.inl o)) (fun j => hf (.inr j))
  obtain ⟨n, hn⟩ := (simultaneous W r (fun f => ∀ i, B i f = 0) ht).exists
  have hker : (⨅ i, LinearMap.ker (B i)) ≤ LinearMap.ker (r n).val :=
    fun f hf => hn f ((Submodule.mem_iInf _).mp hf)
  have hmem := mem_span_of_iInf_ker_le_ker (𝕜 := ℂ) (E := V) (ι := O ⊕ K)
    (L := B) (K := (r n).val) hker
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  refine ⟨n, c ∘ Sum.inl, c ∘ Sum.inr, fun f => ?_⟩
  have he := LinearMap.congr_fun hc.symm f
  rw [LinearMap.sum_apply, Fintype.sum_sum_type] at he
  simp only [LinearMap.smul_apply, smul_eq_mul] at he
  exact he

/-- Let `R n` be invariant distributions that eventually kill every test
vanishing on the finite cone `N` of `D`, and suppose that their restrictions
to a space of tests `V` lie in one finite-dimensional space `W` of linear
forms. Then on `V` some `R n` is a linear combination of the regular and
lower orbital distributions of `D`. -/
theorem uniform [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MulAction G Y] [ContinuousSMul G Y] [Fintype O]
    (D : CharacterGerm I Y O) {N : Set Y} (hN : D.FiniteCone G N)
    (R : ℕ → Distribution Y) (hi : ∀ n (g : G), pushforward (Homeomorph.smul g) (R n) = R n)
    (hz : ∀ f : SchwartzBruhat Y, (∀ x ∈ N, f x = 0) → ∀ᶠ n in atTop, R n f = 0)
    (V : Submodule ℂ (SchwartzBruhat Y)) (W : Submodule ℂ (Module.Dual ℂ V))
    [FiniteDimensional ℂ W] (hw : ∀ n, (R n).comp V.subtype ∈ W) :
    ∃ (n : ℕ) (a : O → ℂ) (b : D.K → ℂ), ∀ f ∈ V, R n f =
      (∑ o, a o * D.regular o f) + ∑ j, b j * D.lower j f := by
  let r (n) : W := ⟨(R n).comp V.subtype, hw n⟩
  obtain ⟨n, a, b, h⟩ := extractCoefficients W r (fun o => (D.regular o).comp V.subtype)
    (fun j => (D.lower j).comp V.subtype) (fun f : V => vanishes D hN R hi hz f.val)
  exact ⟨n, a, b, fun f hf => h ⟨f, hf⟩⟩

variable {F : Type} [Field F] [TopologicalSpace F] [AddCommGroup Y] [Module F Y]
    [IsModuleTopology F Y]

section Action
variable [MulAction G Y] [ContinuousConstSMul G Y] [SMulCommClass G F Y]

/-- When the group action commutes with field scalars, the dilate of a
distribution with `OrbitalSupport G K Q` by a unit `t` has orbital support on
every set `K'` that contains `t • K`. -/
theorem dilate_support [IsTopologicalRing F] {K : Set Y} {Q : Distribution Y}
    (hQ : OrbitalSupport G K Q) (t : Fˣ) {K' : Set Y} (h : ∀ x ∈ K, (t : F) • x ∈ K') :
    OrbitalSupport G K' (dilateDistribution t Q) := by
  constructor
  · intro g
    ext f
    rw [pushforward_apply, dilateDistribution_apply, dilateDistribution_apply]
    refine Eq.trans ?_ (LinearMap.congr_fun (hQ.1 g) (scalarDilation t⁻¹ f))
    rw [pushforward_apply]
    congr 1
    ext x
    rw [scalarDilation_apply, Hecke.TestFunction.pullback_apply, Hecke.TestFunction.pullback_apply,
      scalarDilation_apply, Homeomorph.smul_apply, Homeomorph.smul_apply, Units.smul_def,
      Units.smul_def, smul_comm g]
  intro f hf
  apply hQ.2
  intro y hy
  simp only [Set.mem_iUnion, mem_orbit_iff] at hy
  obtain ⟨x, hx, g, rfl⟩ := hy
  change scalarDilation t⁻¹ f (g • x) = 0
  rw [scalarDilation_apply, inv_inv, Units.smul_def, ← smul_comm g]
  exact hf _ (Set.mem_iUnion₂.mpr ⟨_, h x hx, mem_orbit_iff.mpr ⟨g, rfl⟩⟩)

/-- Let `Q` have orbital support on a compact set `K`, let `χ` be a
continuous invariant map and let the scalars `t n` tend to zero. Then the
dilates of `Q` by `t n` eventually kill each test that vanishes on the fiber
of `χ` through zero. -/
theorem offFiber [IsTopologicalRing F] [T2Space F] {K : Set Y} (hk : IsCompact K)
    {Q : Distribution Y} (hQ : OrbitalSupport G K Q)
    {b : ℕ} (χ : Y → Fin b → F) (hc : Continuous χ) (hi : ∀ (g : G) y, χ (g • y) = χ y)
    {t : ℕ → Fˣ} (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0))
    (f : SchwartzBruhat Y) (hf : ∀ x ∈ χ ⁻¹' {χ 0}, f x = 0) :
    ∀ᶠ n in atTop, dilateDistribution (t n) Q f = 0 := by
  let V := (χ '' Function.support f)ᶜ
  have hv : IsOpen V := ((Hecke.TestFunction.isCompact_support f).image hc).isClosed.isOpen_compl
  have h0 : χ 0 ∈ V := by
    rintro ⟨x, hx, he⟩
    exact hx (hf x he)
  let U := (fun p : F × Y => χ (p.1 • p.2)) ⁻¹' V
  have hu : IsOpen U := hv.preimage (hc.comp (continuous_fst.smul continuous_snd))
  have hsub : ({0} : Set F) ×ˢ K ⊆ U := by
    rintro ⟨a, x⟩ ⟨ha, -⟩
    change a = 0 at ha
    change χ (a • x) ∈ V
    rwa [ha, zero_smul]
  obtain ⟨A, B, ha, _, ha0, hb, hab⟩ := generalized_tube_lemma isCompact_singleton hk hu hsub
  filter_upwards [ht.eventually (ha.mem_nhds (ha0 (Set.mem_singleton 0)))] with n hn
  apply hQ.2
  intro y hy
  simp only [Set.mem_iUnion, mem_orbit_iff] at hy
  obtain ⟨x, hx, g, rfl⟩ := hy
  have hχ : χ ((t n : F) • x) ∈ V := hab (show ((t n : F), x) ∈ A ×ˢ B from ⟨hn, hb hx⟩)
  change scalarDilation (t n)⁻¹ f (g • x) = 0
  rw [scalarDilation_apply, inv_inv, Units.smul_def, ← smul_comm g]
  exact Function.notMem_support.mp (fun hy => hχ ⟨_, hy, hi g _⟩)

end Action

variable [ValuativeRel F] [IsNonarchimedeanLocalField F] [FiniteDimensional F Y]
    [MeasurableSpace Y] [BorelSpace Y]

/-- If `a⁻¹ • x ∈ U` wherever `φ x ≠ 0`, then the dilate by `a` of the Fourier
transform of `φ` is invariant by translations in the annihilator of `U`. -/
theorem onLattice (ψ : UnitaryAdditiveCharacter F) {β : LinearMap.BilinForm F Y}
    (hs : β.IsSymm) (hn : β.Nondegenerate) (dY : AdditiveHaarMeasure Y)
    (a : Fˣ) (U : Set Y) (φ : SchwartzBruhat Y)
    (hφ : ∀ x, φ x ≠ 0 → a⁻¹ • x ∈ U) :
    scalarDilation a (pairingFourierSB ψ hs hn dY φ) ∈ latticeInvariantTests
      ((isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator U) := by
  let he := isSelfDualBicharacter_pairingCharacter ψ hs hn
  intro z hz x
  rw [scalarDilation_apply, scalarDilation_apply, pairingFourierSB_apply, pairingFourierSB_apply]
  apply integral_congr_ae
  filter_upwards [] with y
  by_cases hy : φ y = 0
  · simp [hy]
  have hzy : pairingCharacter ψ β (a⁻¹ • z) y = 1 := by
    rw [he.symm]
    refine Eq.trans ?_ ((he.mem_annihilator.mp hz) _ (hφ y hy))
    unfold pairingCharacter
    rw [Units.smul_def, Units.smul_def, map_smul (β y), map_smul β, LinearMap.smul_apply]
  change pairingCharacter ψ β (a⁻¹ • (x + z)) y * φ y = pairingCharacter ψ β (a⁻¹ • x) y * φ y
  rw [smul_add, he.map_add_left, hzy, mul_one]

omit [FiniteDimensional F Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Howe finiteness for `L` puts the restrictions to `L`-invariant tests of
all the dilates of `Q` by scalars `t n` tending to zero in one
finite-dimensional space of linear forms. -/
theorem bounded [TopologicalSpace G] [MulAction G Y] [ContinuousSMul G Y]
    [SMulCommClass G F Y] (L : AddSubgroup Y) (hL : HoweFinite G L)
    {K : Set Y} (hk : IsCompact K) {Q : Distribution Y} (hQ : OrbitalSupport G K Q)
    {t : ℕ → Fˣ} (ht : Tendsto (fun n => (t n : F)) atTop (𝓝 0)) :
    ∃ W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)), FiniteDimensional ℂ W ∧
      ∀ n, (dilateDistribution (t n) Q).comp (latticeInvariantTests L).subtype ∈ W := by
  let S := insert (0 : F) (Set.range fun n => (t n : F))
  let K' := (fun p : F × Y => p.1 • p.2) '' (S ×ˢ K)
  have hk' : IsCompact K' :=
    (ht.isCompact_insert_range.prod hk).image (continuous_fst.smul continuous_snd)
  obtain ⟨W, hw, h⟩ := hL K' hk'
  refine ⟨W, hw, fun n => h _ (dilate_support hQ _ ?_)⟩
  intro x hx
  exact ⟨((t n : F), x), ⟨Set.mem_insert_of_mem _ (Set.mem_range_self n), hx⟩, rfl⟩

end HoweGerm

open HoweGerm

universe g i v o k

/-- The conclusion of `HoweGermStatement` from a weaker finiteness input: for
each character it suffices to bound the restrictions to `L`-invariant tests
of the single sequence of dilates of its Fourier germ by the squares
`t n ^ 2`. -/
theorem howeGermOfFiniteRange :
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (dY : AdditiveHaarMeasure Y)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [SigmaCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [MulAction G Y] [ContinuousSMul G Y] [SMulCommClass G F Y]
    {I : Type i} (π : CharacterFamily.{g,i,v} G I) {O : Type o} [Fintype O]
    (D : CharacterGerm.{i,0,o,k} I Y O) (e : OpenPartialHomeomorph Y G)
    {b : ℕ} (χ : Y → Fin b → F) (t : ℕ → Fˣ) (U : Set Y),
    let T := pairingFourierSB ψ hs hn dY
    let L := (isSelfDualBicharacter_pairingCharacter ψ hs hn).annihilator U
    U ∈ 𝓝 (0 : Y) → Tendsto (fun n => (t n : F)) atTop (𝓝 0) →
    D.InvariantFiber (G := G) χ →
    (∀ i, ∃ (Q : Distribution Y) (K : Set Y), IsCompact K ∧ OrbitalSupport G K Q ∧
      (∃ W : Submodule ℂ (Module.Dual ℂ (latticeInvariantTests L)), FiniteDimensional ℂ W ∧
        ∀ n, (dilateDistribution (t n ^ 2) Q).comp (latticeInvariantTests L).subtype ∈ W) ∧
      ∃ V ∈ 𝓝 (0 : Y), ∀ (φ : SchwartzBruhat Y) f, Function.support φ ⊆ V →
        InChart e φ f → Character.distribution μ (π.rep i) (π.adm i) f = Q (T φ)) →
    ∃ c c', (D.withCoefficients c c').AtOne μ π e T := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ _ μ _ _ _ _
    I π O _ D e b χ t U T L hU ht hD hg
  let := t2Space_of_finiteDimensional F Y
  let := locallyCompactSpace_of_finiteDimensional F Y
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let : TotallyDisconnectedSpace Y :=
    (finiteDimensionalCoordinates F Y).toHomeomorph.symm.totallyDisconnectedSpace
  obtain ⟨hc, hi, hN, hr, hl⟩ := hD
  have ht2 : Tendsto (fun n => (↑(t n ^ 2) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_pow_eq_pow_val, zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  have hex (i : I) : ∃ (a : O → ℂ) (c : D.K → ℂ) (V : Set Y), V ∈ 𝓝 (0 : Y) ∧
      ∀ (φ : SchwartzBruhat Y) f, Function.support φ ⊆ V → InChart e φ f →
        Character.distribution μ (π.rep i) (π.adm i) f =
          (∑ r, a r * D.regular r (T φ)) + ∑ j, c j * D.lower j (T φ) := by
    obtain ⟨Q, K, hk, hQ, ⟨W, hw, hw'⟩, V, hv, h⟩ := hg i
    let R (n : ℕ) := dilateDistribution (t n ^ 2) Q
    have hinv (n : ℕ) (g : G) : pushforward (Homeomorph.smul g) (R n) = R n :=
      (dilate_support hQ (t n ^ 2) (K' := Set.univ) (fun _ _ => Set.mem_univ _)).1 g
    obtain ⟨n, a, c, he⟩ := uniform D hN R hinv (offFiber hk hQ χ hc hi ht2)
      (latticeInvariantTests L) W hw'
    let s := t n ^ 2
    have hu : (fun x : Y => s⁻¹ • x) ⁻¹' U ∈ 𝓝 (0 : Y) := by
      apply (continuous_const_smul s⁻¹).continuousAt.preimage_mem_nhds
      simpa only [smul_zero] using hU
    refine ⟨fun r => a r * dilationRadius (t n) ^ D.dim,
      fun j => c j * dilationRadius (t n) ^ D.lowerDim j, _, inter_mem hv hu, ?_⟩
    intro φ f hφ hf
    rw [h φ f (fun _ hx => (hφ hx).1) hf]
    have h' := he _ (onLattice ψ hs hn dY s U φ (fun _ hx => (hφ hx).2))
    have hcancel : R n (scalarDilation s (T φ)) = Q (T φ) := by
      change Q (scalarDilation s⁻¹ (scalarDilation s (T φ))) = Q (T φ)
      congr 1
      ext x
      rw [scalarDilation_apply, scalarDilation_apply, inv_inv, inv_smul_smul]
    rw [← hcancel, h']
    unfold SquareHomogeneous at hr hl
    simp only [s, T, hr, hl, mul_assoc]
  choose a c V hv h using hex
  exact ⟨a, c, fun i => ⟨V i, hv i, h i⟩⟩

/-- Howe finiteness gives, for each character of the family, one
neighborhood of zero on which the local expansion holds for all chart tests. -/
theorem howeGerm : HoweGermStatement := by
  intro F _ _ _ _ ψ Y _ _ _ _ _ _ _ β hs hn dY G _ _ _ _ _ _ _ _ _ μ _ _ _ _
    I π O _ D e b χ t U T L hU ht hD hL hg
  apply howeGermOfFiniteRange ψ hs hn dY μ π D e χ t U hU ht hD
  intro i
  obtain ⟨Q, K, hk, hQ, h⟩ := hg i
  have ht2 : Tendsto (fun n => (↑(t n ^ 2) : F)) atTop (𝓝 0) := by
    simpa only [Units.val_pow_eq_pow_val, zero_pow (by decide : 2 ≠ 0)] using ht.pow 2
  exact ⟨Q, K, hk, hQ, bounded L hL hk hQ ht2, h⟩

end Langlands.Endoscopy.Tempered
