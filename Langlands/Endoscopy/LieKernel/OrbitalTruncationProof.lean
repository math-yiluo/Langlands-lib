import Langlands.Endoscopy.LieKernel.OrbitalTruncation
import Langlands.BruhatTits.Unipotent.CocharacterContraction
import Langlands.Endoscopy.LieKernel.OrbitalVariation
import Langlands.Endoscopy.LieKernel.CartanCompactnessProof
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.Endoscopy.LieKernel.FourierProof
import Langlands.Endoscopy.LieTrace.ColumnSpanProof
import Langlands.Endoscopy.LieTrace.ImageReductionProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Extension of orbital Fourier densities by group truncation -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrbitalTruncation
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis HarmonicAnalysis.UnitConjugation
open MeasureTheory Filter _root_.Topology MulAction QuotientIntegration
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

section Finite

variable {X : Type*} [TopologicalSpace X] {C : Set X} {x : X}

/-- Finitely many generators suffice to make the neighborhood uniform. -/
private theorem uniform_constant (hx : x ∈ C) (hC : C ∈ 𝓝 x)
    (A : Submodule ℂ (C → ℂ)) [FiniteDimensional ℂ A]
    (h : ∀ w ∈ A, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ C, w ⟨y, hy⟩ = w ⟨x, hx⟩) :
    ∀ᶠ y in 𝓝 x, ∃ hy : y ∈ C, ∀ w ∈ A, w ⟨y, hy⟩ = w ⟨x, hx⟩ := by
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional A).2 inferInstance
  have hmem : (s : Set (C → ℂ)) ⊆ A := by
    rw [← hs]
    exact Submodule.subset_span
  have hall : ∀ᶠ y in 𝓝 x, ∀ w ∈ s, ∀ hy : y ∈ C, w ⟨y, hy⟩ = w ⟨x, hx⟩ :=
    (eventually_all_finset s).2 fun w hw => h w (hmem hw)
  filter_upwards [hC, hall] with y hy hys
  refine ⟨hy, ?_⟩
  let L : (C → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj ⟨y, hy⟩ - LinearMap.proj ⟨x, hx⟩
  have hle : A ≤ LinearMap.ker L := by
    rw [← hs, Submodule.span_le]
    exact fun w hw => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hys w hw hy))
  exact fun w hw => sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hw))

end Finite

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ)

private theorem locally_constant_J (hG : IsConnectedReductive G)
    (hcoh : CoherentMeasures G P.dg P.measures) {x : Space G} (hx : Regular G x)
    (φ : SchwartzBruhat (Space G)) : ∀ᶠ y in 𝓝 x, P.J y φ = P.J x φ := by
  refine P.J_eventually CartanCompact.compactnessLemma hG hcoh φ hx
    (RegularCartan.torus_eq_of_regular hx) ?_ ?_
  · exact (RegularLocal.eventually_regular hG x hx).mono fun _ h => ⟨h.1, h.2.1⟩
  · intro U hU
    filter_upwards [RegularLocal.eventually_conj_cartan hG x hx.1 U hU]
      with y ⟨g, v, hv, hvU, hgv⟩
    exact ⟨g, ⟨v, hv⟩, hvU, hgv⟩

/-- A fixed compact support before Fourier transform allows one common averaging
neighborhood for the entire family of transformed tests. -/
private theorem uniform_J (hh : LieTrace.OrbitalHoweStatement.{u}) (hG : IsConnectedReductive G)
    (hcoh : CoherentMeasures G P.dg P.measures) {x : Space G} (hx : Regular G x)
    {B : Set (Space G)} (hB : IsCompact B) :
    ∀ᶠ y in 𝓝 x, ∀ f : SchwartzBruhat (Space G), Function.support f.val ⊆ B →
      P.J y (P.hat f) = P.J x (P.hat f) := by
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  obtain ⟨C, hCc, hCx⟩ := exists_compact_mem_nhds x
  have hxc := mem_of_mem_nhds hCx
  have hb : LieTrace.BoundedOrbits G C :=
    ⟨C, hCc, fun y hy => ⟨1, by rwa [one_smul]⟩⟩
  let Q := fun y : C => LieTrace.ImageReduction.row P (P.converges hG) y.val
  have hq := hh G P hG (P.converges hG) C hb Q (fun _ _ => rfl)
  let A := (SchwartzBruhat.supportedIn B).map ((LinearMap.pi Q).comp P.hat)
  have : FiniteDimensional ℂ A := LieTrace.ColumnSpan.finite_image
    (LieTrace.ImageReduction.common P FourierProof.testFourier) hq hB
  have h : ∀ w ∈ A, ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ C, w ⟨y, hy⟩ = w ⟨x, hxc⟩ := by
    rintro _ ⟨f, _, rfl⟩
    filter_upwards [locally_constant_J P hG hcoh hx (P.hat f)] with y hy
    exact fun _ => hy
  filter_upwards [uniform_constant hxc hCx A h] with y ⟨hy, hyA⟩
  intro f hf
  exact hyA _ ⟨f, SchwartzBruhat.mem_supportedIn.mpr (fun _ h => hf h), rfl⟩

/-- The scaled Fourier supports are bounded because the tests have periods on
the scale of the cutoff. -/
private theorem scaled_support (f : SchwartzBruhat (Space G)) {a : F}
    (ha : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0))
    {E : ℕ → Set (Space G)} (he : ∀ n, IsClopen (E n)) {M : Set (Space G)} (hM : M ∈ 𝓝 0)
    (hper : ∀ n z, ∀ v ∈ M, z + a ^ n • v ∈ E n ↔ z ∈ E n) :
    ∃ B : Set (Space G), IsCompact B ∧ ∀ n y,
      (P.hat (SchwartzBruhat.cutoff (he n) f)).val y ≠ 0 → a ^ n • y ∈ B := by
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  have := (FourierProof.testFourier G ψ P).1
  have ht : ∀ᶠ v in 𝓝 (0 : Space G), ∀ r ∈ insert 0 (Set.range (fun n : ℕ => a ^ n)),
      ∀ z, f.val (z + r • v) = f.val z := by
    refine ha.isCompact_insert_range.eventually_forall_of_forall_eventually fun r _ => ?_
    have h : Tendsto (fun p : Space G × F => p.2 • p.1) (𝓝 (0, r)) (𝓝 0) :=
      (continuous_snd.smul continuous_fst : Continuous fun p : Space G × F => p.2 • p.1).tendsto'
        _ _ (smul_zero r)
    exact h.eventually (eventually_add_eq f.locallyConstant f.hasCompactSupport)
  have hd := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  obtain ⟨B, hB, hmem⟩ := hd.big _ (inter_mem hM ht)
  refine ⟨B, hB, fun n y hy => hmem _ ?_⟩
  rintro v ⟨hv, hv'⟩
  let φ := SchwartzBruhat.cutoff (he n) f
  let e := pairingCharacter ψ P.pairing.form
  have hφ (z : Space G) : φ.val (z + a ^ n • v) = φ.val z := by
    change (E n).indicator f.val _ = (E n).indicator f.val _
    have hfv : f.val (z + a ^ n • v) = f.val z := hv' _ (Set.mem_insert_of_mem _ (Set.mem_range_self n)) z
    by_cases hz : z ∈ E n
    · rw [Set.indicator_of_mem ((hper n z v hv).mpr hz), Set.indicator_of_mem hz, hfv]
    · rw [Set.indicator_of_notMem (mt (hper n z v hv).mp hz), Set.indicator_of_notMem hz]
  have hfe : e (a ^ n • v) y * (P.hat φ).val y = (P.hat φ).val y := by
    rw [(FourierProof.testFourier G ψ P).2.1, ← integral_const_mul]
    change (∫ z, e (a ^ n • v) y * (e z y * φ.val z) ∂P.dx) = ∫ z, e z y * φ.val z ∂P.dx
    calc
      _ = ∫ z, e (z + a ^ n • v) y * φ.val (z + a ^ n • v) ∂P.dx := by
        apply integral_congr_ae
        filter_upwards with z
        rw [hφ, show e (z + a ^ n • v) y = e z y * e (a ^ n • v) y from hd.map_add_left _ _ _]
        ring
      _ = _ := integral_add_right_eq_self (fun z => e z y * φ.val z) _
  have heq : e (a ^ n • v) y = 1 := mul_right_cancel₀ hy (hfe.trans (one_mul _).symm)
  change ψ.complex (P.pairing.form v (a ^ n • y)) = 1
  change ψ.complex (P.pairing.form (a ^ n • v) y) = 1 at heq
  rw [LinearMap.map_smul₂] at heq
  rw [LinearMap.map_smul]
  exact heq

section Integral

private theorem swap_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y] [SecondCountableTopology X] [SecondCountableTopology Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (μ₀ : Measure X) (ν : Measure Y) [IsFiniteMeasureOnCompacts μ₀] [IsFiniteMeasureOnCompacts ν]
    [SigmaFinite μ₀] [SigmaFinite ν] {U : Set X} {V : Set Y} (hU : IsCompact U) (hV : IsCompact V)
    (f : X → Y → ℂ) (hf : Continuous (Function.uncurry f)) :
    (∫ x in U, ∫ y in V, f x y ∂ν ∂μ₀) = ∫ y in V, ∫ x in U, f x y ∂μ₀ ∂ν := by
  apply integral_integral_swap
  rw [Measure.prod_restrict]
  exact hf.continuousOn.integrableOn_compact (hU.prod hV)

/-- Transfer the Fourier transform from the test to the averaging neighborhood.
The adjoint inverse on the Fourier variable becomes a direct action on the test variable. -/
private theorem transpose (f : SchwartzBruhat (Space G)) (g : rationalPoints G)
    {U : Set (Space G)} (hu : IsClopen U) (hc : IsCompact U) :
    (∫ y in U, (P.hat f).val (g⁻¹ • y) ∂P.dx) =
      ∫ z, (P.hat (Hecke.TestFunction.characteristic hu hc)).val (g • z) * f.val z ∂P.dx := by
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := (FourierProof.testFourier G ψ P).1
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  let e := pairingCharacter ψ P.pairing.form
  let H := fun y z : Space G => e (g • z) y * f.val z
  have hd := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  have hcH : Continuous (Function.uncurry H) := by
    have hpair : Continuous (fun p : Space G × Space G => (g • p.2, p.1)) :=
      (continuous_snd.const_smul g).prodMk continuous_fst
    exact (hd.isLocallyConstant.continuous.comp hpair).mul
      (f.locallyConstant.continuous.comp continuous_snd)
  have hy (y : Space G) : (P.hat f).val (g⁻¹ • y) = ∫ z in tsupport f.val, H y z ∂P.dx := by
    rw [(FourierProof.testFourier G ψ P).2.1,
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => show H y z = 0 by simp [H, image_eq_zero_of_notMem_tsupport hz])]
    apply integral_congr_ae
    filter_upwards with z
    have h := P.pairing.invariant g z (g⁻¹ • y)
    rw [smul_inv_smul] at h
    rw [← h]
    rfl
  simp_rw [hy]
  have hz₀ : ∀ z, z ∉ tsupport f.val → (∫ y in U, H y z ∂P.dx) = 0 := by
    intro z hz
    simp [H, image_eq_zero_of_notMem_tsupport hz]
  rw [swap_compact P.dx P.dx hc f.hasCompactSupport.isCompact H hcH,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz₀]
  apply integral_congr_ae
  filter_upwards with z
  rw [(FourierProof.testFourier G ψ P).2.1]
  change (∫ y in U, e (g • z) y * f.val z ∂P.dx) =
    (∫ y, e y (g • z) * U.indicator (fun _ => (1 : ℂ)) y ∂P.dx) * f.val z
  rw [integral_mul_const, ← integral_indicator hu.isOpen.measurableSet]
  apply congrArg (· * f.val z)
  apply integral_congr_ae
  filter_upwards with y
  have he : e (g • z) y = e y (g • z) := hd.symm _ _
  by_cases hy' : y ∈ U <;> simp [hy', he]

/-- The only relevant region is the overlap of two fixed compact sets with the cutoff. -/
private theorem overlap_bound (f : SchwartzBruhat (Space G)) {E : Set (Space G)} (he : IsClopen E)
    (g : rationalPoints G) {U : Set (Space G)} (hu : IsClopen U) (hc : IsCompact U)
    {B : Set (Space G)} (hB : IsCompact B) (hf : tsupport f.val ⊆ B)
    (ht : tsupport (P.hat (Hecke.TestFunction.characteristic hu hc)).val ⊆ B)
    {b c : ℝ} (hbf : ∀ z ∈ B, ‖f.val z‖ ≤ b)
    (hct : ∀ z ∈ B, ‖(P.hat (Hecke.TestFunction.characteristic hu hc)).val z‖ ≤ c) :
    ‖∫ y in U, (P.hat (SchwartzBruhat.cutoff he f)).val (g⁻¹ • y) ∂P.dx‖ ≤
      c * b * P.dx.real {z | z ∈ B ∧ z ∈ E ∧ g • z ∈ B} := by
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have := (FourierProof.testFourier G ψ P).1
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  let T := P.hat (Hecke.TestFunction.characteristic hu hc)
  let L := {z | z ∈ B ∧ z ∈ E ∧ g • z ∈ B}
  have hL : IsCompact L := hB.inter_right (he.isClosed.inter
    (hB.isClosed.preimage (continuous_id.const_smul g)))
  have h0 : ∀ z, z ∉ L → T.val (g • z) * (SchwartzBruhat.cutoff he f).val z = 0 := by
    intro z hz
    change T.val (g • z) * E.indicator f.val z = 0
    by_cases h : z ∈ E
    · rw [Set.indicator_of_mem h]
      by_cases hz' : z ∈ B
      · exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport
          (fun hm => hz ⟨hz', h, ht hm⟩)) _
      · exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (mt (@hf z) hz'))
    · rw [Set.indicator_of_notMem h, mul_zero]
  rw [transpose P _ g hu hc, ← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  refine norm_setIntegral_le_of_norm_le_const hL.measure_lt_top ?_
  rintro z ⟨hz, hzE, hz'⟩
  change ‖T.val (g • z) * E.indicator f.val z‖ ≤ _
  rw [Set.indicator_of_mem hzE, norm_mul]
  exact mul_le_mul (hct _ hz') (hbf _ hz) (norm_nonneg _) ((norm_nonneg _).trans (hct _ hz'))

open scoped Pointwise in
/-- One estimate per double coset, without needing the covering to be disjoint. -/
private theorem cover_bound {Γ : Type*} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    [T2Space Γ] [MeasurableSpace Γ] [BorelSpace Γ] (μ₀ : Measure Γ) [μ₀.IsHaarMeasure]
    (K : Subgroup Γ) (hk : IsCompact (K : Set Γ)) (ho : IsOpen (K : Set Γ))
    {D : Set Γ} (hd : IsOpen D) (s : Finset Γ) (f : Γ → ℂ) {A : ℝ} (ha : 0 ≤ A)
    (hf : ∀ g ∈ D, f g ≠ 0 → ∃ r ∈ s, g ∈ DoubleCoset.doubleCoset r K K)
    (hb : ∀ g, μ₀.real (DoubleCoset.doubleCoset g K K) * ‖f g‖ ≤ A) :
    ‖∫ g in D, f g ∂μ₀‖ ≤ s.card * A := by
  classical
  let L := fun r : Γ => DoubleCoset.doubleCoset r K K
  have hc (r) : IsCompact (L r) := (hk.mul isCompact_singleton).mul hk
  have hp (r) : 0 < μ₀.real (L r) := by
    have hL : IsOpen (L r) := ho.mul_left
    exact ENNReal.toReal_pos (hL.measure_pos μ₀ ⟨r, DoubleCoset.mem_doubleCoset_self K K r⟩).ne'
      (hc r).measure_lt_top.ne
  let F := fun r => (L r).indicator (fun _ => A / μ₀.real (L r))
  have hi (r) : Integrable (F r) μ₀ :=
    (integrableOn_const (hc r).measure_lt_top.ne).integrable_indicator (hc r).measurableSet
  have hn (r g) : 0 ≤ F r g := Set.indicator_nonneg (fun _ _ => div_nonneg ha (hp r).le) _
  rw [← integral_indicator hd.measurableSet]
  calc
    _ ≤ ∫ g, ∑ r ∈ s, F r g ∂μ₀ := by
      refine norm_integral_le_of_norm_le (integrable_finsetSum _ fun r _ => hi r) ?_
      filter_upwards with g
      by_cases h : D.indicator f g = 0
      · rw [h, norm_zero]
        exact Finset.sum_nonneg fun r _ => hn r g
      have hg := Set.mem_of_indicator_ne_zero h
      rw [Set.indicator_of_mem hg] at h ⊢
      obtain ⟨r, hr, hgr⟩ := hf g hg h
      refine le_trans ?_ (Finset.single_le_sum (f := fun r => F r g) (fun r _ => hn r g) hr)
      rw [show F r g = A / μ₀.real (L r) from Set.indicator_of_mem hgr _, le_div_iff₀ (hp r),
        mul_comm, show L r = L g from (DoubleCoset.doubleCoset_eq_of_mem hgr).symm]
      exact hb g
    _ = _ := by
      rw [integral_finsetSum _ fun r _ => hi r]
      have he (r) : ∫ g, F r g ∂μ₀ = A := by
        unfold F
        rw [integral_indicator_const _ (hc r).measurableSet, smul_eq_mul,
          mul_div_cancel₀ _ (hp r).ne']
      simp [he]

end Integral

section Truncation

/-- A single compact set of quotient representatives suffices for any fixed test
in the whole averaging neighborhood. On this set only the torus mass matters. -/
private theorem fiber_bound (hG : IsConnectedReductive G)
    (hcoh : CoherentMeasures G P.dg P.measures) {x v : Space G} (hx : Regular G x)
    (hv : Regular G v) (ht : torus G x = torus G v)
    (hδ : lieDiscriminantFactor F v = lieDiscriminantFactor F x)
    (φ : SchwartzBruhat (Space G)) {N : ℝ} (hn : ∀ z, ‖φ.val z‖ ≤ N)
    {C : Set (rationalPoints G)} (hc : IsCompact C) {b : rationalPoints G} (hb : b ∈ C)
    (hrep : ∀ g : rationalPoints G, φ.val (g⁻¹ • v) ≠ 0 →
      leftQuotientMap (torus G x) g ∈ leftQuotientMap (torus G x) '' C)
    {D : Set (rationalPoints G)} (hd : IsCompact D) (hdo : IsOpen D)
    {m ε : ℝ} (hm : 0 < m) (hε : 0 < ε)
    (hw : ∀ b ∈ C, ∀ c ∈ C,
      |(P.measures x hx).dh.real {t | b * t.val * c ∈ D} - m| ≤ ε * m) :
    ‖(lieDiscriminantFactor F x : ℂ) * (∫ g in D, φ.val (g⁻¹ • (b • v)) ∂P.dg.val) -
        (m : ℂ) * P.J (b • v) φ‖ ≤
      ε * m * (‖(lieDiscriminantFactor F x : ℂ)‖ * N *
        (P.measures x hx).ν.real (leftQuotientMap (torus G x) '' C)) := by
  have := P.dg.prop
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  let T := torus G x
  let μ₀ := P.measures x hx
  let W := leftQuotientMap T '' C
  let R := orbitQuotientCongr ht
  let O := fun q : LeftQuotient T =>
    ActionOrbital.orbitFunction (rationalPoints G) v φ.val (R q)
  let H := D.indicator (fun g : rationalPoints G => φ.val (g⁻¹ • (b • v)))
  let L := fun g => H (b * g)
  let Q := quotientAverage T μ₀.dh L
  have hW : IsCompact W := hc.image (leftQuotient_isOpenQuotientMap T).continuous
  have := μ₀.compat.regular
  have hL : Continuous L := by
    have hcl : IsClopen D := ⟨hd.isClosed, hdo⟩
    exact (hcl.continuous_indicator (φ.locallyConstant.continuous.comp
      (continuous_inv.smul continuous_const))).comp (continuous_const.mul continuous_id)
  have hsL : HasCompactSupport L := by
    have hsH : HasCompactSupport H :=
      HasCompactSupport.of_support_subset_isCompact hd Set.support_indicator_subset
    exact hsH.comp_homeomorph (Homeomorph.mulLeft b)
  have hQ : (∫ g in D, φ.val (g⁻¹ • (b • v)) ∂P.dg.val) = ∫ q, Q q ∂μ₀.ν := by
    rw [← integral_indicator hdo.measurableSet]
    exact (integral_mul_left_eq_self («μ» := P.dg.val) H b).symm.trans
      (μ₀.compat.integral_formula L hL hsL).symm
  have hO : P.J (b • v) φ = (lieDiscriminantFactor F x : ℂ) * ∫ q, O q ∂μ₀.ν := by
    rw [P.J_smul hcoh, Kernel.J, dite_eq_left hv, hδ, P.measures_congr_ν hcoh hx hv ht,
      ActionOrbital.orbitalIntegral,
      show (orbitQuotientCongr ht : _ → _) = R.toMeasurableEquiv from rfl,
      integral_map_equiv]
    rfl
  have hi : Integrable O μ₀.ν := by
    have h := P.converges hG v hv φ
    rw [P.measures_congr_ν hcoh hx hv ht] at h
    exact (integrable_map_equiv R.toMeasurableEquiv _).1 h
  let S := fun c : rationalPoints G => {t : T | b * t.val * c ∈ D}
  have hval (c : rationalPoints G) : Q (leftQuotientMap T c) =
      (μ₀.dh.real (S c) : ℂ) * φ.val (c⁻¹ • v) := by
    have hS : MeasurableSet (S c) := hdo.measurableSet.preimage
      ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable
    have hfun : (fun t : T => L (t.val * c)) = (S c).indicator (fun _ => φ.val (c⁻¹ • v)) := by
      funext t
      have ht' : t.val ∈ torus G v := by
        rw [← ht]
        exact t.property
      have ht'' : t.val⁻¹ • v = v := mem_stabilizer_iff.mp ((torus G v).inv_mem ht')
      have heq : (b * (t.val * c))⁻¹ • (b • v) = c⁻¹ • v := by
        rw [mul_inv_rev, mul_smul, inv_smul_smul, mul_inv_rev, mul_smul, ht'']
      change D.indicator _ (b * (t.val * c)) = _
      have htS : t ∈ S c ↔ b * (t.val * c) ∈ D := by simp [S, mul_assoc]
      by_cases h : t ∈ S c
      · rw [Set.indicator_of_mem (htS.mp h), Set.indicator_of_mem h, heq]
      · rw [Set.indicator_of_notMem (mt htS.mpr h), Set.indicator_of_notMem h]
    change (∫ t : T, L (t.val * c) ∂μ₀.dh) = _
    rw [hfun, integral_indicator_const _ hS, Complex.real_smul]
  have hz : ∀ q, q ∉ W → Q q - (m : ℂ) * O q = 0 := by
    intro q
    induction q using Quotient.inductionOn with
    | h c =>
      intro hq
      have hz : φ.val (c⁻¹ • v) = 0 := Classical.byContradiction fun hn => hq (hrep c hn)
      change Q (leftQuotientMap T c) - (m : ℂ) * φ.val (c⁻¹ • v) = 0
      rw [hval, hz, mul_zero, mul_zero, sub_zero]
  have hbound : ‖∫ q, Q q - (m : ℂ) * O q ∂μ₀.ν‖ ≤ ε * m * N * μ₀.ν.real W := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine norm_setIntegral_le_of_norm_le_const hW.measure_lt_top ?_
    rintro _ ⟨c, hc', rfl⟩
    change ‖Q (leftQuotientMap T c) - (m : ℂ) * φ.val (c⁻¹ • v)‖ ≤ _
    rw [hval, ← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hw b hb c hc') (hn _) (norm_nonneg _) (by positivity)
  rw [hQ, hO, mul_left_comm (m : ℂ), ← mul_sub, ← integral_const_mul,
    ← integral_sub (μ₀.compat.averaging_integrable L hL hsL) (hi.const_mul _), norm_mul]
  exact (mul_le_mul_of_nonneg_left hbound (norm_nonneg _)).trans_eq (by dsimp [W, T, μ₀]; ring)

/-- A fixed neighborhood admits a uniform comparison after the torus cutoff
has been adjusted to the support of the test. -/
private theorem nearby (hG : IsConnectedReductive G) (hcoh : CoherentMeasures G P.dg P.measures)
    {x : Space G} (hx : Regular G x) :
    ∃ V ∈ 𝓝 x, ∀ φ : SchwartzBruhat (Space G),
      ∃ (C : Set (rationalPoints G)) (R : ℝ), IsCompact C ∧
      ∀ D : Set (rationalPoints G), IsCompact D → IsOpen D → ∀ m ε : ℝ, 0 < m → 0 < ε →
        (∀ b ∈ C, ∀ c ∈ C,
          |(P.measures x hx).dh.real {t | b * t.val * c ∈ D} - m| ≤ ε * m) →
        ∀ y ∈ V, ‖(lieDiscriminantFactor F x : ℂ) * (∫ g in D, φ.val (g⁻¹ • y) ∂P.dg.val) -
          (m : ℂ) * P.J y φ‖ ≤ ε * m * R := by
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  obtain ⟨U, hU, hcomp⟩ := CartanCompact.compactnessLemma G hG x hx
  obtain ⟨M, hM, hgood⟩ := RegularLocal.exists_good_nhds hG x hx
  obtain ⟨B, hB, hBx⟩ := exists_compact_mem_nhds x
  obtain ⟨C₀, hc₀, hb₀⟩ := hcomp B hB
  have he := RegularLocal.eventually_conj_cartan hG x hx.1 _ (inter_mem hU hM)
  refine ⟨_, inter_mem hBx he, fun φ => ?_⟩
  obtain ⟨C₁, hc₁, hb₁⟩ := hcomp (tsupport φ.val) φ.hasCompactSupport.isCompact
  let C := C₀ ∪ (fun c => c⁻¹) '' C₁
  have hc : IsCompact C := hc₀.union (hc₁.image continuous_inv)
  obtain ⟨N, hN⟩ := φ.hasCompactSupport.isCompact.exists_bound_of_continuousOn
    φ.locallyConstant.continuous.continuousOn
  have hn : ∀ z, ‖φ.val z‖ ≤ max N 0 := by
    intro z
    by_cases hz : z ∈ tsupport φ.val
    · exact (hN z hz).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
      exact le_max_right _ _
  refine ⟨C, ‖(lieDiscriminantFactor F x : ℂ)‖ * max N 0 *
    (P.measures x hx).ν.real (leftQuotientMap (torus G x) '' C), hc, ?_⟩
  rintro D hd hdo m ε hm hε hw _ ⟨hy, g, v, hv, ⟨hvU, hvM⟩, rfl⟩
  obtain ⟨hvr, ht, hδ⟩ := hgood v hv hvM
  obtain ⟨b, hb, t, ht', rfl⟩ := hb₀ ⟨v, hv⟩ g hvU hy
  have htv : t • v = v := mem_stabilizer_iff.mp (show t ∈ torus G v by rwa [ht])
  rw [mul_smul, htv]
  refine fiber_bound P hG hcoh hx hvr ht.symm hδ φ hn hc (Or.inl hb) ?_ hd hdo hm hε hw
  intro a ha
  obtain ⟨c, hc', t, ht', heq⟩ := hb₁ ⟨v, hv⟩ a⁻¹ hvU (subset_tsupport φ.val ha)
  refine ⟨c⁻¹, Or.inr ⟨c, hc', rfl⟩, ?_⟩
  symm
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  change c⁻¹ * a⁻¹ ∈ torus G x
  rwa [heq, inv_mul_cancel_left]

end Truncation

section Averaging

/-- Integrate a pointwise approximation over the averaging neighborhood and
cancel the common centralizer mass. -/
private theorem compare (φ : SchwartzBruhat (Space G))
    {U : Set (Space G)} (hU : IsCompact U) {D : Set (rationalPoints G)} (hD : IsCompact D)
    (δ J : ℂ) {m ε R A : ℝ} (hm : 0 < m)
    (herr : ∀ y ∈ U, ‖δ * (∫ g in D, φ.val (g⁻¹ • y) ∂P.dg.val) - (m : ℂ) * J‖ ≤ ε * m * R)
    (hbd : ‖∫ g in D, ∫ y in U, φ.val (g⁻¹ • y) ∂P.dx ∂P.dg.val‖ ≤ A * m) :
    P.dx.real U * ‖J‖ ≤ ‖δ‖ * A + ε * R * P.dx.real U := by
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := (FourierProof.testFourier G ψ P).1
  have := P.dg.prop
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have := rationalPoint_secondCountableTopology F G
  let H := fun (y : Space G) (g : rationalPoints G) => φ.val (g⁻¹ • y)
  have hH : Continuous (Function.uncurry H) :=
    φ.locallyConstant.continuous.comp (continuous_snd.inv.smul continuous_fst)
  have hi : Integrable (Function.uncurry H) ((P.dx.restrict U).prod (P.dg.val.restrict D)) := by
    rw [Measure.prod_restrict]
    exact hH.continuousOn.integrableOn_compact (hU.prod hD)
  let Z := ∫ g in D, ∫ y in U, φ.val (g⁻¹ • y) ∂P.dx ∂P.dg.val
  have he : ‖δ * Z - (P.dx.real U : ℂ) * ((m : ℂ) * J)‖ ≤ ε * m * R * P.dx.real U := by
    have hb := norm_setIntegral_le_of_norm_le_const («μ» := P.dx) hU.measure_lt_top herr
    have hleft : Integrable (fun y => ∫ g in D, H y g ∂P.dg.val) (P.dx.restrict U) :=
      hi.integral_prod_left
    change ‖∫ y in U, δ * (∫ g in D, H y g ∂P.dg.val) - (m : ℂ) * J ∂P.dx‖ ≤ _ at hb
    rw [integral_sub (hleft.const_mul δ)
      (integrableOn_const hU.measure_lt_top.ne), integral_const_mul,
      setIntegral_const, Complex.real_smul, swap_compact P.dx P.dg.val hU hD H hH] at hb
    exact hb
  apply le_of_mul_le_mul_right _ hm
  have hdx : 0 ≤ P.dx.real U := measureReal_nonneg
  calc
    _ = ‖(P.dx.real U : ℂ) * ((m : ℂ) * J)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hm, abs_of_nonneg hdx]
      ring
    _ ≤ ‖δ * Z‖ + ‖δ * Z - (P.dx.real U : ℂ) * ((m : ℂ) * J)‖ := by
      simpa only [sub_sub_cancel] using norm_sub_le (δ * Z)
        (δ * Z - (P.dx.real U : ℂ) * ((m : ℂ) * J))
    _ ≤ ‖δ‖ * (A * m) + ε * m * R * P.dx.real U := by
      rw [norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) he
    _ = _ := by ring

private theorem poly_geometric {ρ : ℝ} (hp : 0 < ρ) (hl : ρ < 1) (d : ℕ) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) ^ d * ρ ^ n) atTop (𝓝 0) := by
  have h := ((tendsto_pow_const_mul_const_pow_of_lt_one d hp.le hl).comp
    (tendsto_add_atTop_nat 1)).div_const ρ
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc,
    mul_div_cancel_right₀ _ hp.ne', zero_div] at h
  exact h

/-- The cutoff contribution to the Fourier transform tends to zero. -/
private theorem vanish (ht : CartanTruncationStatement.{u}) (hh : LieTrace.OrbitalHoweStatement.{u})
    (hG : IsConnectedReductive G) (hcoh : CoherentMeasures G P.dg P.measures)
    {x : Space G} (hx : Regular G x) (f : SchwartzBruhat (Space G))
    {a : F} (ha : a ≠ 0) (hp : Tendsto (fun n : ℕ => a ^ n) atTop (𝓝 0))
    {E : ℕ → Set (Space G)} (he : ∀ n, IsClopen (E n)) {M : Set (Space G)} (hM : M ∈ 𝓝 0)
    (hper : ∀ n z, ∀ v ∈ M, z + a ^ n • v ∈ E n ↔ z ∈ E n)
    (hover : ∀ B : Set (Space G), IsCompact B → ∀ K : Subgroup (rationalPoints G),
      IsCompact (K : Set (rationalPoints G)) → IsOpen (K : Set (rationalPoints G)) →
      ∃ A ρ : ℝ, 0 < A ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) (g : rationalPoints G),
        P.dg.val.real (DoubleCoset.doubleCoset g K K) *
          P.dx.real {z | z ∈ B ∧ z ∈ E n ∧ g • z ∈ B} ≤ A * ρ ^ n) :
    Tendsto (fun n => P.J x (P.hat (SchwartzBruhat.cutoff (he n) f))) atTop (𝓝 0) := by
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have := (FourierProof.testFourier G ψ P).1
  have := P.dg.prop
  have : TotallyDisconnectedSpace F := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  have : TotallyDisconnectedSpace (Space G) :=
    (finiteDimensionalCoordinates F (Space G)).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨U₀, hu₀, htr⟩ := ht G hG x hx (P.measures x hx).dh (P.measures x hx).haar
  obtain ⟨V, hv, hnear⟩ := nearby P hG hcoh hx
  have hj := uniform_J P hh hG hcoh hx f.hasCompactSupport.isCompact
  obtain ⟨W, hw, hwsub, hwc⟩ := local_compact_nhds (inter_mem hu₀ (inter_mem hv hj))
  obtain ⟨U, hu, hxu, huw⟩ := exists_isClopen_mem_of_isOpen isOpen_interior
    (mem_interior_iff_mem_nhds.mpr hw)
  have hsub := (huw.trans interior_subset).trans hwsub
  have hc : IsCompact U := hwc.of_isClosed_subset hu.isClosed (huw.trans interior_subset)
  have hvol : 0 < P.dx.real U := ENNReal.toReal_pos
    (hu.isOpen.measure_pos P.dx ⟨x, hxu⟩).ne' hc.measure_lt_top.ne
  obtain ⟨B, hb, hs⟩ := scaled_support P f hp he hM hper
  obtain ⟨K, A, d, hk, hko, ha', hcut⟩ := htr a ha hp B hb
  let T := P.hat (Hecke.TestFunction.characteristic hu hc)
  let L := tsupport f.val ∪ tsupport T.val
  have hl : IsCompact L := f.hasCompactSupport.isCompact.union T.hasCompactSupport.isCompact
  obtain ⟨N, hN⟩ := hl.exists_bound_of_continuousOn f.locallyConstant.continuous.continuousOn
  obtain ⟨N', hN'⟩ := hl.exists_bound_of_continuousOn T.locallyConstant.continuous.continuousOn
  let Z := max N' 0 * max N 0
  have hz : 0 ≤ Z := mul_nonneg (le_max_right _ _) (le_max_right _ _)
  obtain ⟨A', ρ, ha'', hρ, hρ', hdec⟩ := hover L hl K hk hko
  let δ := (lieDiscriminantFactor F x : ℂ)
  let φ := fun n => P.hat (SchwartzBruhat.cutoff (he n) f)
  let r := fun n : ℕ => A * ((n : ℝ) + 1) ^ d * (Z * (A' * ρ ^ n))
  have hmain (n : ℕ) : P.dx.real U * ‖P.J x (φ n)‖ ≤ ‖δ‖ * r n := by
    obtain ⟨C, R, hC, herr⟩ := hnear (φ n)
    have hlim : Tendsto (fun ε : ℝ => ‖δ‖ * r n + ε * R * P.dx.real U) (𝓝[>] 0)
        (𝓝 (‖δ‖ * r n)) := by
      have hε : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := ‖δ‖ * r n)).add
        ((hε.mul_const R).mul_const (P.dx.real U))
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin] with ε hε
    obtain ⟨D, m, s, hd, hdo, hm, hwgt, hcard, hcover⟩ := hcut n C hC ε hε
    refine compare P (φ n) hc hd δ (P.J x (φ n)) hm ?_ ?_
    · intro y hy
      have hsy : Function.support (SchwartzBruhat.cutoff (he n) f).val ⊆ tsupport f.val := by
        intro z hz'
        apply subset_tsupport
        exact fun h0 => hz' (by change (E n).indicator f.val z = 0; simp [Set.indicator, h0])
      have hjy : P.J y (φ n) = P.J x (φ n) := (hsub hy).2.2 _ hsy
      rw [← hjy]
      exact herr D hd hdo m ε hm hε hwgt y (hsub hy).2.1
    · let I := fun g : rationalPoints G => ∫ y in U, (φ n).val (g⁻¹ • y) ∂P.dx
      have hpos : 0 ≤ Z * (A' * ρ ^ n) := by positivity
      have hcov (g) (hg : g ∈ D) (hne : I g ≠ 0) : ∃ r ∈ s, g ∈ DoubleCoset.doubleCoset r K K := by
        apply hcover g hg
        by_contra! hnone
        apply hne
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro y hy
        exact Classical.byContradiction fun h => hnone y (hsub hy).1 (hs n _ h)
      have hbound (g : rationalPoints G) : P.dg.val.real (DoubleCoset.doubleCoset g K K) *
          ‖I g‖ ≤ Z * (A' * ρ ^ n) := by
        have h := overlap_bound P f (he n) g hu hc hl Set.subset_union_left Set.subset_union_right
          (fun z h => (hN z h).trans (le_max_left _ 0))
          (fun z h => (hN' z h).trans (le_max_left _ 0))
        refine (mul_le_mul_of_nonneg_left h measureReal_nonneg).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hdec n g) hz
      refine (cover_bound P.dg.val K hk hko hdo s I hpos hcov hbound).trans ?_
      exact (mul_le_mul_of_nonneg_right hcard hpos).trans_eq (by unfold r; ring)
  have hlim : Tendsto (fun n => ‖δ‖ * r n / P.dx.real U) atTop (𝓝 0) := by
    have h := ((poly_geometric hρ hρ' d).const_mul (‖δ‖ * A * Z * A')).div_const (P.dx.real U)
    rw [mul_zero, zero_div] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    dsimp [r]
    ring
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun n => norm_nonneg _) (fun n =>
    (le_div_iff₀ hvol).mpr (by rw [mul_comm]; exact hmain n)) hlim

end Averaging

/-- The singular cutoff gives a vanishing contribution, and its complement
is a test to which the regular-locus formula applies. -/
theorem reduction : OrbitalTruncationReductionStatement.{u} := by
  intro ht ho hh F _ _ _ _ _ G _ _ hG ψ P hcoh x hx θ hθ hreg f
  obtain ⟨a, ha⟩ := BruhatTits.DynamicUnipotentContainment.exists_unit_tendsto_pow_zero (F := F)
  obtain ⟨E, M, hM, he, hsing, hae, hper, hover⟩ :=
    ho G hG P.dg P.dx (FourierProof.testFourier G ψ P).1 a a.ne_zero ha
  let fₙ := fun n => SchwartzBruhat.cutoff (he n) f
  let r := fun n => f - fₙ n
  have hr (n) : Function.support (r n).val ⊆ {z | Regular G z} := by
    intro z hz
    by_contra hn
    have h : z ∈ E n := hsing n z hn
    apply hz
    change f.val z - (E n).indicator f.val z = 0
    rw [Set.indicator_of_mem h, sub_self]
  have hv := vanish P ht hh hG hcoh hx f a.ne_zero ha he hM hper hover
  have hJ : Tendsto (fun n => P.J x (P.hat (r n))) atTop (𝓝 (P.J x (P.hat f))) := by
    have h := (tendsto_const_nhds (x := P.J x (P.hat f))).sub hv
    rw [sub_zero] at h
    refine h.congr' (Eventually.of_forall fun n => ?_)
    let D := LieTrace.ImageReduction.row P (P.converges hG) x
    exact (map_sub (D.comp P.hat) f (fₙ n)).symm
  obtain ⟨_, _⟩ := space_t2_locallyCompact (G := G)
  have hi (φ : SchwartzBruhat (Space G)) : Integrable (fun z => φ.val z * θ z) P.dx :=
    hθ.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport
  have hI : Tendsto (fun n => ∫ z, (r n).val z * θ z ∂P.dx) atTop
      (𝓝 (∫ z, f.val z * θ z ∂P.dx)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖f.val z * θ z‖)
      (fun n => (hi (r n)).aestronglyMeasurable) (hi f).norm ?_ ?_
    · intro n
      filter_upwards with z
      change ‖(f.val z - (E n).indicator f.val z) * θ z‖ ≤ _
      by_cases hz : z ∈ E n <;> simp [hz]
      positivity
    · filter_upwards [hae] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz] with n hn
      change f.val z * θ z = (f.val z - (E n).indicator f.val z) * θ z
      rw [Set.indicator_of_notMem hn, sub_zero]
  exact tendsto_nhds_unique (hJ.congr' (Eventually.of_forall fun n => hreg (r n) (hr n))) hI

end Langlands.Endoscopy.LieKernel.OrbitalTruncation
