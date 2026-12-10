import Langlands.Covering.CentralCoverCompactKernelAverage
import Langlands.Covering.CentralCoverLeftIntegratedSlices
import Langlands.Covering.CentralCoverEnvelopingAction
import Langlands.Covering.CentralCoverTorusCommonDomainStatement
import Langlands.Global.AdelicEisensteinGrowthBound
import Langlands.Representation.Archimedean.CompactIsotypicProjection

/-! # Compact averages of smooth functions on a finite central covering

For a compact subgroup `B` of the covering group `E` and a continuous weight `a` on `B`,
the right average `x ↦ ∫ a(k) φ(x k) dk` of a smooth function `φ` is smooth, keeps every
finite level normalized by `B`, and is annihilated by every central ideal annihilating `φ`.
-/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

section LeftTranslate

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ}

/-- A slice of `φ` at `x e` is a slice of the left translate `φ(x ·)` at `e`. -/
theorem IsArchimedeanSlice.leftTranslate {x e : E} {h : InfiniteAdelicGroupPoints F G → ℂ}
    (hh : IsArchimedeanSlice π φ (x * e) h) :
    IsArchimedeanSlice π (fun y => φ (x * y)) e h := by
  filter_upwards [hh] with y hy z hz
  simpa only [mul_assoc] using hy z hz

/-- A slice of the left translate `φ(x ·)` at `e` is a slice of `φ` at `x e`. -/
theorem IsArchimedeanSlice.of_leftTranslate {x e : E} {h : InfiniteAdelicGroupPoints F G → ℂ}
    (hh : IsArchimedeanSlice π (fun y => φ (x * y)) e h) :
    IsArchimedeanSlice π φ (x * e) h := by
  filter_upwards [hh] with y hy z hz
  simpa only [mul_assoc] using hy z hz

/-- Left translation preserves smoothness on the covering, with the same finite level. -/
theorem IsSmoothFunction.leftTranslate (hφ : IsSmoothFunction π φ) (x : E) :
    IsSmoothFunction π (fun y => φ (x * y)) := by
  obtain ⟨L, hL, hFixed⟩ := hφ.2.2
  refine ⟨hφ.1.comp (continuous_const.mul continuous_id), fun e => ?_, L, hL, fun l hl e => ?_⟩
  · obtain ⟨h, hh⟩ := hφ.2.1 (x * e)
    exact ⟨h, hh.leftTranslate⟩
  · simp only [← mul_assoc]
    exact hFixed l hl _

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- Left translation preserves the central ideals annihilating a function. -/
theorem IsCenterFinite.leftTranslate (hZ : IsCenterFinite hsmooth hcalc π φ) (x : E) :
    IsCenterFinite hsmooth hcalc π (fun y => φ (x * y)) := by
  obtain ⟨J, hJ, hAnn⟩ := hZ
  exact ⟨J, hJ, fun z hz e h hh => hAnn z hz (x * e) h hh.of_leftTranslate⟩

end LeftTranslate

section Average

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
  (ν : Measure B) [IsFiniteMeasure ν]

/-- The compact right average of a continuous function is continuous. -/
theorem continuous_coverRightCompactKernelAverage (a : C(B, ℂ)) {φ : E → ℂ}
    (hφ : Continuous φ) : Continuous (coverRightCompactKernelAverage B ν a φ) := by
  let Ψ : C(E, C(B, ℂ)) := ContinuousMap.curry
    ⟨fun p : E × B => a p.2 * φ (p.1 * p.2),
      (a.continuous.comp continuous_snd).mul
        (hφ.comp (continuous_fst.mul (continuous_subtype_val.comp continuous_snd)))⟩
  let Λ : C(B, ℂ) →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun f => ∫ k, f k ∂ν
        map_add' := fun f g => integral_add
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        map_smul' := fun c f => integral_const_mul c _ }
      (ν.real univ) fun f => by
        change ‖∫ k, f k ∂ν‖ ≤ ν.real univ * ‖f‖
        calc
          ‖∫ k, f k ∂ν‖ ≤ ∫ _k, ‖f‖ ∂ν :=
            norm_integral_le_of_norm_le (integrable_const _)
              (Eventually.of_forall fun k => f.norm_coe_le_norm k)
          _ = ν.real univ * ‖f‖ := by rw [integral_const, smul_eq_mul]
  exact Λ.continuous.comp Ψ.continuous

omit [LocallyOfFiniteType G.X.hom] in
/-- Every finite level contains a finite level whose conjugates by the compact subgroup `B`
stay in the original level. -/
theorem exists_isFiniteLevelSubgroup_conj_le {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L) :
    ∃ L' : Subgroup E, IsFiniteLevelSubgroup π L' ∧
      ∀ k : B, ∀ l ∈ L', (k : E)⁻¹ * l * k ∈ L := by
  let L' := ⨅ k : B, L.comap (MulAut.conj (k : E)⁻¹).toMonoidHom
  have hmem (l : E) : l ∈ L' ↔ ∀ k : B, (k : E)⁻¹ * l * k ∈ L := by
    simp only [L', Subgroup.mem_iInf, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
      MulAut.conj_apply, inv_inv, mul_assoc]
  obtain ⟨W, hW, hWL⟩ := hL.2
  obtain ⟨U, hUW, hUo, hU1⟩ := mem_nhds_iff.mp hW
  let conjugate (x : B × E) := (x.1 : E)⁻¹ * x.2 * x.1
  have hconj : Continuous conjugate :=
    ((continuous_subtype_val.comp continuous_fst).inv.mul continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst)
  have hprod : (univ : Set B) ×ˢ ({1} : Set E) ⊆ conjugate ⁻¹' U := by
    rintro ⟨k, l⟩ ⟨-, hl⟩
    have h : l = 1 := hl
    simpa only [mem_preimage, conjugate, h, mul_one, inv_mul_cancel] using hU1
  obtain ⟨V, O, _, hOo, hV, hO, hVO⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton (hUo.preimage hconj) hprod
  refine ⟨L', ⟨?_, O, hOo.mem_nhds (hO (mem_singleton 1)), ?_⟩, ?_⟩
  · intro l hl
    exact hL.1 l (by simpa only [Subgroup.coe_one, inv_one, one_mul, mul_one] using (hmem l).1 hl 1)
  · intro l hl hlinf
    refine (hmem l).2 fun k => ?_
    have hCob : conjugate (k, l) ∈ U := hVO (show (k, l) ∈ V ×ˢ O from ⟨hV (mem_univ k), hl⟩)
    refine hWL _ (hUW hCob) ?_
    simp only [map_mul, map_inv, hlinf, mul_one, inv_mul_cancel]
  · exact fun k l hl => (hmem l).1 hl k

/-- The compact right average is right invariant under every subgroup whose conjugates by
`B` lie in a level of the averaged function. -/
theorem isRightInvariantUnder_coverRightCompactKernelAverage (a : C(B, ℂ)) {φ : E → ℂ}
    {L L' : Subgroup E} (hLφ : IsRightInvariantUnder L φ)
    (hconj : ∀ k : B, ∀ l ∈ L', (k : E)⁻¹ * l * k ∈ L) :
    IsRightInvariantUnder L' (coverRightCompactKernelAverage B ν a φ) := by
  intro l hl x
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  change a k * φ (x * l * k) = a k * φ (x * k)
  have heq : x * l * k = x * k * ((k : E)⁻¹ * l * k) := by group
  rw [heq, hLφ _ (hconj k l hl)]

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

include hπ in
/-- The slice of a compact right average at `e`, from the slices of the left translate
`φ(e ·)`, with the enveloping operators killing all its right translates killing it. -/
theorem exists_slice_coverRightCompactKernelAverage (a : C(B, ℂ)) {φ : E → ℂ}
    (hφ : IsSmoothFunction π φ) (e : E) :
    ∃ g : InfinitePlotSmoothFunctions F G,
      IsArchimedeanSlice π (coverRightCompactKernelAverage B ν a φ) e g.val ∧
      ∀ D : AdelicEnvelopingAlgebra F G hsmooth,
        (∀ k : B, coverEnvelopingValue hcalc ((hφ.leftTranslate e).rightTranslate hπ (k : E))
          D 1 = 0) →
        (plotSmoothEnvelopingAction F G hsmooth hcalc D g).val 1 = 0 := by
  let := hπ.t2Space
  obtain ⟨g, hg, hD⟩ := coverLeftIntegratedSlice hπ hsmooth hcalc ν
    ⟨Subtype.val, continuous_subtype_val⟩ a _ (hφ.leftTranslate e)
  refine ⟨g, IsArchimedeanSlice.of_eventually_apply_infinite (hg.mono fun y hy => ?_), hD⟩
  simpa only [coverRightCompactKernelAverage, ContinuousMap.coe_mk, mul_assoc] using hy

include hπ hsmooth hcalc in
/-- The compact right average of a smooth function is smooth. -/
theorem isSmoothFunction_coverRightCompactKernelAverage (a : C(B, ℂ)) {φ : E → ℂ}
    (hφ : IsSmoothFunction π φ) :
    IsSmoothFunction π (coverRightCompactKernelAverage B ν a φ) := by
  obtain ⟨L, hL, hLφ⟩ := hφ.2.2
  obtain ⟨L', hL', hconj⟩ := exists_isFiniteLevelSubgroup_conj_le B hL
  refine ⟨continuous_coverRightCompactKernelAverage B ν a hφ.1, fun e => ?_, L', hL',
    isRightInvariantUnder_coverRightCompactKernelAverage B ν a hLφ hconj⟩
  obtain ⟨g, hg, -⟩ := exists_slice_coverRightCompactKernelAverage hπ B ν hsmooth hcalc a hφ e
  exact ⟨g, hg⟩

include hπ in
/-- A central element killing every slice of a smooth function kills every slice of its
compact right average. -/
theorem coverRightCompactKernelAverage_center_slice (hG : IsConnectedReductive G)
    (a : C(B, ℂ)) {φ : E → ℂ} (hφ : IsSmoothFunction π φ)
    {z : AdelicEnvelopingCenter F G hsmooth}
    (hz : ∀ (e : E) (h : InfinitePlotSmoothFunctions F G), IsArchimedeanSlice π φ e h.val →
      (plotSmoothCenterAction F G hsmooth hcalc z h).val 1 = 0)
    (e : E) (h : InfinitePlotSmoothFunctions F G)
    (hh : IsArchimedeanSlice π (coverRightCompactKernelAverage B ν a φ) e h.val) :
    (plotSmoothCenterAction F G hsmooth hcalc z h).val 1 = 0 := by
  have hf := hφ.leftTranslate e
  obtain ⟨g, hgs, hD⟩ := exists_slice_coverRightCompactKernelAverage hπ B ν hsmooth hcalc a hφ e
  have hA := isSmoothFunction_coverRightCompactKernelAverage hπ B ν hsmooth hcalc a hφ
  change (plotSmoothEnvelopingAction F G hsmooth hcalc z.val h).val 1 = 0
  rw [← coverEnvelopingValue_of_slice hcalc hπ hA z.val hh,
    coverEnvelopingValue_of_slice hcalc hπ hA z.val hgs]
  refine hD z.val fun k => ?_
  rw [coverEnvelopingValue_rightTranslate_center hcalc hG hπ hf z (k : E) 1, one_mul]
  obtain ⟨h', hh'⟩ := hf.2.1 k
  rw [coverEnvelopingValue_of_slice hcalc hπ hf z.val hh']
  exact hz (e * k) h' hh'.of_leftTranslate

include hπ in
/-- Every central ideal annihilating a smooth function annihilates its compact right
average. -/
theorem isCenterFinite_coverRightCompactKernelAverage (hG : IsConnectedReductive G)
    (a : C(B, ℂ)) {φ : E → ℂ} (hφ : IsSmoothFunction π φ)
    (hZ : IsCenterFinite hsmooth hcalc π φ) :
    IsCenterFinite hsmooth hcalc π (coverRightCompactKernelAverage B ν a φ) := by
  obtain ⟨J, hJ, hAnn⟩ := hZ
  exact ⟨J, hJ, fun z hz =>
    coverRightCompactKernelAverage_center_slice hπ B ν hsmooth hcalc hG a hφ (hAnn z hz)⟩

/-- A left quasi-invariance `φ (x g) = c φ(g)` passes to compact right averages. -/
theorem coverRightCompactKernelAverage_mul_left (a : C(B, ℂ)) {φ : E → ℂ} {x : E} {c : ℂ}
    (h : ∀ g, φ (x * g) = c * φ g) (g : E) :
    coverRightCompactKernelAverage B ν a φ (x * g) =
      c * coverRightCompactKernelAverage B ν a φ g := by
  simp only [coverRightCompactKernelAverage, mul_assoc, h, mul_left_comm (a _) c,
    integral_const_mul]

/-- Left invariance passes to compact right averages. -/
theorem isLeftInvariantUnder_coverRightCompactKernelAverage (a : C(B, ℂ)) {φ : E → ℂ}
    {Γ : Subgroup E} (hΓ : IsLeftInvariantUnder Γ φ) :
    IsLeftInvariantUnder Γ (coverRightCompactKernelAverage B ν a φ) := fun x hx g => by
  simpa only [one_mul] using
    coverRightCompactKernelAverage_mul_left B ν a (c := 1) (fun g => by rw [one_mul, hΓ x hx g]) g

include hπ in
/-- Moderate growth passes to compact right averages. -/
theorem hasModerateGrowth_coverRightCompactKernelAverage {N : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (a : C(B, ℂ)) {φ : E → ℂ}
    (hφ : HasModerateGrowth rho π φ) :
    HasModerateGrowth rho π (coverRightCompactKernelAverage B ν a φ) := by
  have hbound : ∃ M : ℝ, 0 < M ∧ ∃ r : ℝ, ∀ e : E, ∀ k : B,
      ‖φ (e * k)‖ ≤ M * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ r := by
    obtain ⟨C, hC, r, hb⟩ := hφ
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have hmat (g : AdelicGroupPoints F G) : RepresentationGrowth.adelicMatrix F G rho g = 1 := by
        apply Units.ext
        ext i j
        exact Fin.elim0 i
      refine ⟨C, hC, r, fun e k => ?_⟩
      have h1 := hb (e * k)
      simp only [RepresentationGrowth.adelicSourceNorm, hmat] at h1 ⊢
      exact h1
    · have hpos (g : AdelicGroupPoints F G) :=
        RepresentationGrowth.adelicSourceNorm_pos F G rho hN g
      let Φ : AdelicGroupPoints F G → ℂ := fun g =>
        ((C * RepresentationGrowth.adelicSourceNorm F G rho g ^ r : ℝ) : ℂ)
      have hΦn (g : AdelicGroupPoints F G) :
          ‖Φ g‖ = C * RepresentationGrowth.adelicSourceNorm F G rho g ^ r := by
        rw [Complex.norm_real, Real.norm_of_nonneg
          (mul_nonneg hC.le (Real.rpow_nonneg (hpos g).le r))]
      have hΦ : HasModerateGrowthFunction F G rho Φ := ⟨C, hC, r, fun g => (hΦn g).le⟩
      obtain ⟨r', -, hK⟩ := RepresentationGrowth.HasModerateGrowthFunction.exists_compact_mul_le_height hΦ
      obtain ⟨M, hM, hMb⟩ := hK (π '' range (Subtype.val : B → E))
        ((isCompact_range continuous_subtype_val).image hπ.isCoveringMap.continuous)
      let δ : ℝ := (N : ℝ) ^ (∑ v : NumberField.InfinitePlace F, v.mult)
      have hδ : 0 < δ := pow_pos (Nat.cast_pos.mpr hN) _
      refine ⟨M * δ ^ r', mul_pos hM (Real.rpow_pos_of_pos hδ r'), r', fun e k => ?_⟩
      calc ‖φ (e * k)‖ ≤ C * RepresentationGrowth.adelicSourceNorm F G rho (π (e * k)) ^ r :=
            hb _
        _ = ‖Φ (π e * π k)‖ := by rw [hΦn, map_mul]
        _ ≤ M * RepresentationGrowth.adelicHeightAtLeastOne rho (π e) ^ r' :=
            hMb (π e) (π k) ⟨k, ⟨k, rfl⟩, rfl⟩
        _ = M * δ ^ r' * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ r' := by
            rw [RepresentationGrowth.adelicHeightAtLeastOne_eq hN,
              RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm,
              Real.mul_rpow hδ.le (hpos _).le, mul_assoc]
  obtain ⟨M, hM, r, hMr⟩ := hbound
  have hnn (e : E) : 0 ≤ M * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ r :=
    (norm_nonneg _).trans (by simpa only [OneMemClass.coe_one, mul_one] using hMr e 1)
  have hint : 0 ≤ ∫ k, ‖a k‖ ∂ν := integral_nonneg fun k => norm_nonneg _
  refine ⟨((∫ k, ‖a k‖ ∂ν) + 1) * M, mul_pos (by linarith) hM, r, fun e => ?_⟩
  calc ‖coverRightCompactKernelAverage B ν a φ e‖ ≤ ∫ k, ‖a k * φ (e * k)‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ k, ‖a k‖ * (M * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ r) ∂ν := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun k => norm_nonneg _)
          ((a.continuous.norm.mul continuous_const).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (Eventually.of_forall fun k => ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hMr e k) (norm_nonneg _)
    _ = (∫ k, ‖a k‖ ∂ν) * (M * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ r) :=
        integral_mul_const _ _
    _ ≤ ((∫ k, ‖a k‖ ∂ν) + 1) * (M * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ r) :=
        mul_le_mul_of_nonneg_right (by linarith) (hnn e)
    _ = ((∫ k, ‖a k‖ ∂ν) + 1) * M * RepresentationGrowth.adelicSourceNorm F G rho (π e) ^ r :=
        (mul_assoc _ _ _).symm

include hπ hsmooth hcalc in
/-- Compact right averaging carries the smooth sections of level `L` annihilated by a
central ideal `J` into those of level `L'` annihilated by `J`, when the conjugates of `L'`
by `B` lie in `L`. -/
theorem coverRightCompactKernelAverage_mem_coverSmoothSectionsAtLevel
    (hG : IsConnectedReductive G) {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (Γ L L' : Subgroup E) (J : Ideal (AdelicEnvelopingCenter F G hsmooth)) (a : C(B, ℂ))
    {φ : E → ℂ} (hφ : φ ∈ coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L J)
    (hLB : ∀ k : B, ∀ l ∈ L', (k : E)⁻¹ * l * k ∈ L) :
    coverRightCompactKernelAverage B ν a φ ∈
      coverSmoothSectionsAtLevel hsmooth hcalc rho π Γ L' J := by
  obtain ⟨⟨hΓ, hs, hZ, hM⟩, hR, hJ⟩ := hφ
  exact ⟨⟨isLeftInvariantUnder_coverRightCompactKernelAverage B ν a hΓ,
    isSmoothFunction_coverRightCompactKernelAverage hπ B ν hsmooth hcalc a hs,
    isCenterFinite_coverRightCompactKernelAverage hπ B ν hsmooth hcalc hG a hs hZ,
    hasModerateGrowth_coverRightCompactKernelAverage hπ B ν rho a hM⟩,
    isRightInvariantUnder_coverRightCompactKernelAverage B ν a hR hLB,
    fun z hz => coverRightCompactKernelAverage_center_slice hπ B ν hsmooth hcalc hG a hs (hJ z hz)⟩

end Average

section Torus

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left] {K : Subgroup (AdelicGroupPoints F G)}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

include hπ in
/-- Compact right averaging preserves the smooth torus sections. -/
theorem coverRightCompactKernelAverage_mem_coverSmoothTorusSections
    (hG : IsConnectedReductive G) {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (Γ : Subgroup E) (hK : IsIwasawaCompact p K) (H : Subgroup E) (χ : H →* ℂˣ)
    (B : Subgroup E) [CompactSpace B] [MeasurableSpace B] [BorelSpace B]
    (ν : Measure B) [IsFiniteMeasure ν] (a : C(B, ℂ)) {φ : E → ℂ}
    (hφ : φ ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ) :
    coverRightCompactKernelAverage B ν a φ ∈
      coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ := by
  obtain ⟨⟨hΓ, hs, hZ, hM⟩, hχ⟩ := hφ
  exact ⟨⟨isLeftInvariantUnder_coverRightCompactKernelAverage B ν a hΓ,
    isSmoothFunction_coverRightCompactKernelAverage hπ B ν hsmooth hcalc a hs,
    isCenterFinite_coverRightCompactKernelAverage hπ B ν hsmooth hcalc hG a hs hZ,
    hasModerateGrowth_coverRightCompactKernelAverage hπ B ν rho a hM⟩,
    fun h g => coverRightCompactKernelAverage_mul_left B ν a (hχ h) g⟩

/-- The left translates of an isotypic weight span a finite-dimensional space. -/
theorem finiteDimensional_span_isotypicWeight_translates {C : Type*} [Group C]
    [TopologicalSpace C] {n : ℕ} (τ : C →* Matrix (Fin n) (Fin n) ℂ) (hτc : Continuous τ) :
    FiniteDimensional ℂ (Submodule.span ℂ (range fun k : C => fun t =>
      Langlands.Archimedean.isotypicWeight τ hτc (k⁻¹ * t))) := by
  let v : Fin n × Fin n → C → ℂ := fun q t => star (τ t q.2 q.1)
  have : FiniteDimensional ℂ (Submodule.span ℂ (range v)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range v)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ :
    _ ≤ Submodule.span ℂ (range v))
  rintro _ ⟨k, rfl⟩
  refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
    ⟨fun q => (n : ℂ) * star (τ k⁻¹ q.1 q.2), ?_⟩
  funext t
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v,
    Langlands.Archimedean.isotypicWeight_apply, map_mul, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, star_sum, star_mul', Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

include hπ in
/-- The isotypic projection of a smooth torus section for an irreducible representation of
the preimage of the archimedean part of `K` is a compact-finite torus section. -/
theorem coverRightCompactKernelAverage_mem_coverCompactFiniteTorusSections
    (hG : IsConnectedReductive G) {N : ℕ} (rho : MatrixRepresentation G (Fin N))
    (Γ : Subgroup E) (hK : IsIwasawaCompact p K) (H : Subgroup E) (χ : H →* ℂˣ)
    [CompactSpace (infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom))]
    [MeasurableSpace (infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom))]
    [BorelSpace (infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom))]
    (ν : Measure (infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom)))
    [IsFiniteMeasure ν] [ν.IsMulLeftInvariant] {n : ℕ}
    (τ : infiniteSubgroupPreimage π (K.comap (ofInfinite F G).toMonoidHom) →*
      Matrix (Fin n) (Fin n) ℂ) (hτc : Continuous τ) {φ : E → ℂ}
    (hφ : φ ∈ coverSmoothTorusSections hsmooth hcalc rho π Γ hK H χ) :
    coverRightCompactKernelAverage _ ν (Langlands.Archimedean.isotypicWeight τ hτc) φ ∈
      coverCompactFiniteTorusSections hsmooth hcalc rho π Γ hK H χ :=
  ⟨coverRightCompactKernelAverage_mem_coverSmoothTorusSections hπ hsmooth hcalc hG rho Γ hK H χ
      _ ν _ hφ,
    InfiniteCompact.isInfiniteSubgroupFinite_coverRightCompactKernelAverage
      (K.comap (ofInfinite F G).toMonoidHom) ν _ ⟨φ, hφ.1.2.1.1⟩
      (finiteDimensional_span_isotypicWeight_translates τ hτc)⟩

end Torus

end Langlands.Covering.CentralCover
