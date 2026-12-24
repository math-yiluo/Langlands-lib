import Langlands.Covering.KazhdanPatterson.KPArchSmoothWeight
import Langlands.Covering.KazhdanPatterson.KPArchJointSplit
import Langlands.Covering.KazhdanPatterson.KPArchSplitWeyl

/-! # Simultaneous smooth weights and triangular matching -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open JacquetLanglands TraceFormula KTheory NumberField HarmonicAnalysis.Distribution
open _root_.MeasureTheory Function
open Global (ArchimedeanPlaceModel)
attribute [local instance] trivialCoefficientAction
open private inverseCharacter anti_of_kernel from Langlands.Covering.KazhdanPatterson.KPArchMatchingTest

variable {K : Type} [Field K] [NumberField K] {𝕜 : Type} [RCLike 𝕜]
  (P : ArchimedeanPlaceModel K 𝕜) {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty}
  {c : ℤ} (C : KPTraceCoverData hζ 2 c) (he : Even n)
local notation "w" => (Sum.inr P.place : NumberFieldPlace K)
local notation "E" => (C.datum.localCocycle w).Extension

variable {C he} in
/-- The radial substitution and local smooth weight in one matrix model. -/
def RadialModel (T : MatchingOperator P.place C he) : Prop :=
  letI := C.topology w
  (∀ g, T.point g = (modelIso P).symm (radialRep (n : ℝ)⁻¹ (modelIso P g))) ∧
    LocalSmoothWeight (fun y : E => modelIso P y.right) T.weight

variable {C he} in
/-- The radial formula and smooth weight in the coordinates of the given place. -/
def HasRadialModel {v : InfinitePlace K} (T : MatchingOperator v C he) : Prop :=
  (∀ hv : v.IsReal, RadialModel (.ofIsReal hv) T) ∧
    (∀ hv : v.IsComplex, RadialModel (.ofIsComplex hv) T)

variable {P C he} in
theorem RadialModel.hasRadialModel {T : MatchingOperator P.place C he} (h : RadialModel P T) :
    HasRadialModel T := by
  cases P with
  | ofIsReal hv => exact ⟨fun _ => h, fun hw => ((InfinitePlace.not_isReal_iff_isComplex.mpr hw) hv).elim⟩
  | ofIsComplex hv => exact ⟨fun hw => ((InfinitePlace.not_isReal_iff_isComplex.mpr hv) hw).elim, fun _ => h⟩

/-- Triangular matching retaining the central normalizations and the explicit
radial substitution with its locally smooth weight. -/
structure SmoothTriangleMatching where
  matching : TriangleMatching P C he
  center : MatchesCenter matching.op
  dilation : MatchesDilation P matching.op
  radial : RadialModel P matching.op

variable {P C he} in
/-- A continuous lift of each unitary conjugate of a powered triangle can be
chosen to give exactly the original triangular transfer on every test. -/
def TriangleMatching.HasUnitaryTriangles (D : TriangleMatching P C he) : Prop :=
  letI := C.topology w
  ∀ (a b : 𝕜ˣ) (k : Matrix.unitaryGroup (Fin 2) 𝕜), ∃ γ : 𝕜 → E,
    Continuous γ ∧
    (∀ z, modelIso P (γ z).right =
      (Unitary.toUnits k)⁻¹ * triangle (a ^ n) (b ^ n) z * Unitary.toUnits k) ∧
    ∀ f z, D.op.apply f (γ z) = D.op.apply f (D.lift a b z)

private theorem polar_unitary_triangle (a b : ℝˣ) (k : Matrix.unitaryGroup (Fin 2) ℝ) (z : ℝ) :
    (Unitary.toUnits k)⁻¹ * triangle (a ^ 2) (b ^ 2) z * Unitary.toUnits k ∈ polarDomain := by
  refine ⟨?_,?_⟩
  · simpa only [inv_inv] using
      (show 0 < ((Unitary.toUnits k)⁻¹ * triangle (a ^ 2) (b ^ 2) z *
        ((Unitary.toUnits k)⁻¹)⁻¹).val.det by
          rw [det_conj]
          exact (triangle_sq_mem_polarDomain a b z).1)
  · rw [realTrace_inv_conj, realTrace_triangle_sq (by rfl)]
    exact add_pos (lengthParam_pos _) (add_pos_of_nonneg_of_pos (gap_nonneg _) (by norm_num))

theorem exists_smoothTriangleMatching_unitary :
    ∃ D : SmoothTriangleMatching P C he, D.matching.HasUnitaryTriangles := by
  cases P with
  | @ofIsReal v hv =>
    have hn : n = 2 := (eq_one_or_eq_two_of_isReal hζ hv).resolve_left (by
      rintro rfl; exact (by decide : ¬ Even 1) he)
    subst n
    let := C.topology (.inr v)
    let := C.group (.inr v)
    let p := realProjection C hv
    have hp := realProjection_covering C hv
    have hk := realProjection_ker C hv
    let χ := inverseCharacter C p hk
    have hχ (k : p.ker) : ‖χ k‖ = 1 := by
      let := Fintype.ofFinite (rootsOfUnity 2 K)
      exact Analysis.norm_finiteCharacter C.ε.val⁻¹ k.val.left
    obtain ⟨σ⟩ := PolarSection.nonempty hp
    let e := realLinearIso hv
    let d := radialRep (𝕜 := ℝ) (2 : ℝ)⁻¹
    have hd : IsProperMap d := by simpa using isProperMap_radialRep (𝕜 := ℝ) zero_lt_two
    let B := fun _ : GeneralLinear 2 ℝ => (1 : ℂ)
    have hval (f : GeneralLinear 2 (placeCompletion K (.inr v)) → ℂ)
        (y : (C.datum.localCocycle (.inr v)).Extension) :
        σ.transfer χ B y * f (e.symm (d (p y))) = σ.transfer χ (f ∘ e.symm) y := by
      simp only [PolarSection.transfer, halfTransfer, B, d, Complex.real_smul, Function.comp_apply]
      split <;> simp [p, mul_assoc]
    refine ⟨⟨⟨⟨e.symm ∘ d ∘ e, e.symm.toHomeomorph.isProperMap.comp (hd.comp e.toHomeomorph.isProperMap),
      σ.transfer χ B, σ.continuous_transfer χ hp hχ continuous_const,
      anti_of_kernel C p hk _ (σ.transfer_mul χ B), ?_⟩,
      fun a b z => σ.lift (triangle (a ^ 2) (b ^ 2) z), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro f hf x hx
      have h := real_regular_match C hv x (kpTrace_ne_zero_of_regular_even he x hx) hx χ
        (f ∘ e.symm) (hf.1.comp e.symm.continuous) (hf.2.2.1 hv) σ
      rw [show (fun y => (f ∘ e.symm) (realLinearIso hv y)) = f by
        funext y; exact congrArg f (e.symm_apply_apply y)] at h
      rw [← funext (hval f)] at h
      exact h
    · exact fun a b z => σ.proj _ (triangle_sq_mem_polarDomain a b z)
    · exact fun a b => σ.cont.comp_continuous (continuous_triangle _ _) (triangle_sq_mem_polarDomain a b)
    · intro ν _ f hf a b
      refine Eq.trans ?_ (σ.integral_triangle χ ν (f := f ∘ e.symm) (hf.2.2.1 hv) a b)
      apply integral_congr_ae
      filter_upwards with z
      exact hval f _
    · exact MatchesCenter.of_real hv _ χ σ hval
    · have hfin : (Set.range χ).Finite := by
        refine (Set.finite_range (fun a : rootsOfUnity 2 K => (C.ε.val⁻¹ a : ℂ))).subset ?_
        rintro _ ⟨k,rfl⟩
        exact ⟨k.val.left,rfl⟩
      change DilationLaw 2 p (fun y => e (e.symm (d (p y)))) _
      simp only [ContinuousMulEquiv.apply_symm_apply]
      exact σ.transfer_dilation χ hfin
    · refine ⟨?_, smooth_realWeight C hv σ⟩
      intro g
      change e.symm (radialRep (2 : ℝ)⁻¹ (e g)) = e.symm (radialRep ((2 : ℕ) : ℝ)⁻¹ (e g))
      norm_num
    · intro a b k
      let t := fun z => (Unitary.toUnits k)⁻¹ * triangle (a ^ 2) (b ^ 2) z * Unitary.toUnits k
      have ht : Continuous t := (continuous_const.mul (continuous_triangle _ _)).mul continuous_const
      refine ⟨σ.lift ∘ t, σ.cont.comp_continuous ht (polar_unitary_triangle a b k),
        fun z => σ.proj _ (polar_unitary_triangle a b k z), fun f z => ?_⟩
      refine (hval f (σ.lift (t z))).trans (Eq.trans ?_
        (hval f (σ.lift (triangle (a ^ 2) (b ^ 2) z))).symm)
      unfold t
      rw [σ.transfer_lift χ _ (polar_unitary_triangle a b k z),
        σ.transfer_lift χ _ (triangle_sq_mem_polarDomain a b z)]
      exact sliceInvariant_halfTransfer _ _ _ z z rfl k
  | @ofIsComplex v hv =>
    let := C.topology (.inr v)
    let := C.group (.inr v)
    let p := complexProjection C hv
    let j := complexLift C hv
    have hj := complexLift_proj C hv
    have hp := complexProjection_local C hv
    have hk := complexProjection_ker C hv
    let χ := inverseCharacter C p hk
    let e := complexLinearIso hv
    let d := radialRep (𝕜 := ℂ) (n : ℝ)⁻¹
    have hd : IsProperMap d := isProperMap_radialRep (NeZero.pos n)
    let B := fun _ : GeneralLinear 2 ℂ => (1 : ℂ)
    have hval (f : GeneralLinear 2 (placeCompletion K (.inr v)) → ℂ)
        (y : (C.datum.localCocycle (.inr v)).Extension) :
        complexTransfer p j hj χ n B y * f (e.symm (d (p y))) =
          complexTransfer p j hj χ n (f ∘ e.symm) y := by
      simp [complexTransfer, radialTransfer, B, d, Complex.real_smul, mul_assoc]
    refine ⟨⟨⟨⟨e.symm ∘ d ∘ e, e.symm.toHomeomorph.isProperMap.comp (hd.comp e.toHomeomorph.isProperMap),
      complexTransfer p j hj χ n B,
      continuous_complexTransfer p j hj χ n hp (complexProjection_finite C hv) (NeZero.pos n)
        (continuous_complexLift C hv) continuous_const,
      anti_of_kernel C p hk _ (complexTransfer_mul p j hj χ n B), ?_⟩,
      fun a b z => j (triangle (a ^ n) (b ^ n) z), ?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro f hf x hx
      have h := complex_regular_match C hv x hx χ (f ∘ e.symm)
        (hf.1.comp e.symm.continuous) (hf.2.2.2 hv)
      rw [show (fun y => (f ∘ e.symm) (complexLinearIso hv y)) = f by
        funext y; exact congrArg f (e.symm_apply_apply y)] at h
      rw [← funext (hval f)] at h
      dsimp only [Global.ArchimedeanPlaceModel.place]
      rw [kpRankTwoTraceSigns_complex he x _ hv]
      exact h
    · exact fun _ _ _ => hj _
    · exact fun _ _ => (continuous_complexLift C hv).comp (continuous_triangle _ _)
    · intro ν _ f hf a b
      refine Eq.trans ?_ (integral_triangle_complexTransfer p j hj χ n (NeZero.pos n) ν
        (f := f ∘ e.symm) (hf.2.2.2 hv) a b)
      apply integral_congr_ae
      filter_upwards with z
      exact hval f _

    · exact MatchesCenter.of_complex hv _ χ hval
    · have hfin : (Set.range χ).Finite := by
        refine (Set.finite_range (fun a : rootsOfUnity n K => (C.ε.val⁻¹ a : ℂ))).subset ?_
        rintro _ ⟨k,rfl⟩
        exact ⟨k.val.left,rfl⟩
      change DilationLaw n p (fun y => e (e.symm (d (p y)))) _
      simp only [ContinuousMulEquiv.apply_symm_apply]
      exact complexTransfer_dilation p j hj χ hfin (NeZero.pos n)
    · exact ⟨fun _ => rfl, smooth_complexWeight p j hj χ hp (complexProjection_finite C hv)
        (NeZero.pos n) (continuous_complexLift C hv)⟩
    · intro a b k
      let t := fun z => (Unitary.toUnits k)⁻¹ * triangle (a ^ n) (b ^ n) z * Unitary.toUnits k
      have ht : Continuous t := (continuous_const.mul (continuous_triangle _ _)).mul continuous_const
      refine ⟨j ∘ t, (continuous_complexLift C hv).comp ht, fun z => hj _, fun f z => ?_⟩
      refine (hval f (j (t z))).trans (Eq.trans ?_
        (hval f (j (triangle (a ^ n) (b ^ n) z))).symm)
      rw [complexTransfer_lift,complexTransfer_lift]
      exact sliceInvariant_radialTransfer _ _ _ _ z z rfl k

theorem nonempty_smoothTriangleMatching : Nonempty (SmoothTriangleMatching P C he) :=
  (exists_smoothTriangleMatching_unitary P C he).nonempty

/-- The same family supports scalar matching, split translation and the smooth
local description, with a triangular matching at the distinguished place. -/
theorem exists_signedTransferData_unitary : ∃ d : SignedTransferData P C he,
    (∀ v, MatchesCenter (d.T v)) ∧ (∀ v, MatchesSplitScalar (d.T v)) ∧
      (∀ v, HasRadialModel (d.T v)) ∧ d.D.HasUnitaryTriangles := by
  have ht (v : InfinitePlace K) : ∃ T : MatchingOperator v C he,
      MatchesCenter T ∧ MatchesSplitScalar T ∧ HasRadialModel T := by
    rcases v.isReal_or_isComplex with hv | hv
    · obtain ⟨D⟩ := nonempty_smoothTriangleMatching (.ofIsReal hv) C he
      exact ⟨D.matching.op, D.center, D.dilation.splitScalar, D.radial.hasRadialModel⟩
    · obtain ⟨D⟩ := nonempty_smoothTriangleMatching (.ofIsComplex hv) C he
      exact ⟨D.matching.op, D.center, D.dilation.splitScalar, D.radial.hasRadialModel⟩
  choose T hT using ht
  obtain ⟨D,hD⟩ := exists_smoothTriangleMatching_unitary P C he
  refine ⟨⟨D.matching, update T P.place D.matching.op, update_self ..⟩, ?_⟩
  suffices (∀ v, MatchesCenter (update T P.place D.matching.op v)) ∧
      (∀ v, MatchesSplitScalar (update T P.place D.matching.op v)) ∧
      ∀ v, HasRadialModel (update T P.place D.matching.op v) from
    ⟨this.1,this.2.1,this.2.2,hD⟩
  rw [← forall_and, ← forall_and]
  intro v
  by_cases hv : v = P.place
  · subst v
    simpa only [update_self] using And.intro D.center (And.intro D.dilation.splitScalar D.radial.hasRadialModel)
  · simpa only [update_of_ne hv] using hT v

theorem exists_signedTransferData_radial : ∃ d : SignedTransferData P C he,
    (∀ v, MatchesCenter (d.T v)) ∧ (∀ v, MatchesSplitScalar (d.T v)) ∧
      ∀ v, HasRadialModel (d.T v) := by
  obtain ⟨d,hc,hs,hr,_⟩ := exists_signedTransferData_unitary P C he
  exact ⟨d,hc,hs,hr⟩

end Langlands.KazhdanPatterson.KPArchRadial
