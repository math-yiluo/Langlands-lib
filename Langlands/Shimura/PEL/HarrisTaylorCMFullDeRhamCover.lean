import Langlands.Shimura.PEL.HarrisTaylorCMDeRhamCover
import Langlands.Shimura.Unitary.HarrisPositiveSimilitudes
import Mathlib.Topology.WithTopology

/-! # The translated ball cover of the Harris CM double quotient -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Set Topology
open NumberField Algebra
open Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormComplex SmoothFormExactness
  SmoothFormCutoffs Langlands.Cohomology.TopologicalDerivedSections
  Langlands.Cohomology.AcyclicResolution Langlands.Cohomology.ExactBaseChange
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000

namespace Langlands.Shimura

section Archimedean

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G⁺" => harrisPositiveSubgroup (r + 1) I d
local notation "G¹" => HarrisUnitaryGroup (r + 1) I d
local notation "K∞" => harrisKInfinity (r + 1) I d
local notation "z∞" => harrisSplitCentralScalar (r + 1) I d
local notation "j" => (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion
local notation "X" => Gℝ ⧸ K∞

/-- The norm-one factor of a real similitude of positive multiplier. -/
def harrisPositiveUnitaryProjection : G⁺ →* G¹ :=
  (MonoidHom.snd _ _).comp (harrisPositiveSimilitudeEquiv (r + 1) I d).symm.toMonoidHom

omit [Fintype I] in
/-- A positive similitude is the product of its scalar and norm-one factors. -/
theorem harrisPositiveUnitaryProjection_factor (p : G⁺) :
    ∃ a : Units.posSubgroup ℝ, p.val = z∞ a.val * j (harrisPositiveUnitaryProjection p) := by
  let e := harrisPositiveSimilitudeEquiv (r + 1) I d
  exact ⟨(e.symm p).1, congrArg Subtype.val (e.apply_symm_apply p).symm⟩

omit [Fintype I] in
/-- Real scalar similitudes act trivially on the domain. -/
theorem harrisSplitCentralScalar_smul_domain (a : ℝˣ) (x : X) : z∞ a • x = x := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    change (QuotientGroup.mk (z∞ a * g) : X) = QuotientGroup.mk g
    rw [(harrisSplitCentralScalar_commute (r + 1) I d a g).eq,
      QuotientGroup.mk_mul_of_mem _ (harrisSplitCentralScalar_mem (r + 1) I d _)]

/-- The positive group acts on its ball through its norm-one factor. -/
theorem harrisBallDomainMap_positive_smul (p : G⁺) (x : HarrisNegativeBall r) :
    harrisBallDomainMap I d (harrisPositiveUnitaryProjection p • x) =
      p.val • harrisBallDomainMap I d x := by
  obtain ⟨a, ha⟩ := harrisPositiveUnitaryProjection_factor p
  rw [ha, mul_smul, harrisSplitCentralScalar_smul_domain, harrisBallDomainMap,
    harrisUnitaryDomainHomeomorph_symm_smul, harrisUnitaryDomainInclusion_smul]
  rfl

end Archimedean

namespace PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  (U : SmallCMLevel D)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "Gℝ" => HarrisRealGroup (r + 1) I d
local notation "G⁺" => harrisPositiveSubgroup (r + 1) I d
local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Γ" => D.rationalInvolution.similitudes
local notation "ιf" => D.rationalInvolution.finiteAdelicDiagonal
local notation "Kf" => (CompactOpenLevel.inverseOpposite U.obj).subgroup
local notation "X" => Gℝ ⧸ harrisKInfinity (r + 1) I d
local notation "π" => cmHarrisComplexProjection D C U
local notation "φ" => harrisBallDomainMap (r := r) I d
local notation "Ball" => harrisNegativeBallSet r
local notation "frame" t => WithTopology.toTopology ⊥ (t : Gℝ)

/-- The transverse coordinates of the cover. The real frame labels the translate of the
ball and has discrete topology. -/
abbrev CMHarrisBallTransverse := WithDiscreteTopology Gℝ × Gf

local notation "T" => CMHarrisBallTransverse D C

/-- The cover group acting through rational and level translations and changes of frame. -/
abbrev CMHarrisFullCoverGroup := CMHarrisCoverGroup D U × G⁺

local notation "BΓ" => CMHarrisFullCoverGroup D C U

/-- The transverse action sends `(t, g)` to `(γ_ℝ t p⁻¹, γ_f g k⁻¹)`. -/
instance cmHarrisFullCoverGroupMulAction : MulAction BΓ T where
  smul b s := (frame (C.rationalMap b.1.1 * s.1.ofTopology * (b.2 : Gℝ)⁻¹), b.1 • s.2)
  one_smul s := by
    apply Prod.ext
    · apply WithTopology.ofTopology_injective ⊥
      change C.rationalMap 1 * s.1.ofTopology * (1 : Gℝ)⁻¹ = s.1.ofTopology
      simp
    · exact one_smul (CMHarrisCoverGroup D U) s.2
  mul_smul b b' s := by
    apply Prod.ext
    · apply WithTopology.ofTopology_injective ⊥
      change C.rationalMap (b.1.1 * b'.1.1) * s.1.ofTopology * ((b.2 : Gℝ) * b'.2)⁻¹ =
        C.rationalMap b.1.1 * (C.rationalMap b'.1.1 * s.1.ofTopology * (b'.2 : Gℝ)⁻¹) *
          (b.2 : Gℝ)⁻¹
      simp only [map_mul, mul_inv_rev, mul_assoc]
    · exact mul_smul b.1 b'.1 s.2

instance : ContinuousConstSMul BΓ T where
  continuous_const_smul b :=
    ((continuous_of_discreteTopology : Continuous
      (fun t : WithDiscreteTopology Gℝ =>
        frame (C.rationalMap b.1.1 * t.ofTopology * (b.2 : Gℝ)⁻¹))).comp continuous_fst).prodMk
      ((continuous_const_smul b.1).comp continuous_snd)

/-- The change of frame acts on the ball through the norm-one group. -/
def cmHarrisFullCoverAction (b : BΓ) : (Fin r → ℂ) → (Fin r → ℂ) :=
  harrisBallMap (harrisPositiveUnitaryProjection b.2)

omit [IsScalarTower E F A] in
theorem isSmoothAction_cmHarrisFullCoverAction :
    IsSmoothAction Ball (cmHarrisFullCoverAction D C U) where
  mapsTo b z hz := (harrisPositiveUnitaryProjection b.2 • (⟨z, hz⟩ : HarrisNegativeBall r)).2
  one z hz := by
    change (harrisPositiveUnitaryProjection (1 : G⁺) • (⟨z, hz⟩ : HarrisNegativeBall r)).val = z
    rw [map_one, one_smul]
  mul b b' z hz := by
    change (harrisPositiveUnitaryProjection (b.2 * b'.2) • (⟨z, hz⟩ : HarrisNegativeBall r)).val =
      harrisBallMap _ (harrisPositiveUnitaryProjection b'.2 • (⟨z, hz⟩ : HarrisNegativeBall r)).val
    rw [harrisBallMap_val, map_mul, mul_smul]
  smooth b := contDiffOn_harrisBallMap _

omit [IsScalarTower E F A] in
/-- A label acts by the norm-one part in the ball coordinate and by the indicated formulas
in the frame and finite coordinates. -/
theorem cmHarrisFullCover_actRel_iff (b : BΓ) (x y : Space Ball T) :
    actRel (cmHarrisFullCoverAction D C U) b x y ↔
      y.1 = harrisPositiveUnitaryProjection b.2 • x.1 ∧
      y.2.1.ofTopology = C.rationalMap b.1.1 * x.2.1.ofTopology * (b.2 : Gℝ)⁻¹ ∧
      y.2.2 = ιf b.1.1 * x.2.2 * (b.1.2 : Gf)⁻¹ := by
  have hact := isSmoothAction_cmHarrisFullCoverAction D C U
  constructor
  · rintro ⟨h₁, h₂⟩
    have he : y.1.val = cmHarrisFullCoverAction D C U b x.1.val := by
      change x.1.val = cmHarrisFullCoverAction D C U b⁻¹ y.1.val at h₁
      rw [h₁, ← hact.mul _ _ _ y.1.2, mul_inv_cancel, hact.one _ y.1.2]
    exact ⟨Subtype.ext he, congrArg (fun s : T => s.1.ofTopology) h₂, congrArg Prod.snd h₂⟩
  · rintro ⟨h₁, ht, hg⟩
    refine ⟨?_, Prod.ext (WithTopology.ofTopology_injective ⊥ ht) hg⟩
    change x.1.val = cmHarrisFullCoverAction D C U b⁻¹ y.1.val
    have he : y.1.val = cmHarrisFullCoverAction D C U b x.1.val := congrArg Subtype.val h₁
    rw [he, ← hact.mul _ _ _ x.1.2, inv_mul_cancel, hact.one _ x.1.2]

/-- The translated ball maps to the full real domain by `(z, t) ↦ t · φ(z)`. -/
def cmHarrisFullCoverDomainPoint (x : Space Ball T) : C.Domain × Gf :=
  (show C.Domain from x.2.1.ofTopology • φ x.1, x.2.2)

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
theorem continuous_cmHarrisFullCoverDomainPoint : Continuous (cmHarrisFullCoverDomainPoint D C) := by
  have hφ : Continuous φ := continuous_harrisBallDomainMap
  have ht : Continuous (fun x : Space Ball T => x.2.1.ofTopology) :=
    (continuous_of_discreteTopology : Continuous
      (WithTopology.ofTopology : WithDiscreteTopology Gℝ → Gℝ)).comp
        (continuous_fst.comp continuous_snd)
  exact (ht.smul (hφ.comp continuous_fst)).prodMk (continuous_snd.comp continuous_snd)

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
theorem isOpenMap_cmHarrisFullCoverDomainPoint : IsOpenMap (cmHarrisFullCoverDomainPoint D C) := by
  intro O hO
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨left, right, hleft, hright, hxleft, hxright, hsub⟩ :=
    isOpen_prod_iff.mp hO x.1 x.2 hx
  obtain ⟨frames, finite, hframes, hfinite, hxt, hxg, hrightSub⟩ :=
    isOpen_prod_iff.mp hright x.2.1 x.2.2 hxright
  let f : HarrisNegativeBall r × Gf → C.Domain × Gf :=
    Prod.map (fun z => x.2.1.ofTopology • φ z) id
  have hf : IsOpenMap f :=
    (((isOpenMap_smul (α := X) x.2.1.ofTopology).comp isOpenMap_harrisBallDomainMap).prodMap
      IsOpenMap.id)
  refine ⟨f '' (left ×ˢ finite), ?_, hf _ (hleft.prod hfinite), ⟨(x.1, x.2.2), ⟨hxleft, hxg⟩, rfl⟩⟩
  rintro _ ⟨⟨z, g⟩, ⟨hz, hg⟩, rfl⟩
  exact ⟨(z, x.2.1, g), hsub ⟨hz, hrightSub ⟨hxt, hg⟩⟩, rfl⟩

/-- The full cover of the Harris CM double quotient by the translated balls. -/
def cmHarrisFullCoverProjection : Space Ball T ⟶ cmHarrisComplexPoints D C U :=
  TopCat.ofHom ⟨π ∘ cmHarrisFullCoverDomainPoint D C,
    (continuous_cmHarrisComplexProjection D C U).comp (continuous_cmHarrisFullCoverDomainPoint D C)⟩

local notation "p" => cmHarrisFullCoverProjection D C U

omit [IsScalarTower E F A] in
theorem cmHarrisFullCoverProjection_apply (x : Space Ball T) :
    p x = π (cmHarrisFullCoverDomainPoint D C x) := rfl

omit [IsScalarTower E F A] in
theorem isOpenMap_cmHarrisFullCoverProjection : IsOpenMap p :=
  (isOpenMap_cmHarrisComplexProjection D C U).comp (isOpenMap_cmHarrisFullCoverDomainPoint D C)

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
theorem cmHarrisFullCoverDomainPoint_surjective :
    Function.Surjective (cmHarrisFullCoverDomainPoint D C) := by
  rintro ⟨x, g⟩
  obtain ⟨t, rfl⟩ := Quotient.exists_rep x
  let y : HarrisUnitaryDomain (r + 1) I d := QuotientGroup.mk 1
  refine ⟨(harrisUnitaryDomainHomeomorph y, frame t, g), Prod.ext ?_ rfl⟩
  change t • φ (harrisUnitaryDomainHomeomorph y) = (QuotientGroup.mk t : X)
  simp only [harrisBallDomainMap, Homeomorph.symm_apply_apply]
  change (QuotientGroup.mk (t * (harrisArchimedeanInvolution (r + 1) I d).unitaryInclusion 1) : X) = _
  rw [map_one, mul_one]

omit [IsScalarTower E F A] in
theorem cmHarrisFullCoverProjection_surjective : Function.Surjective p := by
  have hπ : Function.Surjective π := fun y => Quotient.exists_rep y
  exact hπ.comp (cmHarrisFullCoverDomainPoint_surjective D C)

omit [IsScalarTower E F A] in
/-- Related lifts have the same point in the double quotient. -/
theorem cmHarrisFullCoverProjection_rel (b : BΓ) (x y : Space Ball T)
    (h : actRel (cmHarrisFullCoverAction D C U) b x y) : p x = p y := by
  obtain ⟨hz, ht, hg⟩ := (cmHarrisFullCover_actRel_iff D C U b x y).mp h
  apply (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mpr
  refine ⟨b.1.1, (b.1.2 : Gf)⁻¹, (Kf).inv_mem b.1.2.2, ?_, hg⟩
  change y.2.1.ofTopology • φ y.1 = C.rationalMap b.1.1 • (x.2.1.ofTopology • φ x.1)
  rw [hz, ht, harrisBallDomainMap_positive_smul, ← mul_smul, inv_mul_cancel_right, mul_smul]

omit [IsScalarTower E F A] in
/-- A relation on the domain and finite coordinates lifts to the ball cover by a positive
change of frame. -/
theorem cmHarrisFullCover_actRel_of_points (x y : Space Ball T) (γ : Γ) (k : Kf)
    (h₁ : y.2.1.ofTopology • φ y.1 = C.rationalMap γ • (x.2.1.ofTopology • φ x.1))
    (h₂ : y.2.2 = ιf γ * x.2.2 * (k : Gf)⁻¹) :
    ∃ a : G⁺, actRel (cmHarrisFullCoverAction D C U) ((γ, k), a) x y := by
  have hcoset := congrArg (harrisPositiveCoset (Nat.succ_pos r)) h₁
  rw [← mul_smul, harrisBallDomainMap, harrisBallDomainMap,
    harrisPositiveCoset_translate, harrisPositiveCoset_translate] at hcoset
  let a : G⁺ :=
    ⟨y.2.1.ofTopology⁻¹ * (C.rationalMap γ * x.2.1.ofTopology), QuotientGroup.eq.mp hcoset⟩
  refine ⟨a, (cmHarrisFullCover_actRel_iff D C U _ x y).mpr ⟨?_, ?_, h₂⟩⟩
  · apply (show Function.Injective φ from harrisBallDomainMap_injective)
    rw [harrisBallDomainMap_positive_smul]
    have he := congrArg (fun w : X => y.2.1.ofTopology⁻¹ • w) h₁
    simpa only [a, Subtype.coe_mk, inv_smul_smul, mul_smul] using he
  · change y.2.1.ofTopology = C.rationalMap γ * x.2.1.ofTopology * (a : Gℝ)⁻¹
    dsimp [a]
    group

omit [IsScalarTower E F A] in
/-- Any two lifts of the same point differ by a label of the translated ball cover. -/
theorem cmHarrisFullCoverProjection_orbit (x y : Space Ball T) (h : p x = p y) :
    ∃ b : BΓ, actRel (cmHarrisFullCoverAction D C U) b x y := by
  obtain ⟨γ, k, hk, h₁, h₂⟩ := (LevelSpace.mk_eq_mk (ι := ιf) Kf _ _).mp h
  let u : Kf := ⟨k, hk⟩
  have hg : y.2.2 = ιf γ * x.2.2 * (↑(u⁻¹) : Gf)⁻¹ := by
    rw [InvMemClass.coe_inv, inv_inv]
    exact h₂
  obtain ⟨a, ha⟩ := cmHarrisFullCover_actRel_of_points D C U x y γ u⁻¹ h₁ hg
  exact ⟨((γ, u⁻¹), a), ha⟩

/-- The coefficient action is the action of the rational part of a cover label. -/
abbrev cmHarrisFullCoverCoefficient {Vc : Type} [NormedAddCommGroup Vc] [NormedSpace ℂ Vc]
    (ρF : Γ →* (Vc →L[ℂ] Vc)) : BΓ →* (Vc →L[ℂ] Vc) :=
  (cmHarrisCoverCoefficient D U ρF).comp (MonoidHom.fst _ _)

section Slices

variable (S : CMHarrisCompactComponents D C U)
variable {Vc : Type} [NormedAddCommGroup Vc] [NormedSpace ℂ Vc]
  (ρF : D.rationalInvolution.similitudes →* (Vc →L[ℂ] Vc))

include S in
/-- In a single real frame, the relations within a small slice come from the component
lattice. A sufficiently small ball and one finite level coset give a free slice. -/
theorem hasFreeSlices_cmHarrisFullCoverProjection :
    HasFreeSlices (F := Vc) (cmHarrisFullCoverAction D C U)
      (cmHarrisFullCoverCoefficient D C U (Vc := Vc) ρF) p := by
  intro V y hy
  obtain ⟨⟨a, q⟩, rfl⟩ := S.chart.surjective y
  obtain ⟨y', rfl⟩ := Quotient.exists_rep q
  let t := S.archimedean a
  let g := S.finiteAdelic a
  obtain ⟨N, hN, hNd⟩ := (isQuotientCoveringMap_cmHarrisComponent D C U S a).disjoint y'
  obtain ⟨N', hN'N, hN'o, hy'N'⟩ := mem_nhds_iff.mp hN
  let e : HarrisUnitaryDomain (r + 1) I d ≃ₜ HarrisNegativeBall r := harrisUnitaryDomainHomeomorph
  let z₀ := e y'
  let liftSlice (z : HarrisNegativeBall r) : Space Ball T := (z, frame t, g)
  have hpz₀ : p (liftSlice z₀) = S.chart ⟨a, Quotient.mk'' y'⟩ := by
    rw [S.chart_apply, cmHarrisComponentProjection_mk]
    change π (show C.Domain from t • harrisUnitaryDomainInclusion (e.symm (e y')), g) = _
    rw [e.symm_apply_apply]
    rfl
  let P : Set (HarrisNegativeBall r) := e.symm ⁻¹' N' ∩ (p ∘ liftSlice) ⁻¹' V
  have hlift : Continuous liftSlice := continuous_id.prodMk continuous_const
  have hP : IsOpen P :=
    (hN'o.preimage e.symm.continuous).inter (V.isOpen.preimage ((p).hom.continuous.comp hlift))
  have hB₀ : IsOpen (Subtype.val '' P : Set (Fin r → ℂ)) :=
    (isOpen_harrisNegativeBallSet r).isOpenMap_subtype_val _ hP
  have hz₀P : z₀ ∈ P := by
    refine ⟨?_, ?_⟩
    · change e.symm (e y') ∈ N'
      rwa [e.symm_apply_apply]
    · change p (liftSlice z₀) ∈ V
      rwa [hpz₀]
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hB₀ z₀.val ⟨z₀, hz₀P, rfl⟩
  let B : Set (Fin r → ℂ) := Metric.ball z₀.val ε
  let Sg : Set T := {frame t} ×ˢ ((g * ·) '' (Kf : Set Gf))
  have hSg : IsOpen Sg := (isOpen_discrete _).prod
    ((Homeomorph.mulLeft g).isOpenMap _ (CompactOpenLevel.inverseOpposite U.obj).openSubgroup.isOpen)
  let box : Set (Space Ball T) := {x | x.1.val ∈ B ∧ x.2 ∈ Sg}
  have hbox : IsOpen box :=
    (Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_fst)).inter
      (hSg.preimage continuous_snd)
  have hBP {z : HarrisNegativeBall r} (hz : z.val ∈ B) : z ∈ P := by
    obtain ⟨z', hz'P, hz'⟩ := hball hz
    rwa [← Subtype.ext hz']
  have hframe {s : T} (hs : s ∈ Sg) : s.1.ofTopology = t :=
    congrArg WithTopology.ofTopology (Set.mem_singleton_iff.mp hs.1)
  have hpbox {x : Space Ball T} (hx : x ∈ box) : p x ∈ V := by
    obtain ⟨k, hk, hxk⟩ := hx.2.2
    have hrel : actRel (cmHarrisFullCoverAction D C U) ((1, (⟨k, hk⟩ : Kf)⁻¹), 1)
        (liftSlice x.1) x :=
      (cmHarrisFullCover_actRel_iff D C U _ _ _).mpr ⟨by simp [liftSlice],
        by simp [liftSlice, hframe hx.2], by simpa [liftSlice, InvMemClass.coe_inv] using hxk.symm⟩
    rw [← cmHarrisFullCoverProjection_rel D C U _ _ _ hrel]
    exact (hBP hx.1).2
  let W : TopologicalSpace.Opens (cmHarrisComplexPoints D C U) :=
    ⟨p '' box, isOpenMap_cmHarrisFullCoverProjection D C U _ hbox⟩
  refine ⟨W, ?_, ?_, B, Sg, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact hpbox hx
  · exact ⟨liftSlice z₀, ⟨Metric.mem_ball_self hε, rfl, 1, (Kf).one_mem, mul_one g⟩, hpz₀⟩
  refine
    { isOpen_left := Metric.isOpen_ball
      convex_left := convex_ball _ _
      subset_left := fun z hz => by
        obtain ⟨z', -, hz'⟩ := hball hz
        rw [← hz']
        exact z'.2
      isOpen_right := hSg
      mem := fun b σ x hσB hσS hσx =>
        ⟨σ, ⟨hσB, hσS⟩, cmHarrisFullCoverProjection_rel D C U b σ x hσx⟩
      cover := fun x hx => by
        obtain ⟨σ, hσ, hσx⟩ := hx
        obtain ⟨b, hb⟩ := cmHarrisFullCoverProjection_orbit D C U σ x hσx
        exact ⟨b, σ, hσ.1, hσ.2, hb⟩
      free := ?_
      vertical := ?_ }
  · rintro ⟨⟨γ, k⟩, b⟩ σ σ' hσB hσS hσ'B hσ'S hrel
    obtain ⟨hz, ht, hg⟩ := (cmHarrisFullCover_actRel_iff D C U _ σ σ').mp hrel
    have ht' : t * (b : Gℝ) = C.rationalMap γ * t := by
      change σ'.2.1.ofTopology = C.rationalMap γ * σ.2.1.ofTopology * (b : Gℝ)⁻¹ at ht
      rw [hframe hσS, hframe hσ'S] at ht
      exact eq_mul_inv_iff_mul_eq.mp ht
    obtain ⟨k₁, hk₁, hσk⟩ := hσS.2
    obtain ⟨k₂, hk₂, hσ'k⟩ := hσ'S.2
    change g * k₁ = σ.2.2 at hσk
    change g * k₂ = σ'.2.2 at hσ'k
    let w₁ := e.symm σ.1
    let w₂ := e.symm σ'.1
    have hreal : t • (harrisUnitaryDomainInclusion w₂ : X) =
        C.rationalMap γ • (t • (harrisUnitaryDomainInclusion w₁ : X)) := by
      change t • φ σ'.1 = C.rationalMap γ • (t • φ σ.1)
      rw [hz, harrisBallDomainMap_positive_smul, ← mul_smul, ht', mul_smul]
    have hfin : g⁻¹ * ιf γ * g ∈ Kf := by
      have he : g * k₂ = ιf γ * (g * k₁) * (k : Gf)⁻¹ := by
        rw [hσk, hσ'k]
        exact hg
      have h : g⁻¹ * ιf γ * g = k₂ * (k : Gf) * k₁⁻¹ := by
        calc
          _ = g⁻¹ * (ιf γ * (g * k₁) * (k : Gf)⁻¹) * (k : Gf) * k₁⁻¹ := by group
          _ = _ := by rw [← he]; group
      exact h ▸ (Kf).mul_mem ((Kf).mul_mem hk₂ k.property) ((Kf).inv_mem hk₁)
    obtain ⟨η, hηγ, hw⟩ := cmHarrisComponentSlice_relation D C U t g w₁ w₂ γ hfin hreal
    have hη1 : cmHarrisRationalComponentEquiv D C U t g η = 1 :=
      hNd _ ⟨w₂, ⟨w₁, hN'N (hBP hσB).1, hw.symm⟩, hN'N (hBP hσ'B).1⟩
    have hγ1 : γ = 1 := by
      have hη := congrArg Subtype.val ((MulEquiv.map_eq_one_iff _).mp hη1)
      rw [hηγ] at hη
      exact hη
    have hb1 : b = 1 := by
      apply Subtype.ext
      rw [hγ1, map_one, one_mul] at ht'
      exact mul_left_cancel (ht'.trans (mul_one t).symm)
    refine ⟨?_, fun z hzB => ?_⟩
    · change ρF γ = 1
      rw [hγ1, map_one]
    · obtain ⟨z', -, hz'⟩ := hball hzB
      change harrisBallMap (harrisPositiveUnitaryProjection b) z = z
      rw [hb1]
      exact (isSmoothAction_cmHarrisFullCoverAction D C U).one z (hz' ▸ z'.2)
  · intro σ σ' he _ hσS hσ'S
    obtain ⟨k₁, hk₁, hσk⟩ := hσS.2
    obtain ⟨k₂, hk₂, hσ'k⟩ := hσ'S.2
    change g * k₁ = σ.2.2 at hσk
    change g * k₂ = σ'.2.2 at hσ'k
    let k : Kf := ⟨k₂, hk₂⟩⁻¹ * ⟨k₁, hk₁⟩
    refine ⟨((1, k), 1), (cmHarrisFullCover_actRel_iff D C U _ σ σ').mpr ⟨?_, ?_, ?_⟩⟩
    · simpa only [map_one, one_smul] using he.symm
    · change σ'.2.1.ofTopology = C.rationalMap 1 * σ.2.1.ofTopology * (1 : Gℝ)⁻¹
      rw [hframe hσS, hframe hσ'S, map_one, one_mul, inv_one, mul_one]
    · change σ'.2.2 = ιf 1 * σ.2.2 * (k : Gf)⁻¹
      rw [← hσk, ← hσ'k, map_one, one_mul, Subgroup.coe_mul, InvMemClass.coe_inv]
      group

local notation "act" => cmHarrisFullCoverAction D C U
local notation "coeff" => cmHarrisFullCoverCoefficient D C U (Vc := Vc) ρF
local notation "rel" => cmHarrisFullCoverProjection_rel D C U

/-- The sheaf of equivariant smooth forms on the translated ball cover. -/
abbrev cmHarrisFullFormSheaf (q : ℕ) :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (cmHarrisComplexPoints D C U) :=
  formSheaf (F := Vc) (isOpen_harrisNegativeBallSet r) p
    (actInv act) (actCoeff coeff) (actRT BΓ T) rel q

/-- The sheaf of equivariant locally constant functions on the translated ball cover. -/
abbrev cmHarrisFullLocallyConstantSheaf :
    TopCat.Sheaf (ModuleCat.{0} ℂ) (cmHarrisComplexPoints D C U) :=
  locallyConstantSheaf (F := Vc) p (actInv act) (actCoeff coeff) (actRT BΓ T) rel

/-- The equivariant de Rham complex of the translated ball cover. -/
abbrev cmHarrisFullFormComplex :
    CochainComplex (TopCat.Sheaf (ModuleCat.{0} ℂ) (cmHarrisComplexPoints D C U)) ℕ :=
  formComplex (F := Vc) (isOpen_harrisNegativeBallSet r) p
    (actInv act) (actCoeff coeff) (actRT BΓ T) rel
    (fun b => (isSmoothAction_cmHarrisFullCoverAction D C U).smooth b⁻¹)

/-- The augmentation by the sheaf of equivariant locally constant functions. -/
abbrev cmHarrisFullFormResolution :
    (CochainComplex.single₀ _).obj (cmHarrisFullLocallyConstantSheaf D C U ρF) ⟶
      cmHarrisFullFormComplex D C U ρF :=
  resolution (F := Vc) (isOpen_harrisNegativeBallSet r) p
    (actInv act) (actCoeff coeff) (actRT BΓ T) rel
    (fun b => (isSmoothAction_cmHarrisFullCoverAction D C U).smooth b⁻¹)

variable (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)

include hdiv in
/-- For division data, the translated ball de Rham complex resolves the equivariant locally
constant sheaf. -/
theorem quasiIso_cmHarrisFullFormResolution [CompleteSpace Vc] :
    QuasiIso (cmHarrisFullFormResolution D C U ρF) := by
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  exact quasiIso_resolution (isSmoothAction_cmHarrisFullCoverAction D C U)
    coeff (isOpen_harrisNegativeBallSet r) p rel
    (hasFreeSlices_cmHarrisFullCoverProjection D C U S ρF)

include hdiv in
/-- For division data, the translated ball form sheaves are compact-soft. -/
theorem isCSoft_cmHarrisFullFormSheaf (q : ℕ) :
    Langlands.Sheaf.CompactSoft.IsCSoft (cmHarrisFullFormSheaf D C U ρF q) := by
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  have := t2Space_cmHarrisComplexPoints D C U S
  exact isCSoft_formSheaf_of_hasFreeSlices (isSmoothAction_cmHarrisFullCoverAction D C U)
    coeff (isOpen_harrisNegativeBallSet r) p rel (cmHarrisFullCoverProjection_orbit D C U)
    (isOpenMap_cmHarrisFullCoverProjection D C U) (cmHarrisFullCoverProjection_surjective D C U)
    (hasFreeSlices_cmHarrisFullCoverProjection D C U S ρF) q

include hdiv in
/-- For division data, the translated ball form sheaves are acyclic for global sections. -/
theorem isZero_ordinaryCohomology_cmHarrisFullFormSheaf (q n : ℕ) :
    IsZero ((ordinaryCohomology (cmHarrisComplexPoints D C U) ℂ (n + 1)).obj
      (cmHarrisFullFormSheaf D C U ρF q)) := by
  obtain ⟨S⟩ := cmHarrisCompactComponents D C U hdiv
  have := t2Space_cmHarrisComplexPoints D C U S
  have := compactSpace_cmHarrisComplexPoints D C U hdiv
  exact isZero_ordinaryCohomology_of_isCSoft _ (isCSoft_cmHarrisFullFormSheaf D C U ρF hdiv q) n

include hdiv in
theorem isIso_resolutionComparison_cmHarrisFullFormResolution [CompleteSpace Vc] (n : ℕ) :
    haveI := quasiIso_cmHarrisFullFormResolution D C U ρF hdiv
    IsIso (resolutionComparison
      (Langlands.Sheaf.CompactSupport.globalSections ℂ (cmHarrisComplexPoints D C U))
      (cmHarrisFullFormResolution D C U ρF) n) := by
  have := quasiIso_cmHarrisFullFormResolution D C U ρF hdiv
  exact isIso_resolutionComparison_of_acyclic
    (Langlands.Sheaf.CompactSupport.globalSections ℂ (cmHarrisComplexPoints D C U))
    (cmHarrisFullFormResolution D C U ρF)
    (fun i k => isZero_ordinaryCohomology_cmHarrisFullFormSheaf D C U ρF hdiv i k) n

/-- For division data, the de Rham comparison identifies cohomology of the global forms
with cohomology of the equivariant locally constant sheaf. -/
def cmHarrisFullDeRhamIso [CompleteSpace Vc] (n : ℕ) :
    ((Langlands.Sheaf.CompactSupport.globalSections ℂ
        (cmHarrisComplexPoints D C U)).mapHomologicalComplex _ ⋙
          HomologicalComplex.homologyFunctor _ _ n).obj (cmHarrisFullFormComplex D C U ρF) ≅
      (ordinaryCohomology (cmHarrisComplexPoints D C U) ℂ n).obj
        (cmHarrisFullLocallyConstantSheaf D C U ρF) :=
  @asIso _ _ _ _ _ (isIso_resolutionComparison_cmHarrisFullFormResolution D C U ρF hdiv n)

end Slices

end PEL.HarrisTaylorCMWeilLevel
end Langlands.Shimura
