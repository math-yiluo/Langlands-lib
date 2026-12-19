import Langlands.Covering.KazhdanPatterson.KPTraceSquarePowers
import Langlands.Covering.KazhdanPatterson.KPTraceSmoothingTransport
import Langlands.Covering.KazhdanPatterson.KPTraceInfiniteScalarCharacters
import Langlands.Covering.KazhdanPatterson.KPTraceArchPowersStatement
import Langlands.Covering.KazhdanPatterson.KPTraceMatchedPowers
import Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch
import Langlands.Covering.KazhdanPatterson.KPArchLinearPowers
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationRootPowerCoroot
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry

/-! # Matched convolution powers for Kazhdan–Patterson covers of degree one -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global KTheory NumberField IsDedekindDomain
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic TraceFormula ArchimedeanGL
open KPArchRadial Langlands.Hecke
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped Classical NNReal CompactlySupported
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

section General

open scoped Matrix.Norms.Operator ContDiff Manifold in
/-- Left translates of tests that are smooth in the completion chart at an infinite place are
smooth. -/
theorem isSmoothInfiniteLocalTest_mul_left {F : Type} [Field F] {n : ℕ}
    {v : NumberField.InfinitePlace F} {b : GL (Fin n) v.Completion → ℂ}
    (hb : IsSmoothInfiniteLocalTest v b) (g : GL (Fin n) v.Completion) :
    IsSmoothInfiniteLocalTest v (fun x => b (g * x)) := by
  have key : ∀ {R : Type} [NontriviallyNormedField R] [NormedAlgebra ℝ R] [CompleteSpace R]
      (φ : R ≃+* v.Completion),
      ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) R) 𝓘(ℝ, ℂ) ∞
        (fun x : (Matrix (Fin n) (Fin n) R)ˣ => b (Matrix.GeneralLinearGroup.map φ.toRingHom x)) →
      ContMDiff 𝓘(ℝ, Matrix (Fin n) (Fin n) R) 𝓘(ℝ, ℂ) ∞
        (fun x : (Matrix (Fin n) (Fin n) R)ˣ =>
          b (g * Matrix.GeneralLinearGroup.map φ.toRingHom x)) := by
    intro R _ _ _ φ h
    have he : (fun x : (Matrix (Fin n) (Fin n) R)ˣ =>
          b (g * Matrix.GeneralLinearGroup.map φ.toRingHom x)) =
        (fun x : (Matrix (Fin n) (Fin n) R)ˣ => b (Matrix.GeneralLinearGroup.map φ.toRingHom x)) ∘
          (fun x => Matrix.GeneralLinearGroup.map φ.symm.toRingHom g * x) := by
      funext x
      simp only [Function.comp_apply, map_mul]
      congr 2
      ext i j
      simp
    rw [he]
    exact h.comp (contMDiff_const.mul contMDiff_id)
  exact ⟨fun hv => key _ (hb.1 hv), fun hv => key _ (hb.2 hv)⟩

/-- Convolution commutes with transport along a topological group isomorphism and the
pushforward measure. -/
theorem convolutionIntegral_comp_continuousMulEquiv {G H : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] (e : G ≃ₜ* H) (μ : Measure G) (p q : H → ℂ) (y : G) :
    convolutionIntegral μ (p ∘ e) (q ∘ e) y = convolutionIntegral (μ.map e) p q (e y) := by
  have hm : μ.map e = μ.map e.toHomeomorph.toMeasurableEquiv := rfl
  rw [convolutionIntegral, convolutionIntegral, hm, integral_map_equiv]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  change p (e z) * q (e (z⁻¹ * y)) = p (e z) * q ((e z)⁻¹ * e y)
  rw [map_mul, map_inv]

end General

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {hζ : (primitiveRoots 1 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "J" => ↥(kpArchimedeanPlaces K)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val

omit [NumberField K] in
theorem rootsOfUnity_one_eq_one (a : rootsOfUnity 1 K) : a = 1 :=
  Subtype.ext (by simpa using (mem_rootsOfUnity 1 (a : Kˣ)).mp a.property)

/-- For covers of degree one the projection to the linear group is bijective. -/
theorem degreeOne_projection_bijective (w : V) :
    Function.Bijective (projection ((D).localCocycle w)) :=
  ⟨fun x y h => NormalizedTwoCocycle.Extension.ext
    ((rootsOfUnity_one_eq_one x.left).trans (rootsOfUnity_one_eq_one y.left).symm) h,
    NormalizedTwoCocycle.Extension.projection_surjective _⟩

/-- The projection of a local cover of degree one, as an isomorphism of topological groups. -/
def degreeOneLocalEquiv (w : V) : letI := C.topology; (B) w ≃ₜ* (L) w :=
  letI := C.topology
  { MulEquiv.ofBijective (projection ((D).localCocycle w)) (C.degreeOne_projection_bijective w) with
    continuous_toFun := (C.proj w).continuous
    continuous_invFun :=
      ((C.proj w).toHomeomorphOfBijective (C.degreeOne_projection_bijective w)).continuous_invFun }

theorem degreeOneLocalEquiv_apply (w : V) (x : (B) w) :
    letI := C.topology
    C.degreeOneLocalEquiv w x = projection ((D).localCocycle w) x := rfl

/-- The components of a family indexed by the infinite places, placed at all places. -/
def degreeOneSpread (x : ∀ v : I, (L) (.inr v)) : ∀ w : V, (L) w
  | .inl _ => 1
  | .inr v => x v

theorem degreeOneSpread_mul (x y : ∀ v : I, (L) (.inr v)) (w : V) :
    degreeOneSpread (x * y) w = degreeOneSpread x w * degreeOneSpread y w := by
  cases w with
  | inl _ => exact (mul_one 1).symm
  | inr _ => rfl

theorem continuous_degreeOneSpread (w : V) :
    Continuous (fun x : ∀ v : I, (L) (.inr v) => degreeOneSpread x w) := by
  cases w with
  | inl _ => exact continuous_const
  | inr v => exact continuous_apply v

/-- The product of the local covers at the infinite places is isomorphic to the product of the
linear groups there, for covers of degree one. -/
def degreeOneArchEquiv : letI := C.topology; (∀ v : I, (L) (.inr v)) ≃ₜ* P :=
  letI := C.topology
  { toFun := fun x i => (C.degreeOneLocalEquiv i.val).symm (degreeOneSpread x i.val)
    invFun := fun y v => C.degreeOneLocalEquiv (.inr v) (y ⟨.inr v, v, rfl⟩)
    left_inv := fun x => funext fun v => by
      change C.degreeOneLocalEquiv (.inr v) ((C.degreeOneLocalEquiv (.inr v)).symm (x v)) = x v
      exact ContinuousMulEquiv.apply_symm_apply _ _
    right_inv := fun y => funext fun i => by
      rcases i with ⟨_, v, rfl⟩
      exact ContinuousMulEquiv.symm_apply_apply _ _
    map_mul' := fun x y => funext fun i => by
      rw [degreeOneSpread_mul, map_mul]
      rfl
    continuous_toFun := continuous_pi fun i =>
      (C.degreeOneLocalEquiv i.val).symm.continuous.comp (continuous_degreeOneSpread i.val)
    continuous_invFun := continuous_pi fun v =>
      (C.degreeOneLocalEquiv (.inr v)).continuous.comp (continuous_apply _) }

/-- Infinite adelic points of `GL_{r+1}` and the product of the local covers at infinity. -/
def degreeOneInfiniteEquiv : letI := C.topology; InfiniteAdelicGL K (r+1) ≃ₜ* P :=
  letI := C.topology
  (infiniteCoordinates K (r+1)).trans C.degreeOneArchEquiv

theorem degreeOneInfiniteEquiv_symm_apply (y : P) (v : I) :
    letI := C.topology
    Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) (C.degreeOneInfiniteEquiv.symm y) =
      projection ((D).localCocycle (.inr v)) (y ⟨.inr v, v, rfl⟩) := by
  let := C.topology
  change infiniteCoordinates K (r+1) ((infiniteCoordinates K (r+1)).symm _) v = _
  rw [ContinuousMulEquiv.apply_symm_apply]
  rfl

/-- At an infinite place, the character `η` of the centre of the local cover is the character
`ξ` of the centre of the linear group transported along the projection, for covers of degree
one with compatible central characters. -/
theorem PlaceCharacters.degreeOne_center
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center (D).cocycle.Extension →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center ((B) w) →* ℂˣ}
    (hP : letI := C.topology; C.PlaceCharacters χ Ω ξ η)
    (hc : letI := C.topology
      IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    (v : I) :
    letI := C.topology
    (η (.inr v)).comp
      (Subgroup.centerCongr (C.degreeOneLocalEquiv (.inr v)).toMulEquiv.symm).toMonoidHom =
      ξ (.inr v) := by
  let := C.topology
  apply MonoidHom.ext
  intro z
  obtain ⟨a, rfl⟩ := (scalarCenterContinuousEquiv (R := KTheory.placeCompletion K (.inr v))
    (Nat.succ_pos r)).surjective z
  obtain ⟨hz, he⟩ := PlaceCharacters.infiniteScalarLift C hP hc v a
  rw [← he]
  apply congrArg (η (.inr v))
  apply Subtype.ext
  apply (C.degreeOneLocalEquiv (.inr v)).injective
  change C.degreeOneLocalEquiv (.inr v) ((C.degreeOneLocalEquiv (.inr v)).symm _) =
    projection ((D).localCocycle (.inr v)) (C.kpInfiniteScalarLift v a)
  rw [ContinuousMulEquiv.apply_symm_apply]
  have h1 := WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs
    (.inr v) ((WeilHilbertSymbol.kpNumberFieldLocalBruhatEquiv hζ c C.hc C.ρ C.hJ C.s C.hs
      (.inr v)).symm (scalarPowerLift (WeilHilbertSymbol.kpNumberFieldLocalBruhatCocycle hζ c
        C.hc C.ρ (.inr v)) 1 a))
  rw [MulEquiv.apply_symm_apply] at h1
  change _ = (C.kpInfiniteScalarLift v a).right
  rw [← h1]
  change _ = projection (WeilHilbertSymbol.kpNumberFieldLocalBruhatCocycle hζ c C.hc C.ρ (.inr v))
    (scalarPowerLift _ 1 a)
  rw [projection_scalarPowerLift, pow_one, scalarCenterContinuousEquiv_apply]
  rfl

/-- The covering tests of degree one: at an infinite place `v`, the linear test composed with
the projection and multiplied by `a v`; zero at the finite places. -/
def degreeOneCoverTest (a : I → ℝ≥0) (f : ∀ w : V, (L) w → ℂ) : ∀ w : V, (B) w → ℂ
  | .inl _ => fun _ => 0
  | .inr v => fun y => (a v : ℂ) * f (.inr v) (projection ((D).localCocycle (.inr v)) y)

theorem degreeOneCoverTest_inr (a : I → ℝ≥0) (f : ∀ w : V, (L) w → ℂ) (v : I) :
    letI := C.topology
    C.degreeOneCoverTest a f (.inr v) = (a v : ℂ) • (f (.inr v) ∘ C.degreeOneLocalEquiv (.inr v)) :=
  rfl

/-- A smooth compactly supported test at an infinite place, composed with the projection of a
cover of degree one, is an input test there. -/
theorem degreeOne_inputAt (v : I) {q : (L) (.inr v) → ℂ} (hq : IsSmoothInfiniteLocalTest v q)
    (hc : Continuous q) (hs : HasCompactSupport q) :
    letI := C.topology
    kpTraceInputAt D C.ε.val (.inr v) (q ∘ projection ((D).localCocycle (.inr v))) := by
  let := C.topology
  refine ⟨fun g => ⟨fun x => q (projection _ g *
      Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x),
    IsSmoothInfiniteLocalTest.mem_smoothFunctions (isSmoothInfiniteLocalTest_mul_left hq _),
    Filter.Eventually.of_forall fun y x hyx => ?_⟩, hc.comp (C.proj (.inr v)).continuous,
    hs.comp_homeomorph (C.degreeOneLocalEquiv (.inr v)).toHomeomorph, fun a g => ?_⟩
  · change q (projection _ (g * y)) = _
    rw [map_mul, hyx]
  · rw [rootsOfUnity_one_eq_one a]
    simp

/-- The local test conditions for the covering test of degree one. -/
theorem degreeOne_localTest (a : I → ℝ≥0) (f : ∀ w : V, (L) w → ℂ) (v : I)
    (hc : Continuous (f (.inr v))) (hs : HasCompactSupport (f (.inr v))) :
    C.LocalTest (.inr v) (f (.inr v)) (C.degreeOneCoverTest a f (.inr v)) := by
  let := C.topology
  refine ⟨hc, hs, continuous_const.mul (hc.comp (C.proj (.inr v)).continuous),
    (hs.comp_homeomorph (C.degreeOneLocalEquiv (.inr v)).toHomeomorph).mul_left, fun b x => ?_⟩
  rw [rootsOfUnity_one_eq_one b]
  simp

/-- The local matching at an infinite place for a cover of degree one: the covering test is the
linear test composed with the projection. -/
theorem degreeOne_placeMatch (x : RationalGL K (r+1)) (v : I) (F : (L) (.inr v) → ℂ) :
    kpTracePlaceMatch D (.inr v) x (kpTraceStarCoordinate C x (.inr v) 1) F
      (F ∘ projection ((D).localCocycle (.inr v))) := by
  intro ν _ _
  rw [pow_one]
  congr 1
  apply integral_congr_ae
  filter_upwards with q
  conv_lhs => rw [← Quotient.out_eq q]
  rw [twistedOrbitFunction_mk]
  simp only [Function.comp_apply, map_mul, map_inv, NormalizedTwoCocycle.Extension.projection_sectionMap,
    kpTraceStarCoordinate, NormalizedTwoCocycle.Extension.projection_inl, one_mul,
    kpTraceLocalPower, projection_kpNthPowerLift, pow_one]
  rfl

/-- The infinite places of `K`, as the archimedean places of the cover. -/
def degreeOnePlaceEquiv : I ≃ J :=
  Equiv.ofBijective (fun v => ⟨.inr v, v, rfl⟩)
    ⟨fun _ _ h => Sum.inr_injective (congrArg Subtype.val h), fun ⟨_, v, rfl⟩ => ⟨v, rfl⟩⟩

/-- The product over the archimedean places of the covering tests of degree one, read through
the isomorphism with `GL_{r+1}(K ⊗ ℝ)`. -/
theorem degreeOneCoverTest_prod [Fintype J] (a : I → ℝ≥0) (f : ∀ w : V, (L) w → ℂ) (y : P) :
    letI := C.topology
    ∏ i : J, C.degreeOneCoverTest a f i.val (y i) =
      (((∏ v, a v : ℝ≥0) : ℝ) : ℂ) * ∏ v : I, f (.inr v)
        (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) (C.degreeOneInfiniteEquiv.symm y)) := by
  let := C.topology
  rw [← Fintype.prod_equiv degreeOnePlaceEquiv (fun v => (a v : ℂ) *
    f (.inr v) (projection ((D).localCocycle (.inr v)) (y ⟨.inr v, v, rfl⟩)))
    (fun i : J => C.degreeOneCoverTest a f i.val (y i)) (fun _ => rfl), Finset.prod_mul_distrib]
  congr 1
  push_cast
  rfl

private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩
private local instance : SecondCountableTopology (InfiniteAdelicGL K (r+1)) :=
  ArchimedeanUnitary.infiniteGL_secondCountableTopology K (r+1)

/-- The covering tests of degree one built from the local square powers form cover powers for
the pushforward of the Haar measure of `GL_{r+1}(K ⊗ ℝ)`, with scale multiplied by `∏ a v`. -/
theorem degreeOne_coverPowers (mL : ∀ v : I, Measure (GeneralLinear (r+1) v.Completion))
    [∀ v, (mL v).IsHaarMeasure] {bb : ∀ v : I, C_c(GeneralLinear (r+1) v.Completion, ℂ)}
    (hb : ∀ v, IsSmoothInfiniteLocalTest v (bb v)) {s : ℝ}
    (hF : IsScaledPowerFamily (leftHaarMeasure K (r+1)) (fun j => (kpSquarePowerKernel mL hb j).val.val) s)
    (a : I → ℝ≥0) (ha : ∀ v, 0 < a v) :
    letI := C.topology
    ∀ [Fintype J] [MeasurableSpace P] [BorelSpace P],
      C.CoverPowers ((leftHaarMeasure K (r+1)).map C.degreeOneInfiniteEquiv)
        (fun j => C.degreeOneCoverTest a (kpSquareFamily mL bb j)) (((∏ v, a v : ℝ≥0) : ℝ) * s) := by
  let := C.topology
  have := C.group
  intro _ _ _
  obtain ⟨_, _, _, _, _, _, _⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have hd : (0 : ℝ) < ((∏ v, a v : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (Finset.prod_pos fun v _ => ha v)
  have hb_eq : (fun (j : ℕ) (y : P) =>
      ∏ i : J, C.degreeOneCoverTest a (kpSquareFamily mL bb j) i.val (y i)) =
      fun j => scaledTransport C.degreeOneInfiniteEquiv (((∏ v, a v : ℝ≥0) : ℝ) : ℂ)
        (kpSquarePowerKernel mL hb j).val.val := by
    funext j y
    rw [C.degreeOneCoverTest_prod, scaledTransport_apply, ← kpSquareFamily_realizes mL hb j]
  have : IsInvInvariant (leftHaarMeasure K (r+1)) := kpTraceLinearHaar_inv
  refine ⟨isInvInvariant_map_continuousMulEquiv C.degreeOneInfiniteEquiv _, ?_, ?_⟩
  · change IsScaledPowerFamily _ (fun (j : ℕ) (y : P) =>
      ∏ i : J, C.degreeOneCoverTest a (kpSquareFamily mL bb j) i.val (y i)) _
    rw [hb_eq]
    exact IsScaledPowerFamily.transport C.degreeOneInfiniteEquiv hF hd
  · change KPTraceSmoothing _ (fun y : P =>
      ∏ i : J, C.degreeOneCoverTest a (kpSquareFamily mL bb 1) i.val (y i))
    rw [congrFun hb_eq 1]
    exact KPTraceSmoothing.transport C.degreeOneInfiniteEquiv
      (kpTraceSmoothing_smoothCompactKernel _ _) _

variable [CompactSpace (AdeleQuotient K)]

/-- The archimedean power assertion for Kazhdan–Patterson covers of degree one, with arbitrary
prescribed Haar measures on the two families of centres. -/
theorem exists_degreeOneMatchedPowers (S : KPLinearIndex K r) :
  letI := C.topology
  letI := C.group
  ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Subgroup.center (D).cocycle.Extension →* ℂˣ),
    S.val.HasCentralCharacter χ →
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
  ∀ (ξ : ∀ w, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w, Subgroup.center ((B) w) →* ℂˣ),
    C.PlaceCharacters χ Ω ξ η →
  ∀ [∀ w, MeasurableSpace (Subgroup.center ((L) w))] [∀ w, BorelSpace (Subgroup.center ((L) w))]
    [∀ w, MeasurableSpace (Subgroup.center ((B) w))] [∀ w, BorelSpace (Subgroup.center ((B) w))]
    (m : ∀ w, Measure (Subgroup.center ((L) w))) (p : ∀ w, Measure (Subgroup.center ((B) w)))
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    [Fintype J] [∀ w, MeasurableSpace ((B) w)] [∀ w, BorelSpace ((B) w)]
    [MeasurableSpace P] [BorelSpace P],
  ∃ (μ : ∀ w, Measure ((B) w)) (β : Measure P)
    (g : ℕ → SmoothCompactKernel K (r+1)) (f : ℕ → ∀ w, (L) w → ℂ) (U : ℕ → ∀ w, (B) w → ℂ)
    (a b : ℝ),
    (∀ w, (μ w).IsHaarMeasure) ∧ β.IsHaarMeasure ∧ C.MatchedPowers S β m p ξ η μ g f U a b := by
  let := C.topology
  have := C.group
  intro χ Ω _ hΩ ξ η hplace _ _ _ _ m p _ _ _ _ _ _ _
  obtain ⟨_, _, _, _, _, _, _⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let μ : ∀ w : V, Measure ((B) w) := fun _ => haar
  have hμ : ∀ w, (μ w).IsHaarMeasure := fun _ => by unfold μ; infer_instance
  let mL : ∀ v : I, Measure (GeneralLinear (r+1) v.Completion) :=
    fun v => (μ (.inr v)).map (C.degreeOneLocalEquiv (.inr v))
  have : ∀ v, (mL v).IsHaarMeasure := fun v => (C.degreeOneLocalEquiv (.inr v)).isHaarMeasure_map _
  obtain ⟨bb, hb, hlin⟩ := exists_kpSquarePowers mL S
  choose a ha he using fun v : I => exists_kpTrace_cover_rescaling
    (C.degreeOneLocalEquiv (.inr v)).toMulEquiv (C.degreeOneLocalEquiv (.inr v)).toHomeomorph.isHomeomorph
    (p (.inr v)) (m (.inr v))
  let f := kpSquareFamily mL bb
  refine ⟨μ, (leftHaarMeasure K (r+1)).map C.degreeOneInfiniteEquiv, kpSquarePowerKernel mL hb, f,
    fun j => C.degreeOneCoverTest a (f j), _, _, hμ, C.degreeOneInfiniteEquiv.isHaarMeasure_map _,
    hlin, C.degreeOne_coverPowers mL hb hlin.1 a ha, fun k => ?_⟩
  refine ⟨fun v => C.degreeOne_localTest a (f (2*k+1)) v (kpSquareFamily_test mL (b := bb) _ v).1
    (kpSquareFamily_test mL (b := bb) _ v).2, ?_, kpSquareFamily_smooth mL hb _, fun v => ?_,
    kpSquareFamily_realizes mL hb _⟩
  · refine kpTraceInfiniteMatch.of_trivial_sign C _ _ (Or.inl odd_one) fun x _ v => ?_
    have hv := he v (η (.inr v)) (ξ (.inr v)) (PlaceCharacters.degreeOne_center C hplace hΩ v)
      (f (2*k+1) (.inr v))
    change kpTracePlaceMatch D (.inr v) x _
      (centerAverage (m (.inr v)) (ξ (.inr v)) (f (2*k+1) (.inr v)))
      (centerAverage (p (.inr v)) (η (.inr v)) ((a v : ℂ) •
        (f (2*k+1) (.inr v) ∘ (C.degreeOneLocalEquiv (.inr v)).toMulEquiv)))
    rw [hv]
    exact C.degreeOne_placeMatch x v _
  · have hne : (a v : ℂ) ≠ 0 := by exact_mod_cast (ha v).ne'
    refine ⟨kpLocalSquare v (mL v) (bb v) ∘ projection ((D).localCocycle (.inr v)),
      kpLocalSquarePower v (mL v) (bb v) (2*k) ∘ projection ((D).localCocycle (.inr v)),
      C.degreeOne_inputAt v (isSmoothInfiniteLocalTest_kpLocalSquare _ (hb v))
        (kpLocalSquare v (mL v) (bb v)).continuous (kpLocalSquare v (mL v) (bb v)).hasCompactSupport,
      C.degreeOne_inputAt v (isSmoothInfiniteLocalTest_kpLocalSquarePower _ (hb v) _)
        (kpLocalSquarePower v (mL v) (bb v) (2*k)).continuous
        (kpLocalSquarePower v (mL v) (bb v) (2*k)).hasCompactSupport,
      (a v : ℂ)⁻¹, inv_ne_zero hne, fun y => ?_⟩
    refine (convolutionIntegral_comp_continuousMulEquiv (C.degreeOneLocalEquiv (.inr v))
      (μ (.inr v)) (kpLocalSquare v (mL v) (bb v)) (kpLocalSquarePower v (mL v) (bb v) (2*k)) y).trans ?_
    change _ = (a v : ℂ)⁻¹ * ((a v : ℂ) *
      (kpLocalSquarePower v (mL v) (bb v) (2*k+1) : _ → ℂ) (C.degreeOneLocalEquiv (.inr v) y))
    rw [inv_mul_cancel_left₀ hne, kpLocalSquarePower_succ]

end KPTraceCoverData
end Langlands.KazhdanPatterson
