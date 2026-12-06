import Langlands.Representation.Homological.GroupCohomologyInvariantResolution
import Langlands.Shimura.Unitary.HarrisNormalizedSmoothTransport
import Langlands.Shimura.Unitary.HarrisUnitaryBallCutoff

/-! # The smooth de Rham resolution at a normalized Harris level -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra _root_.CategoryTheory CategoryTheory.Limits KottwitzReal
  Langlands.Analysis Langlands.Cohomology Langlands.QuotientIntegration groupCohomology
open scoped Classical ContDiff

section Sections

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "σℝ" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "G₁" => normOne σ
local notation "Gᵘ" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished

/-- The normalized sections functor applies a representation map at every level point. -/
def normalizedTransportFunctor (U : CompactOpenLevel Gf) : Rep ℂ (Gᵘ × Gℚ) ⥤ Rep ℂ Gℚ where
  obj P := (D.normalizedTransport C U P.ρ).sections
  map {P Q} f := Rep.ofHom
    ⟨LinearMap.pi (fun s => f.hom.toLinearMap ∘ₗ LinearMap.proj s), fun γ => by
      apply LinearMap.ext
      intro x
      funext s
      exact LinearMap.congr_fun
        (f.hom.isIntertwining' (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ).1
          (γ⁻¹ • s : D.NormalizedLevelSet U).1, γ)) (x (γ⁻¹ • s))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- The value of the map on normalized sections is the pointwise image. -/
theorem normalizedTransportFunctor_map_apply (U : CompactOpenLevel Gf)
    {P Q : Rep ℂ (Gᵘ × Gℚ)} (f : P ⟶ Q) (x : (D.normalizedTransportFunctor C U).obj P)
    (s : D.NormalizedLevelSet U) : ((D.normalizedTransportFunctor C U).map f x) s = f (x s) := rfl

instance normalizedTransportFunctor_preservesZeroMorphisms (U : CompactOpenLevel Gf) :
    (D.normalizedTransportFunctor C U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- Short exactness of representations on the fibers gives short exactness on sections. -/
theorem normalizedTransportFunctor_shortExact (U : CompactOpenLevel Gf)
    {S : ShortComplex (Rep ℂ (Gᵘ × Gℚ))} (hS : S.ShortExact) :
    (S.map (D.normalizedTransportFunctor C U)).ShortExact := by
  let F := D.normalizedTransportFunctor C U
  let H := forget₂ (Rep ℂ (Gᵘ × Gℚ)) (ModuleCat ℂ)
  let J := forget₂ (Rep ℂ Gℚ) (ModuleCat ℂ)
  have he := (ShortComplex.moduleCat_exact_iff (S.map H)).mp (hS.exact.map H)
  have hf := (Rep.mono_iff_injective S.f).mp hS.mono_f
  have hg := (Rep.epi_iff_surjective S.g).mp hS.epi_g
  refine {
    exact := J.reflects_exact_of_faithful _ ((ShortComplex.moduleCat_exact_iff _).mpr ?_)
    mono_f := (Rep.mono_iff_injective (F.map S.f)).mpr ?_
    epi_g := (Rep.epi_iff_surjective (F.map S.g)).mpr ?_ }
  · intro x hx
    have hx' (s : D.NormalizedLevelSet U) : (H.map S.g) (x s) = 0 := congrFun hx s
    choose y hy using fun s => he (x s) (hx' s)
    exact ⟨y, funext hy⟩
  · intro x y h
    exact funext fun s => hf (congrFun h s)
  · intro x
    choose y hy using fun s : D.NormalizedLevelSet U => hg (x s)
    exact ⟨y, funext hy⟩

/-- The finite double-coset maps form an endomorphism of normalized section formation. -/
def normalizedTransportFunctorHecke (U : CompactOpenLevel Gf) (g : Gf) :
    D.normalizedTransportFunctor C U ⟶ D.normalizedTransportFunctor C U where
  app P := D.normalizedTransportHecke C U P.ρ g
  naturality {P Q} f := by
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    funext s
    exact D.normalizedLevelHecke_pointwise U g (fun _ => f.hom.toLinearMap) x s

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
/-- On the rational stabilizer the real transition is the chart's conjugated unitary embedding. -/
theorem normalizedRealTransition_chart (U : CompactOpenLevel Gf) (s : D.NormalizedRealSign)
    (g : Gf) (γ : D.rationalChartSubgroup U g) :
    D.normalizedRealTransition C (D.normalizedRationalDiagonal γ.val).1 s =
      D.chartUnitaryMap C U (C.realSimilitudesHomeomorph s.out.val) g γ := by
  have hγ : γ.val ∈ MulAction.stabilizer Gℚ (D.normalizedLevelPoint U (s.out, g)) := by
    rw [D.stabilizer_normalizedLevelPoint C U]
    exact γ.property
  have hfix : γ.val • D.normalizedLevelPoint U (s.out, g) =
      D.normalizedLevelPoint U (s.out, g) := MulAction.mem_stabilizer_iff.mp hγ
  have hs : (D.normalizedRationalDiagonal γ.val).1 • s = s := by
    have h := congrArg (fun z : D.NormalizedLevelSet U => z.1) hfix
    change (D.normalizedRationalDiagonal γ.val).1 • QuotientGroup.mk s.out =
      QuotientGroup.mk s.out at h
    simpa only [QuotientGroup.out_eq'] using h
  apply (σℝ).unitaryInclusion_injective
  rw [D.normalizedRealTransition_inclusion, hs, D.normalizedRationalDiagonal_real_of_mem C U g
      γ.val γ.property.1, C.realSimilitudesHomeomorph_diagonal, D.chartUnitaryMap_inclusion]

end Sections

section Ball

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "σ" => D.rationalInvolution
local notation "Gℚ" => (σ).similitudes
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "G₁" => normOne σ
local notation "Gᵘ" => HarrisUnitaryGroup (r + 1) (E →+* ℝ) C.distinguished
local notation "Ub" => harrisNegativeBallSet r
local notation "hB" => isOpen_harrisNegativeBallSet r

attribute [local instance] normalizedBallMulAction

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [FiniteDimensional ℂ W]

/-- The closed-form inclusion and exterior derivative on the Harris ball. -/
def normalizedBallFormShortComplex (τ : Representation ℂ Gℚ W) (i : ℕ) :
    ShortComplex (Rep ℂ (Gᵘ × Gℚ)) := by
  let τ₀ : Representation ℂ (Gᵘ × Gℚ) W := τ.comp (MonoidHom.snd Gᵘ Gℚ)
  let hMap (a : Gᵘ × Gℚ) := contDiffOn_harrisBallMap a.1
  let hVal (a : Gᵘ × Gℚ) (z : HarrisNegativeBall r) :
      harrisBallMap a.1 z.val = (a • z).val := harrisBallMap_val a.1 z
  exact ShortComplex.mk (closedFormInclusion τ₀ hB hMap hVal i)
    (formDerivativeHom τ₀ hB hMap hVal i)
    (closedFormInclusion_comp_formDerivativeHom τ₀ hB hMap hVal i)

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] [Module.Finite ℚ A] in
include C in
private theorem ballFormShortComplex_shortExact (τ : Representation ℂ Gℚ W) (i : ℕ) :
    (D.normalizedBallFormShortComplex C τ i).ShortExact := by
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  exact formResolution_shortExact (τ.comp (MonoidHom.snd Gᵘ Gℚ)) hB
    (fun a => contDiffOn_harrisBallMap a.1) (fun a z => harrisBallMap_val a.1 z)
    (convex_harrisNegativeBallSet r) (harrisBallOrigin r).property i

set_option maxHeartbeats 500000 in
include C in
private theorem isZero_normalizedFormFiber (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (τ : Representation ℂ Gℚ W) (x : G₁ × Gf) (i j : ℕ) :
    IsZero (groupCohomology ((D.normalizedFormTransport C U τ i).fiber
      (D.normalizedLevelPoint U x)) (j + 1)) := by
  let : Fintype (E →+* ℝ) := Fintype.ofFinite _
  let y := D.normalizedLevelPoint U x
  let s : D.NormalizedRealSign := y.1
  let t := C.realSimilitudesHomeomorph s.out.val
  let Γ := D.rationalChartSubgroup U x.2
  let Δ := D.chartUnitaryLattice C U t x.2
  let : DiscreteTopology Δ := D.discreteTopology_chartUnitaryLattice C U t x.2
  let : CompactSpace (LeftQuotient Δ) := D.compactSpace_chartUnitaryLattice C hD U s.out x.2
  let H := MulAction.stabilizer Gℚ y
  let e₀ : H ≃* Γ := MulEquiv.subgroupCongr (D.stabilizer_normalizedLevelPoint C U x)
  let e₁ : Γ ≃* Δ := MonoidHom.ofInjective (D.chartUnitaryMap_injective C U t x.2)
  let e : H ≃* Δ := e₀.trans e₁
  let τΔ : Representation ℂ Δ W := τ.comp (Γ.subtype.comp e₁.symm.toMonoidHom)
  let hΔ (a : Δ) : ContDiffOn ℝ ∞ (harrisBallMap (a : Gᵘ)) Ub :=
    contDiffOn_harrisBallMap (a : Gᵘ)
  let hVal (a : Δ) (z : HarrisNegativeBall r) :
      harrisBallMap (a : Gᵘ) z.val = (a • z).val := harrisBallMap_val (a : Gᵘ) z
  let R : Rep ℂ Δ := Rep.of (formRep τΔ hB hΔ hVal i)
  let M : Rep ℂ H := (D.normalizedFormTransport C U τ i).fiber y
  have hw : Nonempty (SmoothOrbitCutoff Δ Ub) := nonempty_harrisBallOrbitCutoff Δ
  obtain ⟨w⟩ := hw
  have hR : IsZero (groupCohomology R (j + 1)) :=
    groupCohomology_isZero_formRep τΔ hB hΔ hVal w i j
  let idForm := LinearEquiv.refl ℂ (smoothSections Ub ((Fin r → ℂ) [⋀^Fin i]→L[ℝ] W))
  change IsZero (groupCohomology M (j + 1))
  refine hR.of_iso (groupCohomology.mapIso (B := M) (A := R) e idForm ?_ (j + 1))
  intro γ
  have he : (e γ : Gᵘ) =
      D.normalizedRealTransition C (D.normalizedRationalDiagonal γ.val).1 s := by
    change D.chartUnitaryMap C U t x.2 (e₀ γ) = _
    exact (D.normalizedRealTransition_chart C U s x.2 (e₀ γ)).symm
  have hγ : (e₁.symm (e γ) : Gℚ) = γ.val := by
    change (e₁.symm (e₁ (e₀ γ)) : Gℚ) = γ.val
    exact congrArg (fun z : Γ => z.val) (e₁.symm_apply_apply (e₀ γ))
  apply LinearMap.ext
  intro α
  apply Subtype.ext
  let τ₀ : Representation ℂ (Gᵘ × Gℚ) W := τ.comp (MonoidHom.snd Gᵘ Gℚ)
  let a : Gᵘ × Gℚ :=
    (D.normalizedRealTransition C (D.normalizedRationalDiagonal γ.val).1 s, γ.val)
  change formAction τ₀ Ub (fun b => harrisBallMap b.1) a α.val =
    formAction τΔ Ub (fun b => harrisBallMap (b : Gᵘ)) (e γ) α.val
  unfold formAction coefficientCLM
  have hc : τ₀ a = τΔ (e γ) := congrArg τ hγ.symm
  have ha : a.1 = (e γ : Gᵘ) := he.symm
  simp only [hc, Prod.fst_inv, Subgroup.coe_inv, ha]

include C in
private theorem isZero_normalizedFormSections (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (τ : Representation ℂ Gℚ W) (i j : ℕ) :
    IsZero (groupCohomology (D.normalizedFormTransport C U τ i).sections (j + 1)) := by
  let : Finite (D.NormalizedChartIndex U) := D.finite_normalizedChartIndex C hD U
  let a (c : D.NormalizedChartIndex U) := D.normalizedLevelPoint U c.out
  let M := D.normalizedFormTransport C U τ i
  let e := LinearMap.pi fun c => (M.cohomologyEval (a c) (j + 1)).hom
  have he : Function.Injective e := (M.cohomologyEval_pi_bijective a
    (D.normalizedLevelPoint_cover U) (D.normalizedLevelPoint_separate U) (j + 1)).1
  let (c : D.NormalizedChartIndex U) : Subsingleton (groupCohomology (M.fiber (a c)) (j + 1)) :=
    ModuleCat.isZero_iff_subsingleton.mp (D.isZero_normalizedFormFiber C hD U τ c.out i j)
  exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y => he (Subsingleton.elim (e x) (e y))⟩

/-- The pointwise smooth de Rham complexes form an invariant resolution at the normalized level. -/
def normalizedSmoothResolution (hD : D.IsDivision) (U : CompactOpenLevel Gf)
    (τ : Representation ℂ Gℚ W) : GroupCohomologyInvariantResolution ℂ Gℚ := by
  let S (i : ℕ) := (D.normalizedBallFormShortComplex C τ i).map (D.normalizedTransportFunctor C U)
  exact {
    cycles := fun i => (S i).X₁
    terms := fun i => (S i).X₂
    inclusion := fun i => (S i).f
    differential := fun i => (S i).g
    zero := fun i => (S i).zero
    shortExact := fun i => D.normalizedTransportFunctor_shortExact C U
      (D.ballFormShortComplex_shortExact C τ i)
    acyclic := D.isZero_normalizedFormSections C hD U τ }

end Ball

end Langlands.Shimura.CentralSimpleUnitaryData
