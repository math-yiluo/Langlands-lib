import Langlands.Shimura.PEL.HarrisTaylorCMActualDegreeConcentrationStatement
import Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaRealReductionProof
import Langlands.Shimura.PEL.HarrisTaylorCMCentralWeightsProof
import Langlands.Representation.Archimedean.SpecialUnitaryRegularVanishingProof
import Langlands.Representation.Archimedean.RelativeCohomologyRestriction
import Langlands.Shimura.Unitary.SimilitudePairChart
import Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact
import Langlands.Shimura.Unitary.HarrisCentralPairCompatibility
import Langlands.Shimura.Coefficients.SimilitudeExponentialJet
import Langlands.Shimura.Unitary.RationalScalarExtension

/-! # Degree concentration on the actual archimedean similitude pair

This file proves `CMHarrisActualDegreeConcentrationStatement`
(`cmHarrisActualDegreeConcentration`) by transporting a `(𝔤, K_∞)`-module of the actual pair
`D.archimedeanPair C` and its coefficient system along the chart isomorphisms
`D.archimedeanCentralizerChartEquiv C` and `D.complexLieChartEquiv C` to the matrix pair
`harrisPair`, where the Library's `cmHarrisMatsushimaRealReduction` and
`specialUnitaryRegularVanishing` apply.

See `HarrisTaylorCMActualDegreeConcentrationProof.md`.
-/

noncomputable section

open scoped TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

/-! ### Curves in the chart -/

section Curves

open scoped Matrix.Norms.Operator

omit [NumberField E] in
private theorem matrix_hasDerivAt_iff {m : ℕ} (f : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (X : Matrix (Fin m) (Fin m) ℂ) :
    HasDerivAt f X 0 ↔ ∀ a b, HasDerivAt (fun t => f t a b) (X a b) 0 := by
  constructor
  · intro h a b
    let Lab := (Matrix.entryLinearMap ℝ ℂ a b).toContinuousLinearMap
    exact Lab.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  · intro h
    let e : (Fin m → Fin m → ℂ) ≃L[ℝ] Matrix (Fin m) (Fin m) ℂ :=
      (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
    have he : HasDerivAt (fun t a b => f t a b) (fun a b => X a b) (0 : ℝ) :=
      hasDerivAt_pi.mpr fun a => hasDerivAt_pi.mpr (h a)
    exact e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The image in the matrix chart of the exponential curve `t ↦ exp(tX)` of `GG(ℝ)` is a
tangent curve of the Harris matrix group with tangent vector the chart image of `1 ⊗ X`. -/
theorem isHarrisTangent_realSimilitudesEquiv_pointsExp (X : D.realLieAlgebra) :
    IsHarrisTangent n (E →+* ℝ) C.distinguished
      (fun t => C.realSimilitudesEquiv D.totallyRealBasis (D.pointsExp C (t • X)))
      (D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] X)) := by
  have : Fintype (E →+* ℝ) := Fintype.ofFinite _
  refine ⟨?_, ?_, ?_⟩
  · show C.realSimilitudesEquiv D.totallyRealBasis (D.pointsExp C ((0 : ℝ) • X)) = 1
    rw [zero_smul, CentralSimpleUnitaryData.pointsExp_zero]
    exact map_one _
  · rw [CentralSimpleUnitaryData.complexLieChartEquiv_tmul, one_smul,
      HarrisLieAlgebra.factor_mk]
    let ν := (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
    have hs : ∀ t : ℝ, AlgebraInvolution.lieScalar (t • X).2 = t * ν X := by
      intro t
      rw [← (D.rationalInvolution.baseChange ℝ).lieMultiplier_eq D.injective_algebraMap_real
        (t • X) (AlgebraInvolution.add_apply_eq_lieScalar (t • X).2), map_smul, smul_eq_mul]
    have hd : HasDerivAt (fun t : ℝ => Real.exp (t * ν X)) (ν X) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ν X)).exp
    convert hd.ofReal_comp using 1
    funext t
    rw [← hs t]
    rfl
  · intro i a b
    rw [CentralSimpleUnitaryData.complexLieChartEquiv_tmul, one_smul,
      HarrisLieAlgebra.matrices_mk]
    have he := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (D.realMatrixEquiv C X) (0 : ℝ)
    rw [zero_smul, NormedSpace.exp_zero, mul_one] at he
    let Lab : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℂ :=
      LinearMap.toContinuousLinearMap
        ((Matrix.entryLinearMap ℝ ℂ a b).comp
          (LinearMap.proj (R := ℝ) (φ := fun _ : E →+* ℝ => Matrix (Fin n) (Fin n) ℂ) i))
    have h2 := Lab.hasFDerivAt.comp_hasDerivAt (0 : ℝ) he
    convert h2 using 1
    · funext t
      change (D.realMatrixEquiv C (D.realExp C (t • X))) i a b =
        (NormedSpace.exp (t • D.realMatrixEquiv C X)) i a b
      rw [CentralSimpleUnitaryData.realMatrixEquiv_realExp, map_smul]
    · rfl

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The tangent relation of `D.archimedeanPair C` is `D.archimedeanTangent C`. -/
theorem archimedeanPair_isTangent_iff (γ : ℝ → D.archimedeanCentralizer C)
    (x : D.complexLieAlgebra) :
    (D.archimedeanPair C).IsTangent γ x ↔ D.archimedeanTangent C γ x := Iff.rfl

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- A tangent curve of the matrix pair `harrisPair`, pulled back along the chart isomorphism
`K_∞ ≃ harrisKInfinity`, is a tangent curve of the actual pair with the pulled-back tangent
vector. -/
theorem archimedeanTangent_chartEquiv_symm
    {γ : ℝ → harrisKInfinity n (E →+* ℝ) C.distinguished} {x : HarrisLieAlgebra n (E →+* ℝ)}
    (h : (harrisPair n (E →+* ℝ) C.distinguished).IsTangent γ x) :
    (D.archimedeanPair C).IsTangent
      (fun t => (D.archimedeanCentralizerChartEquiv C).symm (γ t))
      ((D.complexLieChartEquiv C).symm x) := by
  rw [archimedeanPair_isTangent_iff]
  have : Fintype (E →+* ℝ) := Fintype.ofFinite _
  have hcomp := harrisPair_isCompatible (n := n) (I := E →+* ℝ) (d := C.distinguished)
  have h0 : γ 0 = 1 := hcomp.tangent_zero γ x h
  have hx : x ∈ harrisRealForm n (E →+* ℝ) C.distinguished := hcomp.tangent_mem_realForm γ x h
  have ht : IsHarrisTangent n (E →+* ℝ) C.distinguished
      (fun t => (γ t : HarrisRealGroup n (E →+* ℝ) C.distinguished)) x := h
  rw [← D.complexLieChartEquiv_image_realForm C] at hx
  obtain ⟨_, ⟨X, rfl⟩, hX⟩ := hx
  subst hX
  refine ⟨?_, X, LieEquiv.symm_apply_apply _ _, fun ℓ => ?_⟩
  · show (D.archimedeanCentralizerChartEquiv C).symm (γ 0) = 1
    rw [h0, map_one]
  have hM : HasDerivAt (fun t => (((γ t : HarrisRealGroup n (E →+* ℝ) C.distinguished).val.1 :
      ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)ˣ) : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ))
      (D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] X)).matrices 0 :=
    hasDerivAt_pi.mpr fun i => (matrix_hasDerivAt_iff _ _).mpr fun a b => ht.2.2 i a b
  let e := D.realMatrixEquiv C
  let ℓ' : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (ℓ ∘ₗ e.symm.toLinearEquiv.toLinearMap)
  have h2 := ℓ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hM
  convert h2 using 1
  · funext t
    rfl
  · rw [CentralSimpleUnitaryData.complexLieChartEquiv_tmul, one_smul,
      HarrisLieAlgebra.matrices_mk]
    change ℓ X = ℓ (e.symm (e X))
    rw [AlgEquiv.symm_apply_apply]

end Curves

/-! ### Topology of the chart -/

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The chart isomorphism `K_∞ ≃ harrisKInfinity` is continuous. -/
theorem continuous_archimedeanCentralizerChartEquiv :
    Continuous (D.archimedeanCentralizerChartEquiv C) :=
  continuous_induced_rng.mpr ((D.realChartHomeomorph C).continuous.comp continuous_subtype_val)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The inverse chart isomorphism `harrisKInfinity ≃ K_∞` is continuous. -/
theorem continuous_archimedeanCentralizerChartEquiv_symm :
    Continuous (D.archimedeanCentralizerChartEquiv C).symm :=
  continuous_induced_rng.mpr
    ((D.realChartHomeomorph C).symm.continuous.comp continuous_subtype_val)

/-! ### Transport of `(𝔤, K_∞)`-modules -/

section Modules

variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ρinf : Representation ℂ (D.archimedeanCentralizer C) V}
  {πinf : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The chart transport of a `(𝔤, K_∞)`-module of the actual pair is a `(𝔤, K_∞)`-module of the
matrix pair. -/
theorem isGKModule_chart (h : (D.archimedeanPair C).IsGKModule ρinf πinf) :
    (harrisPair n (E →+* ℝ) C.distinguished).IsGKModule
      (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom)
      (πinf.comp (D.complexLieChartEquiv C).symm.toLieHom) := by
  obtain ⟨hfin, hcont, htan, hcov⟩ := h
  refine ⟨fun v => ?_, fun v ℓ => ?_, fun γ x hγ v ℓ => ?_, fun k x v => ?_⟩
  · have hspan : FiniteVectors.orbitSpan
        (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom) v =
        FiniteVectors.orbitSpan ρinf v := by
      unfold FiniteVectors.orbitSpan
      congr 1
      exact (D.archimedeanCentralizerChartEquiv C).symm.surjective.range_comp
        (fun k => ρinf k v)
    unfold FiniteVectors.IsFiniteVector
    rw [hspan]
    exact hfin v
  · exact (hcont v ℓ).comp (continuous_archimedeanCentralizerChartEquiv_symm D C)
  · exact htan _ _ (archimedeanTangent_chartEquiv_symm D C hγ) v ℓ
  · change ρinf ((D.archimedeanCentralizerChartEquiv C).symm k)
        (πinf ((D.complexLieChartEquiv C).symm x) v) =
      πinf ((D.complexLieChartEquiv C).symm ((harrisPair n (E →+* ℝ) C.distinguished).ad k x))
        (ρinf ((D.archimedeanCentralizerChartEquiv C).symm k) v)
    rw [hcov]
    congr 2
    apply (D.complexLieChartEquiv C).injective
    change D.complexLieChartEquiv C _ = D.complexLieChartEquiv C _
    rw [LieEquiv.apply_symm_apply, D.complexLieChartEquiv_archimedeanAdjoint C,
      MulEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The chart transport of an irreducible `(𝔤, K_∞)`-module is irreducible. -/
theorem isIrreducibleGKModule_chart (h : IsIrreducibleGKModule ρinf πinf) :
    IsIrreducibleGKModule
      (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom)
      (πinf.comp (D.complexLieChartEquiv C).symm.toLieHom) := by
  refine ⟨h.1, fun W hK hL => h.2 W (fun k w hw => ?_) (fun X w hw => ?_)⟩
  · have hk := hK (D.archimedeanCentralizerChartEquiv C k) w hw
    simpa using hk
  · have hx := hL (D.complexLieChartEquiv C X) w hw
    simpa using hx

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The chart transport of an admissible `(𝔤, K_∞)`-module is admissible. -/
theorem isAdmissibleGKModule_chart (h : IsAdmissibleGKModule ρinf) :
    IsAdmissibleGKModule
      (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom) := by
  intro d τ hτ
  have heq : gkIntertwiners (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom)
      d τ = gkIntertwiners ρinf d (τ.comp (D.archimedeanCentralizerChartEquiv C).toMonoidHom) := by
    ext T
    constructor
    · intro hT k x
      have hk := hT (D.archimedeanCentralizerChartEquiv C k) x
      simpa using hk
    · intro hT k x
      have hk := hT ((D.archimedeanCentralizerChartEquiv C).symm k) x
      simpa using hk
  rw [heq]
  exact h d _ (hτ.comp (continuous_archimedeanCentralizerChartEquiv D C))

end Modules

/-! ### The chart as a map of pairs -/

/-- The chart isomorphisms as a map from the actual pair `D.archimedeanPair C` to `harrisPair`. -/
def archimedeanPairChartHom :
    (D.archimedeanPair C).RelativePairHom (harrisPair n (E →+* ℝ) C.distinguished) where
  groupHom := (D.archimedeanCentralizerChartEquiv C).toMonoidHom
  lieHom := (D.complexLieChartEquiv C).toLieHom
  map_kAlgebra X hX := by
    have hmem : D.complexLieChartEquiv C X ∈ (D.complexArchimedeanCentralizerLie C).map
        (D.complexLieChartEquiv C : D.complexLieAlgebra →ₗ⁅ℂ⁆ HarrisLieAlgebra n (E →+* ℝ)) :=
      (LieSubalgebra.mem_map _ _ _).mpr ⟨X, hX, rfl⟩
    rw [D.complexLieChartEquiv_map_centralizer C] at hmem
    exact hmem
  map_ad k X := D.complexLieChartEquiv_archimedeanAdjoint C k X

/-- The inverse chart isomorphisms as a map from `harrisPair` to the actual pair. -/
def archimedeanPairChartInv :
    (harrisPair n (E →+* ℝ) C.distinguished).RelativePairHom (D.archimedeanPair C) where
  groupHom := (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom
  lieHom := (D.complexLieChartEquiv C).symm.toLieHom
  map_kAlgebra X hX := by
    have hmem : X ∈ (D.complexArchimedeanCentralizerLie C).map
        (D.complexLieChartEquiv C : D.complexLieAlgebra →ₗ⁅ℂ⁆ HarrisLieAlgebra n (E →+* ℝ)) := by
      rw [D.complexLieChartEquiv_map_centralizer C]
      exact hX
    obtain ⟨Y, hY, hYX⟩ := (LieSubalgebra.mem_map _ _ _).mp hmem
    rw [← hYX]
    change (D.complexLieChartEquiv C).symm (D.complexLieChartEquiv C Y) ∈ _
    rw [LieEquiv.symm_apply_apply]
    exact hY
  map_ad k X := by
    apply (D.complexLieChartEquiv C).injective
    change D.complexLieChartEquiv C ((D.complexLieChartEquiv C).symm
        ((harrisPair n (E →+* ℝ) C.distinguished).ad k X)) =
      D.complexLieChartEquiv C ((D.archimedeanPair C).ad
        ((D.archimedeanCentralizerChartEquiv C).symm k) ((D.complexLieChartEquiv C).symm X))
    rw [D.complexLieChartEquiv_archimedeanAdjoint C, LieEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply, LieEquiv.apply_symm_apply]

/-! ### The coefficient system in the chart -/

section Coefficients

variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- The matrix-chart coefficient representation `cmHarrisRealCoefficientRep` at the chart
image of `g ∈ GG(ℝ)` is the action `D.coefficientRepresentation ρ g` of `g` on `ℂ ⊗_K W`. -/
theorem cmHarrisRealCoefficientRep_realSimilitudesEquiv (g : D.rationalInvolution.Points ℝ) :
    cmHarrisRealCoefficientRep D C ρ (C.realSimilitudesEquiv D.totallyRealBasis g) =
      D.coefficientRepresentation ρ g := by
  have hR : (Complex.ofRealAm.restrictScalars ℚ : ℝ →ₐ[ℚ] ℂ) =
      (Algebra.ofId ℝ ℂ).restrictScalars ℚ := by
    ext x
    rfl
  have hT := AlgebraInvolution.baseChangeTowerSimilitudes_toMonoidHom_eq_towerPoints
    (L := K) (S := ℂ) (σ := D.rationalInvolution)
  apply LinearMap.ext
  intro y
  rw [CentralSimpleUnitaryData.coefficientRepresentation_apply]
  change ρ.act ℂ
    ((AlgebraInvolution.baseChangeTowerSimilitudes K ℂ D.rationalInvolution).toMonoidHom
    (D.rationalInvolution.pointsMap (Complex.ofRealAm.restrictScalars ℚ)
      ((C.realSimilitudesEquiv D.totallyRealBasis).symm
        (C.realSimilitudesEquiv D.totallyRealBasis g)))) y = _
  rw [show (C.realSimilitudesEquiv D.totallyRealBasis).symm
      (C.realSimilitudesEquiv D.totallyRealBasis g) = g from
      (C.realSimilitudesEquiv D.totallyRealBasis).symm_apply_apply g, hT, hR]
  rfl

variable [Module.Finite ℚ A]

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- For a Harris differential `ξ` of the matrix-chart coefficient representation, the Lie action
`D.coefficientLie ρ` of `𝔤_ℂ` on `ℂ ⊗_K W` is `ξ` composed with the chart `𝔤_ℂ ≃ HarrisLieAlgebra`.
Both are the derivative of the same representation along the exponential curves. -/
theorem coefficientLie_eq_of_isHarrisDifferential
    {ξ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W)}
    (hξ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) ξ)
    (x : D.complexLieAlgebra) :
    D.coefficientLie ρ x = ξ (D.complexLieChartEquiv C x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z X =>
    have h1 : z ⊗ₜ[ℝ] X = z • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, map_smul, map_smul, map_smul]
    congr 1
    apply LinearMap.ext
    intro w
    rw [← sub_eq_zero]
    apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
    intro ℓ
    rw [map_sub, sub_eq_zero]
    have hA := D.hasDerivAt_pair_coefficientRepresentation_pointsExp C ρ X ℓ w
    have hB := hξ _ _ (isHarrisTangent_realSimilitudesEquiv_pointsExp D C X) w ℓ
    simp only [cmHarrisRealCoefficientRep_realSimilitudesEquiv] at hB
    exact hA.unique hB

/-- **The cohomology in the chart.** For a Harris differential `ξ` of the matrix-chart coefficient
representation, `H^i(𝔤, K_∞; V ⊗_ℂ (ℂ ⊗_K W))` of the actual pair, with `(ρ_∞, π_∞)` on `V` and
the actual actions `D.coefficientKRepresentation C ρ`, `D.coefficientLie ρ` on `ℂ ⊗_K W`, is
isomorphic to `H^i` of `harrisPair` with the chart transport of `(ρ_∞, π_∞)` and the chart actions
`cmHarrisRealCoefficientRep D C ρ`, `ξ` on `ℂ ⊗_K W`. -/
def tensorCohomologyChartEquiv {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρinf : Representation ℂ (D.archimedeanCentralizer C) V)
    (πinf : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    {ξ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W)}
    (hξ : IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) ξ) (i : ℕ) :
    (D.archimedeanPair C).tensorCohomology ρinf πinf (D.coefficientKRepresentation C ρ)
        (D.coefficientLie ρ) i ≃ₗ[ℂ]
      harrisTensorCohomology
        (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom)
        (πinf.comp (D.complexLieChartEquiv C).symm.toLieHom)
        (cmHarrisRealCoefficientRep D C ρ) ξ i :=
  HarishChandraPair.cohomologyEquivOfSplitProjection (archimedeanPairChartHom D C)
    (fun k => by
      rw [Representation.tprod_apply, Representation.tprod_apply]
      change TensorProduct.map (ρinf k) (D.coefficientRepresentation ρ k.1) =
        TensorProduct.map (ρinf ((D.archimedeanCentralizerChartEquiv C).symm
          (D.archimedeanCentralizerChartEquiv C k)))
          (cmHarrisRealCoefficientRep D C ρ (C.realSimilitudesEquiv D.totallyRealBasis k.1))
      rw [MulEquiv.symm_apply_apply, cmHarrisRealCoefficientRep_realSimilitudesEquiv])
    (fun X => by
      change (πinf X).rTensor (ℂ ⊗[K] W) + (D.coefficientLie ρ X).lTensor V =
        (πinf ((D.complexLieChartEquiv C).symm (D.complexLieChartEquiv C X))).rTensor
            (ℂ ⊗[K] W) +
          (ξ (D.complexLieChartEquiv C X)).lTensor V
      rw [LieEquiv.symm_apply_apply, coefficientLie_eq_of_isHarrisDifferential D C ρ hξ])
    (archimedeanPairChartInv D C)
    (fun k => by
      rw [Representation.tprod_apply, Representation.tprod_apply]
      change TensorProduct.map (ρinf ((D.archimedeanCentralizerChartEquiv C).symm k))
          (cmHarrisRealCoefficientRep D C ρ (k : HarrisRealGroup n (E →+* ℝ) C.distinguished)) =
        TensorProduct.map (ρinf ((D.archimedeanCentralizerChartEquiv C).symm k))
          (D.coefficientRepresentation ρ ((D.archimedeanCentralizerChartEquiv C).symm k).1)
      rw [← cmHarrisRealCoefficientRep_realSimilitudesEquiv D C ρ]
      congr 3
      exact congrArg Subtype.val
        (MulEquiv.apply_symm_apply (D.archimedeanCentralizerChartEquiv C) k).symm)
    (fun X => by
      change (πinf ((D.complexLieChartEquiv C).symm X)).rTensor (ℂ ⊗[K] W) +
          (ξ X).lTensor V =
        (πinf ((D.complexLieChartEquiv C).symm X)).rTensor (ℂ ⊗[K] W) +
          (D.coefficientLie ρ ((D.complexLieChartEquiv C).symm X)).lTensor V
      rw [coefficientLie_eq_of_isHarrisDifferential D C ρ hξ, LieEquiv.apply_symm_apply])
    (fun X => LieEquiv.apply_symm_apply _ X)
    (fun X => by
      change X - (D.complexLieChartEquiv C).symm (D.complexLieChartEquiv C X) ∈ _
      rw [LieEquiv.symm_apply_apply, sub_self]
      exact (D.archimedeanPair C).kAlgebra.zero_mem)
    i

end Coefficients

/-! ### The theorem -/

omit [IsCMField F] [IsScalarTower ℚ F A] in
/-- **Degree concentration on the actual archimedean similitude pair**: the proof of
`CMHarrisActualDegreeConcentrationStatement`. A nonzero class on the actual pair gives one on
`harrisPair` (`tensorCohomologyChartEquiv`), `cmHarrisMatsushimaRealReduction` gives a nonzero
class of `SU(n - 1, 1)` in the same degree, and `specialUnitaryRegularVanishing` with
`p = n - 1` forces the degree to be `p (n - p) = n - 1`. -/
theorem cmHarrisActualDegreeConcentration : CMHarrisActualDegreeConcentrationStatement D C := by
  intro hn K _ _ j W _ _ ρ hρ hreg V _ _ ρinf πinf hgk hirr hadm hunit i hi
  let : Algebra K ℂ := j.toAlgebra
  have : Module.Finite ℚ A := D.finite_rat
  have : Module.Finite K W :=
    Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation.finite_of_isIrreducible ρ
      (AlgebraicClosure K) hρ
  have hcw := cmHarrisCoefficientCentralWeights D C ρ
  obtain ⟨ξ, hξ, -⟩ := hcw
  have hne : Nontrivial (harrisTensorCohomology
      (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom)
      (πinf.comp (D.complexLieChartEquiv C).symm.toLieHom)
      (cmHarrisRealCoefficientRep D C ρ) ξ i) :=
    (tensorCohomologyChartEquiv D C ρ ρinf πinf hξ i).symm.toEquiv.nontrivial
  obtain ⟨X, _, _, ρK, π', Fc, _, _, _, σ', hSU, hirrX, hadmX, hunitX, hσirr, hσreg, hcoh⟩ :=
    cmHarrisMatsushimaRealReduction D C ρ hn hρ hreg i V _ _ ξ (isGKModule_chart D C hgk)
      (isIrreducibleGKModule_chart D C hirr) (isAdmissibleGKModule_chart D C hadm) hunit hξ hne
  by_contra hi'
  have hdeg : (n - 1) * (n - (n - 1)) = n - 1 := by
    rcases n with _ | m
    · rfl
    · rw [Nat.add_sub_cancel, Nat.add_sub_cancel_left, mul_one]
  have hsub := specialUnitaryRegularVanishing n (n - 1) (Nat.sub_le n 1) ρK π' hSU hirrX hadmX
    hunitX σ' hσirr hσreg i (by rw [hdeg]; exact hi')
  exact not_nontrivial_iff_subsingleton.mpr hsub hcoh

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
