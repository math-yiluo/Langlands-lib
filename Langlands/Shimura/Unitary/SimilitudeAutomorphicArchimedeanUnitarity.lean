import Langlands.Global.AdelicL2FiniteVectorSmoothnessProof
import Langlands.Representation.Archimedean.SmoothFunctionalOrbit
import Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact
import Langlands.Shimura.Unitary.SimilitudeAutomorphicUnitaryFactors

/-! # The invariant form of a similitude archimedean tensor factor -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical InnerProductSpace Manifold TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution KottwitzReal Langlands.Archimedean Langlands.Global Langlands.GroupScheme
open Langlands.Automorphic.PlaceComponent RestrictionSplitCentre AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "I" => E →+* ℝ
local notation "d₀" => C.distinguished
local notation "G" => D.rationalGroupScheme
local notation "H" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "z" => D.positiveRealScalarStabilizer C

omit [IsScalarTower ℚ F A] in
set_option maxHeartbeats 850000 in
private theorem exists_compact_mul_positiveScalar (hn : 0 < n) (k : D.archimedeanCentralizer C) :
    ∃ (u : D.archimedeanCentralizer C) (a : positiveRealScalars),
      u.val ∈ D.archimedeanCompact C ∧ k = u * z a := by
  let u₀ := (harrisUnitaryPairProjection n I d₀ hn).groupHom (κ k)
  let u := (κ).symm (harrisUnitaryCompactInclusion n I d₀ u₀)
  let a₀ := harrisAbsMultiplierRoot n I d₀ (κ k).val
  let a : positiveRealScalars := ⟨a₀, Real.sqrt_pos.2 (abs_pos.2 (Units.ne_zero _))⟩
  have hu : κ u = harrisUnitaryCompactInclusion n I d₀ u₀ := (κ).apply_symm_apply _
  have ha : κ (z a) = ⟨harrisSplitCentralScalar n I d₀ a₀,
      harrisSplitCentralScalar_mem n I d₀ a₀⟩ := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      exact (D.realMatrixEquiv C).commutes (a₀ : ℝ)
    · rfl
  refine ⟨u, a, ?_, (κ).injective ?_⟩
  · rw [D.archimedeanCompact_eq_comap C, Subgroup.mem_comap]
    have hchart : D.realChartHomeomorph C u.val = (harrisUnitaryCompactInclusion n I d₀ u₀).val :=
      congrArg Subtype.val hu
    change D.realChartHomeomorph C u.val ∈ _
    rw [hchart, mem_harrisCompactPart_iff]
    exact ⟨(harrisUnitaryCompactInclusion n I d₀ u₀).property, rfl⟩
  · rw [_root_.map_mul, hu, ha]
    exact (harrisKInfinity_compact_mul_scalar n I d₀ hn (κ k)).symm

variable {d N : ℕ} {hG : IsConnectedReductive D.rationalGroupScheme}
  {K₀ : Subgroup (AdelicGroupPoints ℚ D.rationalGroupScheme)}
  {rho : MatrixRepresentation D.rationalGroupScheme (Fin N)}
  {hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom}
  {V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure ℚ D.rationalGroupScheme))}
  {R : D.JointAutomorphicFormsRealization C hG K₀ rho hsmooth V}
  (S : D.AutomorphicTensorFactors C R.toForms)

set_option maxHeartbeats 850000 in
/-- Insert a finite vector into the tensor realization and take its Hilbert class. -/
def AutomorphicTensorFactors.archimedeanHilbertSlice (y : S.finite) : S.archimedean →ₗ[ℂ] H :=
  let e := TensorProduct.comm ℂ S.finite S.archimedean
  let B := (V ⊓ canonicalL2FiniteSubmodule hG K₀).subtype ∘ₗ S.realization.toLinearMap ∘ₗ e.toLinearMap
  tensorSlice B y

set_option maxHeartbeats 2600000 in
/-- The archimedean tensor factor is unitarizable for the actual pair.
The form is the Hilbert inner product on a slice at a nonzero finite vector. -/
theorem AutomorphicTensorFactors.archimedeanUnitarizable
    (hn : 0 < n) (hD : D.IsDivision) (hK₀ : IsMaximalCompactSubgroup ℚ G K₀)
    (hV : Langlands.Analysis.IsIrreducibleSubrepresentation
      (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG) V) :
    (D.archimedeanPair C).IsUnitarizable S.compactAction S.lieAction := by
  have : Nontrivial S.finite := by
    have := S.finiteIrreducible
    by_contra hn'
    have : Subsingleton S.finite := not_nontrivial_iff_subsingleton.mp hn'
    have : Subsingleton (Submodule ℂ S.finite) := (Submodule.subsingleton_iff ℂ).mpr inferInstance
    exact (bot_ne_top : (⊥ : Subrepresentation S.finiteAction) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨y, hy⟩ := exists_ne (0 : S.finite)
  let Fn := V ⊓ canonicalL2FiniteSubmodule hG K₀
  let e := TensorProduct.comm ℂ S.finite S.archimedean
  let B := Fn.subtype ∘ₗ S.realization.toLinearMap ∘ₗ e.toLinearMap
  let b := S.archimedeanHilbertSlice y
  have hB : Function.Injective B := Fn.subtype_injective.comp (S.realization.injective.comp e.injective)
  have hb : Function.Injective b := tensorSlice_injective hB hy
  let w (v : S.archimedean) := S.realization (v ⊗ₜ[ℂ] y)
  have hw (v : S.archimedean) : b v = (w v).val := rfl
  let Rₐ := canonicalL2BoundedRightAction hG
  have hInner (g : AdelicGroupPoints ℚ G) (v v' : H) :
      ⟪Rₐ g v, Rₐ g v'⟫_ℂ = ⟪v, v'⟫_ℂ := inner_canonicalL2RightAction hG g v v'
  let bH : InnerProductSpace.Core ℂ H := InnerProductSpace.toCore
  let form : Langlands.InvariantPositiveForm S.compactAction :=
    { inner := fun v v' => ⟪b v, b v'⟫_ℂ
      conj_inner_symm := fun v v' => bH.conj_inner_symm (b v) (b v')
      re_inner_nonneg := fun v => bH.re_inner_nonneg (b v)
      add_left := fun v v' w' => by rw [map_add, bH.add_left]
      smul_left := fun v v' c => by rw [map_smul, bH.smul_left]
      definite := fun v hv => hb (by rw [map_zero]; exact bH.definite (b v) hv)
      invariant := by
        intro k v v'
        obtain ⟨u, a, hu, hk⟩ := exists_compact_mul_positiveScalar hn k
        have hscalar := (S.positiveRealScalar_trivial hD).1 a
        have hku : S.compactAction k = S.compactAction u := by
          rw [hk, _root_.map_mul, hscalar, mul_one]
        let g := ofInfinite ℚ G (D.infiniteAdelicPointsContinuousEquiv.symm u.val)
        have huAct (x : S.archimedean) : b (S.compactAction u x) = Rₐ g (b x) := by
          obtain ⟨v₀, hv₀, hforms⟩ := R.compactTransport u.val hu (w x)
          have he : w (S.compactAction u x) = v₀ := R.injective (by
            have hinter := S.intertwinesCompact u (x ⊗ₜ[ℂ] y)
            simp only [LinearMap.rTensor_tmul] at hinter
            exact hinter.trans hforms.symm)
          rw [hw, hw, he]
          exact hv₀
        change ⟪b (S.compactAction k v), b (S.compactAction k v')⟫_ℂ = ⟪b v, b v'⟫_ℂ
        rw [hku, huAct, huAct]
        exact hInner g (b v) (b v') }
  refine ⟨form, ?_⟩
  intro X hX v v'
  change X ∈ Set.range (fun Y : D.realLieAlgebra => (1 : ℂ) ⊗ₜ[ℝ] Y) at hX
  obtain ⟨Y, rfl⟩ := hX
  let := fun p : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ p
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup ℚ G hsmooth
  let J := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel ℚ d)
  let Rinf := Rₐ.comp (ofInfinite ℚ G).toMonoidHom
  let Z := D.adelicLieVector C hsmooth Y
  let X := (1 : ℂ) ⊗ₜ[ℝ] Y
  have hZ : D.complexAdelicLieEquiv C hsmooth X = (1 : ℂ) ⊗ₜ[ℝ] Z :=
    D.complexAdelicLieEquiv_tmul C hsmooth 1 Y
  have hLie (x : S.archimedean) : b (S.lieAction X x) = lieDerivative J Rinf Z (b x) := by
    obtain ⟨v₀, hv₀, hforms⟩ := R.lieTransport Z X hZ (w x)
    have he : w (S.lieAction X x) = v₀ := R.injective (by
      have hinter := S.intertwinesLie X (x ⊗ₜ[ℂ] y)
      simp only [LinearMap.rTensor_tmul] at hinter
      exact hinter.trans hforms.symm)
    rw [hw, hw, he]
    exact hv₀
  have hsm (x : S.archimedean) : Langlands.Archimedean.IsSmoothVector J Rinf (b x) := by
    rw [hw]
    exact adelicL2FiniteVectorSmoothness ℚ G hG d hsmooth K₀ hK₀ V hV
      (w x).val (w x).property.1 ((mem_canonicalL2FiniteSubmodule hG K₀ (w x).val).mp (w x).property.2)
  have hskew := SmoothFunctionalOrbit.inner_lieDerivative_eq_neg Rinf
    (fun g => hInner (ofInfinite ℚ G g)) ⟨b v, hsm v⟩ ⟨b v', hsm v'⟩ Z
  change ⟪b (S.lieAction X v), b v'⟫_ℂ + ⟪b v, b (S.lieAction X v')⟫_ℂ = 0
  rw [hLie, hLie]
  change ⟪b v, lieDerivative J Rinf Z (b v')⟫_ℂ =
    -⟪lieDerivative J Rinf Z (b v), b v'⟫_ℂ at hskew
  rw [hskew, add_neg_cancel]

end Langlands.Shimura.CentralSimpleUnitaryData
