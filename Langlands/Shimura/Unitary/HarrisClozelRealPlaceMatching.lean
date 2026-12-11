import Langlands.Shimura.Unitary.HarrisClozelRealPlaceCharts
import Langlands.Shimura.Unitary.HarrisClozelRealAssociatedStableMatching

/-! # Stable fibre matching at the real place of the Harris division datum

At each real place `τ` of `E`, the group `GL_n(ℂ)` of the archimedean charts carries the twist
`g ↦ σ_τ(g)⁻¹` for the signature involution `σ_τ` of the charts, and the unitary group `U_τ` of
`σ_τ`. This module defines stable matching on the twisted norm fibre over the chart image of
`1 ⊗ a` in one factor, shows that it follows from the Library's association
`ClozelRealPlace.IsAssociated` at that factor, and assembles the matchings at all real places of
`E` into the stable matching `IsPlaceStableFibreMatching` at the real place of `ℚ`, for product
functions and product measures. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory Topology MeasureTheory MeasureTheory.Measure
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Shimura.KottwitzLocal
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section RealPlaceMatching

open Langlands.Global.AdelicFunctoriality

attribute [local instance] ClozelRealPlace.complexGroup_borelSpace subgroupBorelSpace'
  subgroupSecondCountable'

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

/-- **Stable matching at a real place of `E`.** For a real place `τ` of `E`, the functions `φ` on
`GL_n(ℂ)` and `f` on the unitary group `U_τ` of the factor involution `σ_τ` match stably on the
fibre `{y | y σ_τ(y)⁻¹ = p}` over the chart image `p` of `1 ⊗ a`, for the measures `mG` and
`mG'`: for every point `y₀` of the fibre, all representatives of its twisted classes, all
representatives of the conjugacy classes of `U_τ` conjugate to `p` in `GL_n(ℂ)` and all
conjugating elements. -/
def IsRealFactorStableMatching {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (τ : E →+* ℝ)
    (mG : Measure (ClozelRealPlace.ComplexGroup n))
    (mG' : Measure (realFactorInvolution D C τ).unitary)
    (φ : ClozelRealPlace.ComplexGroup n → ℂ) (f : (realFactorInvolution D C τ).unitary → ℂ) :
    Prop :=
  ∀ {y₀ : ClozelRealPlace.ComplexGroup n}
    (hy₀ : y₀ ∈ twistedNormFibre (realFactorInvolution D C τ).inverseUnits.toMonoidHom
      (realFactorPoint D C a τ))
    (rD : ConjugacyRepresentatives (realFactorInvolution D C τ).inverseUnits.toMonoidHom
      (twistedNormFibre (realFactorInvolution D C τ).inverseUnits.toMonoidHom
        (realFactorPoint D C a τ)))
    (rU : ConjugacyRepresentatives (MonoidHom.id (realFactorInvolution D C τ).unitary)
      (conjugateStableSet (realFactorInvolution D C τ).unitary.subtype
        (realFactorPoint D C a τ)))
    (gU : Fin rU.count → ClozelRealPlace.ComplexGroup n)
    (hgU : ∀ l, (realFactorInvolution D C τ).unitary.subtype (rU.rep l) =
      (gU l)⁻¹ * realFactorPoint D C a τ * gU l),
    IsStableFibreMatching (realFactorTwist_involutive D C τ) (realFactorTwist_point D C ha τ)
      (commute_realFactorPoint D C hreg τ) IsEmbedding.subtypeVal
      (exists_realFactorUnitary_eq D C τ) (realFactorTwist_unitary D C τ) hy₀ rD rU gU hgU
      mG mG' φ f

/-- **Association gives stable matching at a real place of `E`.** If `φ` and `f` are associated
for the factor involution `σ_τ` in the sense of `ClozelRealPlace.IsAssociated`, they match stably
on the fibre over the chart image of `1 ⊗ a`, for regular unitary `a`. -/
theorem isRealFactorStableMatching_of_isAssociated {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) (τ : E →+* ℝ)
    {mG : Measure (ClozelRealPlace.ComplexGroup n)}
    {mG' : Measure (realFactorInvolution D C τ).unitary}
    {φ : ClozelRealPlace.ComplexGroup n → ℂ} {f : (realFactorInvolution D C τ).unitary → ℂ}
    (hA : ClozelRealPlace.IsAssociated (realFactorInvolution D C τ) mG mG' φ f) :
    IsRealFactorStableMatching D C ha hreg τ mG mG' φ f :=
  fun hy₀ rD rU gU hgU =>
    isStableFibreMatching_of_isAssociated_real (realFactorInvolution D C τ)
      (realFactorInvolution_apply D C τ) hA (isRegular_realFactorPoint D C hreg τ) hy₀ rD rU gU
      hgU

set_option maxHeartbeats 400000 in
/-- **Stable matching at the real place of `ℚ` from the real places of `E`.** Let `s` enumerate
the real places of `E`. If, at each place `s i`, the functions `φ i` and `f i` match stably for
right-invariant Haar measures `mG i` and `mG' i`, then the products
`y ↦ Π_i φ i (y_{s i})` on `G_ℚ(ℝ)` and `u ↦ Π_i f i (u_{s i})` on `G₀(ℝ)` match stably for the
product measures carried to `G_ℚ(ℝ)` and `G₀(ℝ)`, for every point of the fibre and all
representatives. -/
theorem isPlaceStableFibreMatching_of_realPlaces {a : Aˣ} (ha : a ∈ D.involution.unitary)
    (hreg : JacquetLanglands.IsRegular F A a) {m : ℕ} (s : Fin m ≃ (E →+* ℝ))
    (mG : Fin m → Measure (ClozelRealPlace.ComplexGroup n)) [∀ i, (mG i).IsHaarMeasure]
    [∀ i, (mG i).IsMulRightInvariant]
    (mG' : ∀ i, Measure (realFactorInvolution D C (s i)).unitary)
    [∀ i, (mG' i).IsHaarMeasure] [∀ i, (mG' i).IsMulRightInvariant]
    (φ : Fin m → ClozelRealPlace.ComplexGroup n → ℂ)
    (f : ∀ i, (realFactorInvolution D C (s i)).unitary → ℂ)
    (h : ∀ i, IsRealFactorStableMatching D C ha hreg (s i) (mG i) (mG' i) (φ i) (f i))
    {y₀ : PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace)}
    (hy₀ : y₀ ∈ placeTwistedFibre D a (.inl Rat.infinitePlace))
    (rD : ConjugacyRepresentatives (divisionRationalLocalTwist D (.inl Rat.infinitePlace))
      (placeTwistedFibre D a (.inl Rat.infinitePlace)))
    (rU : ConjugacyRepresentatives
      (MonoidHom.id (PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)))
      (placeUnitaryStableSet D a (.inl Rat.infinitePlace)))
    (gU : Fin rU.count → PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace))
    (hgU : ∀ l, (G₀).affinePointsTarget (unitaryDivisionInclusion D)
      (placeCompletion ℚ (.inl Rat.infinitePlace))
      (rU.rep l : PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)) =
        (gU l)⁻¹ * divisionRationalLocalPoint D (.inl Rat.infinitePlace) a * gU l) :
    IsPlaceStableFibreMatching D ha hreg (.inl Rat.infinitePlace) hy₀ rD rU gU hgU
      (Measure.map (realFactorsFinEquiv D C s).symm (Measure.pi mG))
      (Measure.map (realFactorsUnitaryEquiv D C s).symm (Measure.pi mG'))
      (fun y => ∏ i, φ i (realFactorsFinEquiv D C s y i))
      (fun u => ∏ i, f i (realFactorsUnitaryEquiv D C s u i)) := by
  classical
  let eF := realFactorsFinEquiv D C s
  let eU := realFactorsUnitaryEquiv D C s
  let θ : Fin m → ClozelRealPlace.ComplexGroup n →* ClozelRealPlace.ComplexGroup n :=
    fun i => (realFactorInvolution D C (s i)).inverseUnits.toMonoidHom
  let P : Fin m → ClozelRealPlace.ComplexGroup n := fun i => realFactorPoint D C a (s i)
  let j : ∀ i, (realFactorInvolution D C (s i)).unitary →* ClozelRealPlace.ComplexGroup n :=
    fun i => (realFactorInvolution D C (s i)).unitary.subtype
  let θ₂ := divisionRationalLocalTwist D (.inl Rat.infinitePlace)
  let j₂ := (G₀).affinePointsTarget (unitaryDivisionInclusion D)
    (placeCompletion ℚ (.inl Rat.infinitePlace))
  -- compatibilities of the decompositions
  have hθF : ∀ y, eF (θ₂ y) = piTwist θ (eF y) := realFactorsFinEquiv_twist D C s
  have hPF : eF (divisionRationalLocalPoint D (.inl Rat.infinitePlace) a) = P :=
    realFactorsFinEquiv_point D C s a
  have hjF : ∀ w, eF (j₂ w) = piMapHom j (eU w) := fun w =>
    funext fun i => (realFactorsUnitaryEquiv_apply D C s w i).symm
  -- topology of the factors
  have _ : T2Space (Fin m → ClozelRealPlace.ComplexGroup n) :=
    eF.symm.toHomeomorph.isEmbedding.t2Space
  have _ : SecondCountableTopology (Fin m → ClozelRealPlace.ComplexGroup n) :=
    eF.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have _ : LocallyCompactSpace (Fin m → ClozelRealPlace.ComplexGroup n) :=
    eF.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have _ : T2Space (ClozelRealPlace.ComplexGroup n) := IsEmbedding.t2Space
    (Units.isEmbedding_embedProduct (M := ClozelRealPlace.MatrixAlgebra n))
  have _ : SecondCountableTopology (ClozelRealPlace.ComplexGroup n) :=
    complexGroup_secondCountableTopology
  have _ : LocallyCompactSpace (ClozelRealPlace.ComplexGroup n) :=
    complexGroup_locallyCompactSpace
  have _ : ∀ i, SigmaFinite (mG i) := fun _ => inferInstance
  have _ : MeasurableMul (ClozelRealPlace.ComplexGroup n) := inferInstance
  have _ : (Measure.pi mG).IsHaarMeasure := inferInstance
  have hθc₂ : Continuous θ₂ := continuous_divisionRationalLocalTwist D _
  have hθc : ∀ i, Continuous (θ i) := by
    refine continuous_of_continuous_piTwist ?_
    have hT : (piTwist θ : (Fin m → ClozelRealPlace.ComplexGroup n) → _) =
        fun x => eF (θ₂ (eF.symm x)) :=
      funext fun x => by rw [hθF, eF.apply_symm_apply]
    rw [hT]
    exact eF.continuous.comp (hθc₂.comp eF.symm.continuous)
  have _ : ∀ i, LocallyCompactSpace (realFactorInvolution D C (s i)).unitary :=
    fun i => (show IsClosed ((realFactorInvolution D C (s i)).unitary :
        Set (ClozelRealPlace.ComplexGroup n)) from
      isClosed_eq continuous_id (hθc i)).isClosedEmbedding_subtypeVal.locallyCompactSpace
  have _ : ∀ i, T2Space (realFactorInvolution D C (s i)).unitary :=
    fun _ => IsEmbedding.subtypeVal.t2Space
  have _ : ∀ i, SecondCountableTopology (realFactorInvolution D C (s i)).unitary :=
    fun _ => IsEmbedding.subtypeVal.secondCountableTopology
  have _ : ∀ i, SigmaFinite (mG' i) := fun _ => inferInstance
  have _ : ∀ i, MeasurableMul (realFactorInvolution D C (s i)).unitary := fun _ => inferInstance
  have _ : (Measure.pi mG').IsHaarMeasure := inferInstance
  -- the point of the product fibre and product representatives
  have hy₀F : eF y₀ ∈ twistedNormFibre (piTwist θ) P :=
    (mem_twistedNormFibre_map_iff eF.toMulEquiv hθF hPF y₀).1 hy₀
  have hy₀i := (mem_twistedNormFibre_piTwist θ P (eF y₀)).1 hy₀F
  let rDF := mapFibreRepresentatives eF.toMulEquiv hθF hPF rD
  let rUF := mapStableRepresentatives eF.toMulEquiv eU.toMulEquiv hjF hPF rU
  obtain ⟨w₀, hw₀⟩ := pi_range_of_range (θ := θ) (j := j)
    (fun i => exists_realFactorUnitary_eq D C (s i)) P
    (piTwist_fix fun i => realFactorTwist_point D C ha (s i))
  have hw₀S : w₀ ∈ conjugateStableSet (piMapHom j) P := ⟨1, by rw [hw₀]; group⟩
  let rDi : ∀ i, ConjugacyRepresentatives (θ i) (twistedNormFibre (θ i) (P i)) := fun i =>
    (nonempty_factorRepresentatives (Θ := piTwist θ) (fun _ _ => rfl)
      (mem_twistedNormFibre_piTwist θ P) hy₀F rDF i).some
  let rUi : ∀ i, ConjugacyRepresentatives (MonoidHom.id _) (conjugateStableSet (j i) (P i)) :=
    fun i => (nonempty_factorRepresentatives (Θ := MonoidHom.id _)
      (θ := fun i => MonoidHom.id _) (fun _ _ => rfl)
      (mem_conjugateStableSet_piMapHom j P) hw₀S rUF i).some
  choose gUi hgUi using fun i (l : Fin (rUi i).count) => ((rUi i).rep l).2
  -- the product matching and its transport
  have hG2 := isStableFibreMatching_pi (θ := θ) (p := P) (j := j) hθc
    (fun i => realFactorTwist_involutive D C (s i))
    (fun i => realFactorTwist_point D C ha (s i))
    (fun i => commute_realFactorPoint D C hreg (s i)) (fun _ => IsEmbedding.subtypeVal)
    (fun i => exists_realFactorUnitary_eq D C (s i))
    (fun i => realFactorTwist_unitary D C (s i)) hy₀i rDi rUi gUi hgUi mG mG' φ f
    (fun i => h i (hy₀i i) (rDi i) (rUi i) (gUi i) (hgUi i))
  have hφ : ((fun y => ∏ i, φ i (eF y i)) ∘ eF.symm) = fun x => ∏ i, φ i (x i) :=
    funext fun x => by simp only [Function.comp_apply, eF.apply_symm_apply]
  have hf : ((fun w => ∏ i, f i (eU w i)) ∘ eU.symm) = fun x => ∏ i, f i (x i) :=
    funext fun x => by simp only [Function.comp_apply, eU.apply_symm_apply]
  rw [← hφ, ← hf] at hG2
  have hθe : ∀ x, eF.symm (piTwist θ x) = θ₂ (eF.symm x) := fun x => by
    apply eF.injective
    rw [hθF, eF.apply_symm_apply, eF.apply_symm_apply]
  have hpe : eF.symm P = divisionRationalLocalPoint D (.inl Rat.infinitePlace) a := by
    rw [← hPF, eF.symm_apply_apply]
  have hje : ∀ w, eF.symm (piMapHom j w) = j₂ (eU.symm w) := fun w => by
    apply eF.injective
    rw [hjF, eF.apply_symm_apply, eU.apply_symm_apply]
  exact (isPlaceStableFibreMatching_iff D ha hreg (.inl Rat.infinitePlace) hy₀ rD rU gU hgU
      _ _ _ _).2
    (hG2.of_equiv hθc₂ eF.symm eU.symm hθe hpe hje (divisionRationalLocalTwist_twist D _)
      (divisionRationalLocalTwist_localPoint D ha _)
      (commute_of_commute_divisionRationalLocalPoint D hreg _)
      ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inl Rat.infinitePlace))
        (unitaryDivisionInclusion D)).isEmbedding
      (exists_unitaryDivisionInclusion_eq_of_twist D _)
      (divisionRationalLocalTwist_unitaryDivisionInclusion D _) hy₀ rD rU gU hgU)

end RealPlaceMatching

end Langlands.Shimura.HarrisClozel
