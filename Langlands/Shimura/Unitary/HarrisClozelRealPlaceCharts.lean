import Langlands.Shimura.Unitary.HarrisClozelRationalPlaceProduct
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanTopology
import Langlands.Shimura.Unitary.RealSplitting
import Langlands.Shimura.Unitary.SplitSymmetricCondition

/-! # The group of the Harris division datum at the real place, in the archimedean charts

For the Harris division datum `D` and archimedean charts `C`, the group `G_ℚ(ℝ)` of units of
`ℝ ⊗_ℚ A` is identified with the product over the real places `τ` of `E` of `GL_n(ℂ)`, written
as the units of the one-factor matrix algebra `Unit → M_n(ℂ)` of the module
`HarrisClozelRealPlaceInputs`. The identification carries the twist of `G_ℚ(ℝ)` to the twists
`x ↦ σ_τ(x)⁻¹` for the signature involutions `σ_τ` of the charts, the points `1 ⊗ a` to the
chart images of `a`, and the unitary group `G₀(ℝ)` to the product of the unitary groups of the
`σ_τ`. For a regular `a`, the chart images of `1 ⊗ a` have separable characteristic
polynomials. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open CategoryTheory Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.Shimura.KottwitzLocal
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section RealCharts

open Langlands.Global.AdelicFunctoriality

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

private local instance : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _
private local instance : IsModuleTopology ℝ (ℝ ⊗[ℚ] A) := ⟨rfl⟩
private local instance realAffinePointTopology :
    TopologicalSpace ((GQ).affinePoints (CommAlgCat.of ℚ ℝ)) :=
  (GQ).affinePointsTopologicalSpace (CommAlgCat.of ℚ ℝ)

open scoped Classical in
/-- The involution of the factor at a real place `τ` of `E`: `X ↦ J X^* J` on the one-factor
matrix algebra `Unit → M_n(ℂ)`, with `J` the signature matrix of `(n - 1, 1)` if `τ` is the
distinguished place of the charts `C` and of `(n, 0)` otherwise. -/
def realFactorInvolution (τ : E →+* ℝ) :
    AlgebraInvolution ℝ (ClozelRealPlace.MatrixAlgebra n) :=
  AlgebraInvolution.pi fun _ : Unit =>
    signatureAdjoint n (if τ = C.distinguished then n - 1 else n)

open scoped Classical in
theorem realFactorInvolution_apply (τ : E →+* ℝ) (X : ClozelRealPlace.MatrixAlgebra n) :
    realFactorInvolution D C τ X () =
      signatureMatrix n (if τ = C.distinguished then n - 1 else n) * star (X ()) *
        signatureMatrix n (if τ = C.distinguished then n - 1 else n) :=
  rfl

/-- At the distinguished place the factor involution is `ClozelRealPlace.noncompactInvolution`,
whose unitary group is `U(n - 1, 1)`. -/
theorem realFactorInvolution_distinguished :
    realFactorInvolution D C C.distinguished = ClozelRealPlace.noncompactInvolution n := by
  unfold realFactorInvolution ClozelRealPlace.noncompactInvolution harrisArchimedeanInvolution
  congr 1
  funext _
  simp

/-- At the other places the factor involution is `ClozelRealPlace.compactInvolution`, whose
unitary group is the compact group `U(n)`. -/
theorem realFactorInvolution_of_ne {τ : E →+* ℝ} (hτ : τ ≠ C.distinguished) :
    realFactorInvolution D C τ = ClozelRealPlace.compactInvolution n := by
  unfold realFactorInvolution ClozelRealPlace.compactInvolution
  congr 1
  funext _
  simp [hτ]

/-- The isomorphism `ℝ ⊗_ℚ A ≃ Π_τ M_n(ℂ)` of the charts, each factor written as the one-factor
matrix algebra `Unit → M_n(ℂ)`. -/
def realFactorsAlgEquiv :
    ℝ ⊗[ℚ] A ≃ₐ[ℝ] ((E →+* ℝ) → ClozelRealPlace.MatrixAlgebra n) :=
  (C.realMatrixEquiv D.totallyRealBasis).trans
    (AlgEquiv.piCongrRight fun _ => (AlgEquiv.funUnique ℝ Unit (Matrix (Fin n) (Fin n) ℂ)).symm)

theorem realFactorsAlgEquiv_apply (x : ℝ ⊗[ℚ] A) (τ : E →+* ℝ) (u : Unit) :
    realFactorsAlgEquiv D C x τ u = C.realMatrixEquiv D.totallyRealBasis x τ :=
  rfl

/-- The chart isomorphism carries the scalar extension of the involution of `D` to the factor
involutions. -/
theorem realFactorsAlgEquiv_involution (x : ℝ ⊗[ℚ] A) (τ : E →+* ℝ) :
    realFactorsAlgEquiv D C (D.rationalInvolution.baseChange ℝ x) τ =
      realFactorInvolution D C τ (realFactorsAlgEquiv D C x τ) := by
  funext u
  rw [realFactorsAlgEquiv_apply, C.realMatrixEquiv_involution D.totallyRealBasis x]
  rfl

/-- The chart isomorphism as an isomorphism of topological monoids. -/
def realFactorsMulEquiv :
    (ℝ ⊗[ℚ] A) ≃ₜ* ((E →+* ℝ) → ClozelRealPlace.MatrixAlgebra n) := by
  let : FiniteDimensional ℚ A := Module.Finite.trans F A
  let : IsModuleTopology ℝ ((E →+* ℝ) → ClozelRealPlace.MatrixAlgebra n) :=
    isModuleTopologyOfFiniteDimensional
  let : ContinuousAdd (ℝ ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd ℝ _
  let e := realFactorsAlgEquiv D C
  exact
    { toMulEquiv := e.toMulEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }

/-- `G_ℚ(ℚ_∞) ≃ G_ℚ(ℝ)`: change of coefficients along the identification of the completion of
`ℚ` at its infinite place with `ℝ`. -/
def realCompletionPointsEquiv :
    PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace) ≃ₜ*
      (GQ).affinePoints (CommAlgCat.of ℚ ℝ) :=
  let a := AdelicWeilRestriction.realRatCompletion
  let f := CommAlgCat.ofHom a.symm.toAlgHom
  let b := CommAlgCat.ofHom a.toAlgHom
  { toFun := (GQ).affinePointMap f
    invFun := (GQ).affinePointMap b
    left_inv := fun x => by
      have hfb : f ≫ b = 𝟙 _ := by
        apply CommAlgCat.hom_ext
        exact AlgHom.ext fun z => a.apply_symm_apply z
      change ((GQ).affinePointMap b).comp ((GQ).affinePointMap f) x = x
      rw [← GroupScheme.affinePointMap_comp, hfb, GroupScheme.affinePointMap_id]
      rfl
    right_inv := fun y => by
      have hbf : b ≫ f = 𝟙 _ := by
        apply CommAlgCat.hom_ext
        exact AlgHom.ext fun z => a.symm_apply_apply z
      change ((GQ).affinePointMap f).comp ((GQ).affinePointMap b) y = y
      rw [← GroupScheme.affinePointMap_comp, hbf, GroupScheme.affinePointMap_id]
      rfl
    map_mul' := map_mul _
    continuous_toFun := (GQ).continuous_affinePointMap f
      (NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal
        Rat.isReal_infinitePlace).continuous
    continuous_invFun := (GQ).continuous_affinePointMap b
      AdelicWeilRestriction.continuous_realRatCompletion }

/-- **`G_ℚ(ℝ)` in the archimedean charts**: `G_ℚ(ℚ_∞) ≃ Π_τ GL_n(ℂ)` as topological groups, the
product over the real places `τ` of `E`, through the coordinates `(ℝ ⊗_ℚ A)ˣ` and the chart
isomorphism `realFactorsAlgEquiv`. -/
def realFactorsEquiv :
    PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace) ≃ₜ*
      ∀ _ : E →+* ℝ, ClozelRealPlace.ComplexGroup n :=
  let : FiniteDimensional ℚ A := Module.Finite.trans F A
  let : IsTopologicalRing (ℝ ⊗[ℚ] A) := IsModuleTopology.isTopologicalRing ℝ _
  (realCompletionPointsEquiv D).trans
    ((show (GQ).affinePoints (CommAlgCat.of ℚ ℝ) ≃ₜ* (ℝ ⊗[ℚ] A)ˣ from
      FiniteAlgebraUnits.affinePointsContinuousEquiv D.rationalBasis (R := ℝ)).trans
      ((Units.mapContinuousMulEquiv (realFactorsMulEquiv D C)).trans
        ContinuousMulEquiv.piUnits))

/-- The coordinates of `realFactorsEquiv`: the chart image of the coefficient change to `ℝ` of
the coordinates in `ℚ_∞ ⊗_ℚ A`. -/
theorem realFactorsEquiv_val (x : PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace))
    (τ : E →+* ℝ) :
    ((realFactorsEquiv D C x τ : ClozelRealPlace.ComplexGroup n) :
        ClozelRealPlace.MatrixAlgebra n) =
      realFactorsAlgEquiv D C (AlgebraInvolution.changeCoefficients
        AdelicWeilRestriction.realRatCompletion.symm.toAlgHom
        (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
          (placeCompletion ℚ (.inl Rat.infinitePlace)) x : placeCompletion ℚ (.inl Rat.infinitePlace) ⊗[ℚ] A)) τ := by
  change realFactorsAlgEquiv D C (FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis
    (CommAlgCat.of ℚ ℝ) ((GQ).affinePointMap (CommAlgCat.ofHom
      AdelicWeilRestriction.realRatCompletion.symm.toAlgHom) x) : ℝ ⊗[ℚ] A) τ = _
  rw [GroupScheme.affinePointMap_apply, FiniteAlgebraUnits.affinePointsEquiv_naturality]
  rfl

/-- The chart decomposition carries the twist of `G_ℚ(ℝ)` to the twists `x ↦ σ_τ(x)⁻¹` of the
factors. -/
theorem realFactorsEquiv_twist (x : PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace))
    (τ : E →+* ℝ) :
    realFactorsEquiv D C (divisionRationalLocalTwist D (.inl Rat.infinitePlace) x) τ =
      (realFactorInvolution D C τ).inverseUnits.toMonoidHom (realFactorsEquiv D C x τ) := by
  apply Units.ext
  rw [realFactorsEquiv_val, affinePointsEquiv_divisionRationalLocalTwist]
  change _ = realFactorInvolution D C τ
    (((realFactorsEquiv D C x τ)⁻¹ : ClozelRealPlace.ComplexGroup n) :
      ClozelRealPlace.MatrixAlgebra n)
  rw [← Pi.inv_apply, ← map_inv, realFactorsEquiv_val, map_inv,
    ← realFactorsAlgEquiv_involution, ← AlgebraInvolution.changeCoefficients_involution]
  rfl

/-- The chart image of the point `1 ⊗ a` at `τ` is the chart `C.equiv τ` of `1 ⊗ a`. -/
theorem realFactorsEquiv_point (a : Aˣ) (τ : E →+* ℝ) :
    letI : Algebra E ℝ := τ.toAlgebra
    ((realFactorsEquiv D C (divisionRationalLocalPoint D (.inl Rat.infinitePlace) a) τ :
        ClozelRealPlace.ComplexGroup n) : ClozelRealPlace.MatrixAlgebra n) () =
      C.equiv τ ((1 : ℝ) ⊗ₜ[E] (a : A)) := by
  rw [realFactorsEquiv_val, coe_affinePointsEquiv_divisionRationalLocalPoint,
    AlgebraInvolution.changeCoefficients_tmul, realFactorsAlgEquiv_apply, map_one]
  exact HarrisSignatureCharts.realMatrixEquiv_tmul C D.totallyRealBasis 1 (a : A) τ

/-- The point `1 ⊗ a` of `G_ℚ(ℝ)` at the real place `τ`, in the charts. -/
def realFactorPoint (a : Aˣ) (τ : E →+* ℝ) : ClozelRealPlace.ComplexGroup n :=
  realFactorsEquiv D C (divisionRationalLocalPoint D (.inl Rat.infinitePlace) a) τ

/-- **Regularity in the charts.** For a regular unit `a` of `A` (separable reduced
characteristic polynomial), the chart image at every real place `τ` of the point `1 ⊗ a` has
separable characteristic polynomial. -/
theorem isRegular_realFactorPoint {a : Aˣ} (hreg : JacquetLanglands.IsRegular F A a)
    (τ : E →+* ℝ) : ClozelRealPlace.IsRegular (realFactorPoint D C a τ) := by
  let : Algebra E ℝ := τ.toAlgebra
  let : Algebra F ℂ := (Φ τ).toAlgebra
  unfold realFactorPoint ClozelRealPlace.IsRegular ClozelRealPlace.matrixOf
  rw [realFactorsEquiv_point]
  have h := FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ) (a : A)
  exact h ▸ Polynomial.Separable.map hreg

theorem realFactorTwist_involutive (τ : E →+* ℝ) (c : ClozelRealPlace.ComplexGroup n) :
    (realFactorInvolution D C τ).inverseUnits.toMonoidHom
      ((realFactorInvolution D C τ).inverseUnits.toMonoidHom c) = c :=
  (realFactorInvolution D C τ).inverseUnits.left_inv c

/-- For `a` unitary, the points `1 ⊗ a` of the factors are fixed by the twists. -/
theorem realFactorTwist_point {a : Aˣ} (ha : a ∈ D.involution.unitary) (τ : E →+* ℝ) :
    (realFactorInvolution D C τ).inverseUnits.toMonoidHom (realFactorPoint D C a τ) =
      realFactorPoint D C a τ := by
  unfold realFactorPoint
  rw [← realFactorsEquiv_twist, divisionRationalLocalTwist_localPoint D ha]

theorem realFactorTwist_unitary (τ : E →+* ℝ) (x : (realFactorInvolution D C τ).unitary) :
    (realFactorInvolution D C τ).inverseUnits.toMonoidHom
        ((realFactorInvolution D C τ).unitary.subtype x) =
      (realFactorInvolution D C τ).unitary.subtype x :=
  x.2.symm

/-- The fixed points of the twist of a factor are the points of its unitary group. -/
theorem exists_realFactorUnitary_eq (τ : E →+* ℝ) (c : ClozelRealPlace.ComplexGroup n)
    (hc : (realFactorInvolution D C τ).inverseUnits.toMonoidHom c = c) :
    ∃ x : (realFactorInvolution D C τ).unitary,
      (realFactorInvolution D C τ).unitary.subtype x = c :=
  ⟨⟨c, hc.symm⟩, rfl⟩

/-- **Commutative centralizers in the charts.** If `a` is regular, the elements of `GL_n(ℂ)`
commuting with the chart image of `1 ⊗ a` at a real place commute with each other. -/
theorem commute_realFactorPoint {a : Aˣ} (hreg : JacquetLanglands.IsRegular F A a)
    (τ : E →+* ℝ) (c d : ClozelRealPlace.ComplexGroup n)
    (hc : Commute c (realFactorPoint D C a τ)) (hd : Commute d (realFactorPoint D C a τ)) :
    Commute c d := by
  classical
  refine commute_of_pi_commute (p := fun τ => realFactorPoint D C a τ)
    (fun c d hc hd => ?_) τ c d hc hd
  exact commute_of_commute_mulEquiv (realFactorsEquiv D C).toMulEquiv
    (commute_of_commute_divisionRationalLocalPoint D hreg (.inl Rat.infinitePlace)) c d hc hd

/-- `G_ℚ(ℝ) ≃ Π_{i < m} GL_n(ℂ)` for an enumeration `s` of the real places of `E`. -/
def realFactorsFinEquiv {m : ℕ} (s : Fin m ≃ (E →+* ℝ)) :
    PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace) ≃ₜ*
      ∀ _ : Fin m, ClozelRealPlace.ComplexGroup n :=
  (realFactorsEquiv D C).trans
    (piReindexEquiv (X := fun _ : E →+* ℝ => ClozelRealPlace.ComplexGroup n) s)

theorem realFactorsFinEquiv_apply {m : ℕ} (s : Fin m ≃ (E →+* ℝ))
    (x : PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace)) (i : Fin m) :
    realFactorsFinEquiv D C s x i = realFactorsEquiv D C x (s i) :=
  rfl

theorem realFactorsFinEquiv_twist {m : ℕ} (s : Fin m ≃ (E →+* ℝ))
    (x : PlaceGroupPoints ℚ GQ (.inl Rat.infinitePlace)) :
    realFactorsFinEquiv D C s (divisionRationalLocalTwist D (.inl Rat.infinitePlace) x) =
      piTwist (fun i => (realFactorInvolution D C (s i)).inverseUnits.toMonoidHom)
        (realFactorsFinEquiv D C s x) :=
  funext fun i => realFactorsEquiv_twist D C x (s i)

theorem realFactorsFinEquiv_point {m : ℕ} (s : Fin m ≃ (E →+* ℝ)) (a : Aˣ) :
    realFactorsFinEquiv D C s (divisionRationalLocalPoint D (.inl Rat.infinitePlace) a) =
      fun i => realFactorPoint D C a (s i) :=
  rfl

/-- `G₀(ℝ) ≃ Π_{i < m} U_{s i}`: the decomposition restricted to the fixed points of the twists,
with `U_τ` the unitary group of the factor involution at `τ`. -/
def realFactorsUnitaryEquiv {m : ℕ} (s : Fin m ≃ (E →+* ℝ)) :
    PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace) ≃ₜ*
      ∀ i : Fin m, (realFactorInvolution D C (s i)).unitary :=
  fixedPointsContinuousEquiv (j₂ := piMapHom fun i =>
      (realFactorInvolution D C (s i)).unitary.subtype)
    (realFactorsFinEquiv D C s) (realFactorsFinEquiv_twist D C s)
    ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inl Rat.infinitePlace))
      (unitaryDivisionInclusion D)).isEmbedding
    (exists_unitaryDivisionInclusion_eq_of_twist D _)
    (divisionRationalLocalTwist_unitaryDivisionInclusion D _)
    (isEmbedding_piMapHom fun _ => IsEmbedding.subtypeVal)
    (pi_range_of_range fun i => exists_realFactorUnitary_eq D C (s i))
    (piMapHom_fixed fun i => realFactorTwist_unitary D C (s i))

theorem realFactorsUnitaryEquiv_apply {m : ℕ} (s : Fin m ≃ (E →+* ℝ))
    (u : PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)) (i : Fin m) :
    ((realFactorsUnitaryEquiv D C s u i : (realFactorInvolution D C (s i)).unitary) :
        ClozelRealPlace.ComplexGroup n) =
      realFactorsFinEquiv D C s ((G₀).affinePointsTarget (unitaryDivisionInclusion D)
        (placeCompletion ℚ (.inl Rat.infinitePlace)) u) i :=
  congrFun (fixedPointsContinuousEquiv_apply (j₂ := piMapHom fun i =>
      (realFactorInvolution D C (s i)).unitary.subtype)
    (realFactorsFinEquiv D C s) (realFactorsFinEquiv_twist D C s)
    ((G₀).isClosedEmbedding_affinePointsTarget GQ (placeCompletion ℚ (.inl Rat.infinitePlace))
      (unitaryDivisionInclusion D)).isEmbedding
    (exists_unitaryDivisionInclusion_eq_of_twist D _)
    (divisionRationalLocalTwist_unitaryDivisionInclusion D _)
    (isEmbedding_piMapHom fun _ => IsEmbedding.subtypeVal)
    (pi_range_of_range fun i => exists_realFactorUnitary_eq D C (s i))
    (piMapHom_fixed fun i => realFactorTwist_unitary D C (s i)) u) i

end RealCharts

end Langlands.Shimura.HarrisClozel
