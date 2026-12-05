import Langlands.Shimura.Unitary.UnitaryLocalPoints
import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Langlands.Shimura.Unitary.SimilitudePointTopology
import Langlands.GroupScheme.AffinePointClosedImmersion
import Langlands.Global.FiniteCompletionLocalField
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Langlands.Global.AdelesSecondCountable
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # Scalar and unitary factors of local similitudes

At any finite place, the local unitary points embed as the kernel of the multiplier.
Multiplication of a scalar and a unitary point is open, with image the open normal
finite-index subgroup of similitudes whose multipliers are squares.
-/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicFunctoriality

variable {E K A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (p : Langlands.Global.FinitePlace ℚ)

local notation "F" => FiniteCompletion ℚ p
local notation "G" => KottwitzUnramified.LocalPoints D.toSecondKindInvolution p
local notation "U" => PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (Sum.inr p)
local notation "ν" => AlgebraInvolution.Points.multiplier D.rationalInvolution F

omit [Module.Finite ℚ A] in
/-- Local unitary points have image the kernel of the local similitude multiplier. -/
theorem unitaryLocalInclusion_range :
    (D.unitaryLocalInclusion p).range = (ν).ker := by
  ext g
  exact D.mem_range_unitaryLocalInclusion p g

omit [Module.Finite ℚ A] in
/-- The unitary inclusion on local points is a closed embedding for the scheme point topology. -/
theorem unitaryLocalInclusion_isClosedEmbedding :
    IsClosedEmbedding (D.unitaryLocalInclusion p : U → G) := by
  let C := CommAlgCat.of ℚ F
  let : IsClosedImmersion D.rationalUnitaryInclusion.hom.hom.left :=
    AlgebraInvolution.SchemeModel.unitaryInclusion_isClosedImmersion
      D.rationalBasis D.rationalInvolution
  have h := isClosedEmbedding_affinePointsTarget D.rationalUnitaryGroupScheme
    D.rationalGroupScheme C D.rationalUnitaryInclusion
  let e := AlgebraInvolution.SchemeModel.affinePointsHomeomorph
    (S := F) D.rationalBasis D.rationalInvolution
  have he : (D.unitaryLocalInclusion p : U → G) =
      e ∘ D.rationalUnitaryGroupScheme.affinePointsTarget D.rationalUnitaryInclusion C :=
    funext (D.unitaryLocalInclusion_apply p)
  rw [he]
  exact e.toHomeomorph.isClosedEmbedding.comp h

/-- A local scalar is a similitude whose multiplier is its square. -/
def localScalarSimilitude : Fˣ →* G :=
  (D.rationalInvolution.baseChange F).scalarSimilitude

omit [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
/-- Local scalars lie in the center of the similitude group. -/
theorem localScalarSimilitude_mem_center (a : Fˣ) :
    D.localScalarSimilitude p a ∈ Subgroup.center G :=
  Subgroup.mem_center_iff.mpr fun g =>
    ((D.rationalInvolution.baseChange F).scalarSimilitude_commute a g).eq.symm

omit [IsScalarTower ℚ K A] [Module.Finite ℚ A] in
/-- Local scalar points depend continuously on the scalar. -/
theorem continuous_localScalarSimilitude : Continuous (D.localScalarSimilitude p) := by
  let : TopologicalSpace (F ⊗[ℚ] A) := moduleTopology F (F ⊗[ℚ] A)
  let : ContinuousAdd (F ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd F _
  have h : Continuous (algebraMap F (F ⊗[ℚ] A)) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F _)
  exact (h.units_map.prodMk (continuous_id.pow 2)).subtype_mk _

/-- Multiplication of scalar points and actual local unitary scheme points. -/
def localScalarUnitaryProduct : Fˣ × U →* G :=
  (D.rationalInvolution.baseChange F).scalarUnitaryProduct.comp
    (MonoidHom.prodMap (MonoidHom.id _) (D.unitaryLocalPointsEquiv p).toMonoidHom)

omit [Module.Finite ℚ A] in
@[simp]
theorem localScalarUnitaryProduct_apply (a : Fˣ) (u : U) :
    D.localScalarUnitaryProduct p (a, u) =
      D.localScalarSimilitude p a * D.unitaryLocalInclusion p u := rfl

/-- The scalar–unitary product is continuous for the canonical local point topologies. -/
theorem continuous_localScalarUnitaryProduct : Continuous (D.localScalarUnitaryProduct p) :=
  ((D.continuous_localScalarSimilitude p).comp continuous_fst).mul
    ((D.unitaryLocalInclusion_isClosedEmbedding p).continuous.comp continuous_snd)

omit [Module.Finite ℚ A] in
/-- A local similitude is a scalar times a unitary point exactly when its multiplier is a
square. -/
theorem localScalarUnitaryProduct_range :
    (D.localScalarUnitaryProduct p).range = (powMonoidHom 2 : Fˣ →* Fˣ).range.comap ν := by
  let σ := D.rationalInvolution.baseChange F
  have hs : (D.localScalarUnitaryProduct p).range = σ.scalarUnitaryProduct.range := by
    ext g
    constructor
    · rintro ⟨⟨a, u⟩, rfl⟩
      exact ⟨(a, D.unitaryLocalPointsEquiv p u), rfl⟩
    · rintro ⟨⟨a, u⟩, rfl⟩
      refine ⟨(a, (D.unitaryLocalPointsEquiv p).symm u), ?_⟩
      change σ.scalarUnitaryProduct (a, D.unitaryLocalPointsEquiv p
        ((D.unitaryLocalPointsEquiv p).symm u)) = _
      rw [MulEquiv.apply_symm_apply]
  rw [hs]
  ext g
  change g ∈ σ.scalarUnitaryProduct.range ↔ ∃ a : Fˣ, a ^ 2 = ν g
  rw [σ.mem_scalarUnitaryProduct_range_iff]
  change (∃ a : Fˣ, ν g = a * a) ↔ ∃ a : Fˣ, a ^ 2 = ν g
  simp only [pow_two, eq_comm]

omit [Module.Finite ℚ A] in
/-- The scalar–unitary subgroup is open and normal and has finite index. -/
theorem localScalarUnitaryProduct_range_open_normal_finiteIndex :
    IsOpen ((D.localScalarUnitaryProduct p).range : Set G) ∧
      (D.localScalarUnitaryProduct p).range.Normal ∧
      (D.localScalarUnitaryProduct p).range.FiniteIndex := by
  let : ValuativeRel F := FiniteCompletion.valuativeRel p
  let : IsNonarchimedeanLocalField F := FiniteCompletion.isNonarchimedeanLocalField p
  have h2 : ((2 : ℕ) : F) ≠ 0 := by
    simpa using (algebraMap ℚ F).injective.ne (by norm_num : (2 : ℚ) ≠ 0)
  let : ((powMonoidHom 2 : Fˣ →* Fˣ).range).FiniteIndex :=
    GaloisCohomology.Local.finiteIndex_range_powMonoidHom h2
  rw [D.localScalarUnitaryProduct_range p]
  exact ⟨(GaloisCohomology.Local.isOpen_range_powMonoidHom h2).preimage
    (AlgebraInvolution.Points.continuous_multiplier D.rationalInvolution F),
    inferInstance, inferInstance⟩

/-- Multiplication of a scalar and a unitary point is open into the local similitude group. -/
theorem isOpenMap_localScalarUnitaryProduct : IsOpenMap (D.localScalarUnitaryProduct p) := by
  let P := D.localScalarUnitaryProduct p
  let : ValuativeRel F := FiniteCompletion.valuativeRel p
  let : IsNonarchimedeanLocalField F := FiniteCompletion.isNonarchimedeanLocalField p
  let : LocallyCompactSpace F := IsNonarchimedeanLocalField.toLocallyCompactSpace
  let : SecondCountableTopology F := finiteCompletion_secondCountableTopology ℚ p
  let : SecondCountableTopology Fˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : T2Space G := D.rationalInvolution.points_t2Space F
  let : LocallyCompactSpace G := D.rationalInvolution.points_locallyCompactSpace F
  let : SecondCountableTopology G := by
    let : TopologicalSpace (F ⊗[ℚ] A) := moduleTopology F (F ⊗[ℚ] A)
    let : SecondCountableTopology (F ⊗[ℚ] A) :=
      (AlgebraInvolution.coordinateEquiv F D.rationalBasis).toHomeomorph.secondCountableTopology
    let : SecondCountableTopology (F ⊗[ℚ] A)ᵐᵒᵖ :=
      MulOpposite.opHomeomorph.symm.secondCountableTopology
    let : SecondCountableTopology (F ⊗[ℚ] A)ˣ :=
      Units.isEmbedding_embedProduct.secondCountableTopology
    have h : IsEmbedding
        (Subtype.val : (D.rationalInvolution.baseChange F).similitudes → (F ⊗[ℚ] A)ˣ × Fˣ) :=
      IsEmbedding.subtypeVal
    exact h.secondCountableTopology
  have hj := D.unitaryLocalInclusion_isClosedEmbedding p
  let : LocallyCompactSpace U := hj.locallyCompactSpace
  let : SecondCountableTopology U := hj.isEmbedding.secondCountableTopology
  have hP : IsOpen (P.range : Set G) :=
    (D.localScalarUnitaryProduct_range_open_normal_finiteIndex p).1
  let : LocallyCompactSpace P.range := hP.locallyCompactSpace
  have hopen := P.rangeRestrict.isOpenMap_of_sigmaCompact P.rangeRestrict_surjective
    ((D.continuous_localScalarUnitaryProduct p).subtype_mk _)
  exact hP.isOpenEmbedding_subtypeVal.isOpenMap.comp hopen

end Langlands.Shimura.CentralSimpleUnitaryData
