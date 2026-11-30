import Langlands.Automorphic.GeneralLinearCuspidalSummandRealizationStatement
import Langlands.Automorphic.IrreducibleCentralCharacterProof
import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.Global.HeckeCharacterPositiveRealUnitary
import Langlands.Global.AdelicGLSplitCentreQuotient

/-!
# Unitary central characters of cuspidal realizations with positive descent

The adelic point of `GL_n` of a positive real scalar idele lies in the subgroup by which the
positive quotient `PositiveRationalQuotient` (for the scalar torus `Gₘ → GL_n`) is formed
(`symm_scalar_mem_positiveRationalSubgroup`). Hence the positive real scalars act trivially on
the functions of a cuspidal realization that descend to this quotient, and its central
character, trivial on them, is unitary: `GeneralLinearFormClassUnitaryCentralCharacterStatement`,
proved as `generalLinearFormClassUnitaryCentralCharacter`, with the corollary
`hasUnitaryCentralCharacter_of_isGeneralLinearFormClass` for realizations whose vectors have
general-linear form classes. See the paired Markdown.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

universe u

variable (F : Type u) [Field F] [NumberField F] (n : ℕ)

local notation "RF" => CommRingCat.of F
local notation "GmF" => Gm (Spec RF)
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin n) RF
local notation "A" => CommAlgCat.of F (Adeles F)
local notation "zF" => GroupScheme.GeneralLinear.scalarTorus (Fin n) RF

local instance formClassUnitaryIsAffine (K : Type u) [Field K] (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of K)

local instance formClassUnitarySmooth (K : Type u) [Field K] (m : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin m) (CommRingCat.of K)

private theorem characterValue_id_gm (x : AdelicGroupPoints F (GmF).toGrp) :
    Lie.characterValue (𝟙 GmF) x = Gm.affineUnitsEquiv RF A x := by
  change Gm.affineUnitsEquiv RF A (x ≫ (CommGroupScheme.groupHom (𝟙 GmF)).hom.hom) = _
  change Gm.affineUnitsEquiv RF A (x ≫ 𝟙 _) = _
  rw [Category.comp_id]

/-- A point of `Gₘ` whose adelic value is a positive scalar idele lies in the positive
subgroup. -/
private theorem mem_intrinsicSubgroup_gm (x : AdelicGroupPoints F (GmF).toGrp)
    (hx : Gm.affineUnitsEquiv RF A x ∈ PositiveRealTorus.scalarSubgroup F) :
    x ∈ PositiveRealTorus.intrinsicSubgroup F GmF := by
  rw [PositiveRealTorus.mem_intrinsicSubgroup_iff]
  obtain ⟨a, ha⟩ := hx
  intro χ
  rw [eq_gmEndEquiv_zsmul F χ, Lie.characterValue_zsmul, characterValue_id_gm, ← ha]
  exact ⟨a ^ gmEndEquiv F χ, map_zpow (PositiveRealIdeles.full F) _ _⟩

/-- The scalar torus on adelic points is the matrix scalar map. -/
private theorem adelicHomeomorph_scalarTorus (x : AdelicGroupPoints F (GmF).toGrp) :
    GeneralLinearGroupPoints.adelicHomeomorph F n
        (PositiveRealTorus.pointMap F (GmF).toGrp GLG (Adeles F) zF x) =
      AdelicGL.scalar F n (Gm.affineUnitsEquiv RF A x) := by
  let Z := (algSpec RF).obj (Opposite.op A)
  let r := (GroupScheme.Corepresented.affineSectionsAlgEquiv (R := RF) A).symm
  change GroupScheme.GeneralLinear.affinePointsEquiv (Fin n) RF A (x ≫ (zF).hom.hom) =
    Matrix.GeneralLinearGroup.scalar (Fin n) (Gm.affineUnitsEquiv RF A x)
  have h := GroupScheme.GeneralLinear.pointsEquiv_scalarTorus (n := Fin n) (R := RF) Z x
  rw [GroupScheme.GeneralLinear.pointsEquiv_eq_affinePointsEquiv,
    GroupScheme.GeneralLinear.gm_pointsEquiv_eq_affinePointsEquiv] at h
  have hscalar := Matrix.GeneralLinearGroup.map_scalar (n := Fin n)
    (GroupScheme.Corepresented.affineSectionsIso (R := RF) A).inv.hom.toRingHom
    (Gm.affineUnitsEquiv RF A x)
  apply Units.ext
  ext a b
  apply r.injective
  exact congrArg (fun m : Matrix.GeneralLinearGroup (Fin n) ((algΓ RF).obj Z).unop =>
    m.val a b) (h.trans hscalar.symm)

/-- The adelic point of `GL_n` of a positive real scalar idele lies in the subgroup by which
the positive quotient is formed. -/
theorem symm_scalar_mem_positiveRationalSubgroup (a : ℝ≥0ˣ) :
    (GeneralLinearGroupPoints.adelicHomeomorph F n).symm
        (AdelicGL.scalar F n (PositiveRealIdeles.full F a)) ∈
      positiveRationalSubgroup F GLG GmF zF := by
  let y := (Gm.affineUnitsEquiv RF A).symm (PositiveRealIdeles.full F a)
  have hy : Gm.affineUnitsEquiv RF A y = PositiveRealIdeles.full F a :=
    (Gm.affineUnitsEquiv RF A).apply_symm_apply _
  apply imageSubgroup_le_positiveRationalSubgroup
  refine ⟨y, mem_intrinsicSubgroup_gm F y (by rw [hy]; exact ⟨a, rfl⟩), ?_⟩
  apply (GeneralLinearGroupPoints.adelicHomeomorph F n).injective
  rw [adelicHomeomorph_scalarTorus, hy, ContinuousMulEquiv.apply_symm_apply]

/-- **Cuspidal realizations with positive descent have unitary central characters.** Let `K`
be a number field with compact adele quotient and `R` a cuspidal operator realization of
`GL_{r+1}` over `K` such that the function of every vector of `R` is the pullback, through the
adelic points of `GL_{r+1}` (`continuousGeneralLinearEquiv`), of a continuous function on the
quotient of these points by the positive real scalars and the rational points
(`PositiveRationalQuotient` for the scalar torus `Gₘ → GL_{r+1}`). Then the central character
of `R` is unitary. -/
def GeneralLinearFormClassUnitaryCentralCharacterStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (r : ℕ)
    (R : CuspidalOperatorRealization K r),
    (∀ f : R.Space, ∃ h : C(PositiveRationalQuotient K
        (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))
        (Gm (Spec (CommRingCat.of K)))
        (GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)), ℂ),
      continuousGeneralLinearEquiv K (r + 1)
          (positiveQuotientContinuousPullback K _ _ _ h) = R.realization.toContinuous f) →
    HasUnitaryCentralCharacter R

/-- The positive real scalars act trivially on functions pulled back from the positive
quotient, so the central character is trivial on them, hence unitary. -/
theorem generalLinearFormClassUnitaryCentralCharacter :
    GeneralLinearFormClassUnitaryCentralCharacterStatement.{u} := by
  intro K _ _ _ r R hdesc
  obtain ⟨χ, hχ, -⟩ := R.realization.existsUnique_hasCentralCharacter R.irreducible
  obtain ⟨f₀, x₀, h0⟩ := R.realization.exists_evaluate_ne_zero R.irreducible
  obtain ⟨h, hh⟩ := hdesc f₀
  have hinv (a : ℝ≥0ˣ) :
      Langlands.Automorphic.ContinuousRationalFunctions.evaluate K (r + 1)
          (R.realization.toContinuous f₀)
          (AdelicGL.scalar K (r + 1) (PositiveRealIdeles.full K a) * x₀) =
        Langlands.Automorphic.ContinuousRationalFunctions.evaluate K (r + 1)
          (R.realization.toContinuous f₀) x₀ := by
    rw [← hh]
    change h (LeftCosetSpace.mk _ ((GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)).symm
        (AdelicGL.scalar K (r + 1) (PositiveRealIdeles.full K a) * x₀))) =
      h (LeftCosetSpace.mk _ ((GeneralLinearGroupPoints.adelicHomeomorph K (r + 1)).symm x₀))
    rw [map_mul]
    exact congrArg h (LeftCosetSpace.mk_subgroup_mul _
      ⟨_, symm_scalar_mem_positiveRationalSubgroup K (r + 1) a⟩ _)
  have hone (a : ℝ≥0ˣ) : χ (ideleClassMap K (PositiveRealIdeles.full K a)) = 1 := by
    have hc := R.realization.centralCharacter_evaluate χ hχ f₀ (PositiveRealIdeles.full K a) x₀
    rw [hinv a] at hc
    apply Units.ext
    exact mul_right_cancel₀ h0 (hc.symm.trans (one_mul _).symm)
  exact ⟨χ, HeckeCharacter.isUnitary_of_positiveRealIdeles χ hone, hχ⟩

/-- If every vector of a cuspidal realization has a general-linear form class for the scalar
torus, its central character is unitary. -/
theorem hasUnitaryCentralCharacter_of_isGeneralLinearFormClass {K : Type u} [Field K]
    [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ} (R : CuspidalOperatorRealization K r)
    (φ : R.Space → Lp ℂ 2 (positiveRationalQuotientHaarMeasure K
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K))
      (Gm (Spec (CommRingCat.of K)))
      (GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K))))
    (hφ : ∀ f : R.Space, IsGeneralLinearFormClass K r (Gm (Spec (CommRingCat.of K)))
      (GroupScheme.GeneralLinear.scalarTorus (Fin (r + 1)) (CommRingCat.of K)) (φ f)
      (R.realization.toContinuous f)) :
    HasUnitaryCentralCharacter R :=
  generalLinearFormClassUnitaryCentralCharacter K r R fun f =>
    (hφ f).elim fun h hh => ⟨h, hh.1⟩

end Langlands.Automorphic.GroupSchemeFunctions
