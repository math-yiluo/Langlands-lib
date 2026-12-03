import Langlands.Shimura.Unitary.GroupSchemeBaseChange
import Langlands.Shimura.Unitary.DivisionCondition
import Langlands.GroupScheme.FiniteAlgebraDivisionSplitTorusCentral
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.Global.AdelicSpringerCentralCompactnessProof
import Langlands.Global.AdelicNormOneCompactCover
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof

/-! # The canonical quotient of the unitary group of a division datum -/

noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct
open NumberField _root_.Algebra
open Langlands.GroupScheme Langlands.Global Langlands.Global.RestrictionSplitCentre

namespace Langlands.Shimura.CentralSimpleUnitaryData

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Qbase" => CommRingCat.of ℚ
local notation "G₀" => D.rationalUnitaryGroupScheme
local notation "U" => FiniteAlgebraUnits.groupScheme D.rationalBasis

private def unitaryUnitsOnPoints (T : Over (Spec Qbase)) :
    (T ⟶ (G₀).X) →* (T ⟶ (U).X) :=
  (FiniteAlgebraUnits.pointsEquiv D.rationalBasis T).symm.toMonoidHom.comp
    (Subgroup.subtype _ |>.comp (D.rationalUnitaryPointsEquiv T).toMonoidHom)

private theorem unitaryUnitsOnPoints_naturality {T T' : Over (Spec Qbase)}
    (a : T' ⟶ T) (x : T ⟶ (G₀).X) :
    unitaryUnitsOnPoints D T' (a ≫ x) = a ≫ unitaryUnitsOnPoints D T x := by
  apply (FiniteAlgebraUnits.pointsEquiv D.rationalBasis T').injective
  rw [FiniteAlgebraUnits.pointsEquiv_naturality]
  simp only [unitaryUnitsOnPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.apply_symm_apply, Subgroup.subtype_apply]
  exact AlgebraInvolution.SchemeModel.unitaryPointsEquiv_naturality D.rationalBasis
    D.toSecondKindInvolution.rationalInvolution a x

/-- The homomorphism that sends a unitary point to the underlying algebra unit. -/
def rationalUnitaryToUnits : G₀ ⟶ U :=
  GroupScheme.homOfPoints (unitaryUnitsOnPoints D) (unitaryUnitsOnPoints_naturality D)

@[simp] theorem rationalUnitaryToUnits_points (T : Over (Spec Qbase)) (x : T ⟶ (G₀).X) :
    FiniteAlgebraUnits.pointsEquiv D.rationalBasis T
      (x ≫ D.rationalUnitaryToUnits.hom.hom) = (D.rationalUnitaryPointsEquiv T x).val := by
  rw [rationalUnitaryToUnits, GroupScheme.comp_homOfPoints (unitaryUnitsOnPoints D)
    (unitaryUnitsOnPoints_naturality D) T x]
  exact MulEquiv.apply_symm_apply _ _

set_option maxHeartbeats 800000 in
private theorem splitTorusPoint_sq (hD : D.IsDivision) (I : Type) [Fintype I] [DecidableEq I]
    (i : splitTorus (Spec Qbase) I ⟶ G₀) (S : CommAlgCat Qbase) (t : I → Sˣ) :
    let x := (splitTorus.algebraPointsEquiv I S).symm t ≫ i.hom.hom
    x ^ 2 = 1 := by
  let T := (algSpec Qbase).obj (op S)
  let S' := ((algΓ Qbase).obj T).unop
  let f := (Corepresented.affineSectionsIso S).inv.hom
  let j := i ≫ D.rationalUnitaryToUnits
  let x := (splitTorus.algebraPointsEquiv I S).symm t ≫ i.hom.hom
  let z := D.rationalUnitaryPointsEquiv T x
  let g := FiniteAlgebraUnits.affinePointsEquiv D.rationalBasis S
    ((splitTorus.algebraPointsEquiv I S).symm t ≫ j.hom.hom)
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  obtain ⟨m, k, hk⟩ := FiniteAlgebraUnits.exists_torusCoefficientElement_ne_zero
    D.rationalBasis I j
  let y := FiniteAlgebraUnits.torusCoefficientElement D.rationalBasis I j m k
  let c : S := (splitTorus.exponentValue I t (Multiplicative.ofAdd m) : S)
  have he := FiniteAlgebraUnits.torusCoefficientElement_eigen_affine D.rationalBasis I j m k S t
  change (1 ⊗ₜ[ℚ] y) * (g⁻¹ : (S ⊗[ℚ] A)ˣ).val = c • (1 ⊗ₜ[ℚ] y) at he
  have hu : IsUnit ((1 : S) ⊗ₜ[ℚ] y) :=
    (hD y hk).map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] S ⊗[ℚ] A)
  have hg : (g⁻¹ : (S ⊗[ℚ] A)ˣ).val = algebraMap S (S ⊗[ℚ] A) c := by
    apply hu.mul_left_cancel
    rw [he, Algebra.smul_def, Algebra.commutes]
  have hz : z.val = Units.map (Algebra.TensorProduct.map f (AlgHom.id ℚ A)).toMonoidHom g := by
    have h := Corepresented.pointsEquiv_eq_affinePointsEquiv
      (FiniteAlgebraUnits.functor ℚ A) (FiniteAlgebraUnits.corepresentableBy D.rationalBasis) S
      ((splitTorus.algebraPointsEquiv I S).symm t ≫ j.hom.hom)
    change FiniteAlgebraUnits.pointsEquiv D.rationalBasis T
      ((splitTorus.algebraPointsEquiv I S).symm t ≫ j.hom.hom) =
        Units.map (Algebra.TensorProduct.map f (AlgHom.id ℚ A)).toMonoidHom g at h
    rw [show (splitTorus.algebraPointsEquiv I S).symm t ≫ j.hom.hom =
      x ≫ D.rationalUnitaryToUnits.hom.hom from (Category.assoc _ _ _).symm,
      rationalUnitaryToUnits_points] at h
    exact h
  have hs : (z⁻¹).val.val = algebraMap S' (S' ⊗[ℚ] A) (f c) := by
    change (z.val⁻¹ : (S' ⊗[ℚ] A)ˣ).val = _
    rw [hz, ← map_inv]
    change Algebra.TensorProduct.map f (AlgHom.id ℚ A) (g⁻¹ : (S ⊗[ℚ] A)ˣ).val = _
    rw [hg]
    simp [Algebra.TensorProduct.algebraMap_apply]
  have hunit := ((D.toSecondKindInvolution.rationalInvolution.baseChange S').mem_unitary_iff
    (z⁻¹).val).mp (z⁻¹).property
  have hsq : (z⁻¹) ^ 2 = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (z⁻¹).val.val ^ 2 = 1
    rw [pow_two, hs]
    rw [hs, AlgebraInvolution.apply_algebraMap] at hunit
    exact hunit
  apply (D.rationalUnitaryPointsEquiv T).injective
  rw [map_pow, map_one]
  change z ^ 2 = 1
  simpa only [← inv_pow, inv_inv, inv_one] using congrArg Inv.inv hsq

/-- The rational unitary group of a division datum is anisotropic. -/
theorem isAnisotropic_rationalUnitaryGroupScheme (hD : D.IsDivision) : IsAnisotropic G₀ := by
  classical
  refine isAnisotropic_iff.mpr fun I _ i hi => ⟨fun a => ?_⟩
  let := Fintype.ofFinite I
  have := hi.mono_overHom
  let S := CommAlgCat.of Qbase ℚ
  let t : I → Sˣ := fun _ => Units.mk0 2 (by norm_num)
  let e := splitTorus.algebraPointsEquiv (R := Qbase) I S
  let x := e.symm t
  have hx : (x ≫ i.hom.hom) ^ 2 = 1 := splitTorusPoint_sq D hD I i S t
  have hx' : x ^ 2 = 1 := by
    apply (cancel_mono i.hom.hom).mp
    let f := (splitTorus (Spec Qbase) I).affinePointsTarget i S
    change f (x ^ 2) = f 1
    rw [map_pow f, map_one f]
    exact hx
  have hval := congrArg (fun z : I → Sˣ => (z a : ℚ)) ((map_pow e x 2).symm.trans
    ((congrArg e hx').trans (map_one e)))
  have hbad : (2 : ℚ) ^ 2 = 1 := by
    simpa [x, t, e] using hval
  norm_num at hbad

/-- The canonical subgroup of positive split-centre points is trivial for the division
unitary group. -/
theorem rationalUnitaryCanonicalSubgroup_eq_bot (hD : D.IsDivision) :
    canonicalSubgroup ℚ G₀ = ⊥ := by
  have hs := isSplitComponent_canonicalComponent ℚ G₀
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let := Fintype.ofFinite I
  have := (D.isAnisotropic_rationalUnitaryGroupScheme hD).isEmpty_of_isSplitSubtorus hs.1.1 I e
  rw [canonicalSubgroup_eq_imageSubgroup]
  refine le_antisymm ?_ bot_le
  rintro _ ⟨x, _, rfl⟩
  rw [Subgroup.mem_bot]
  have hx : x = 1 :=
    (PositiveRealTorus.coordinates ℚ I (canonicalTorus ℚ G₀) e (Adeles ℚ)).injective
      (Subsingleton.elim _ _)
  rw [hx, map_one]

/-- The canonical adelic quotient of the rational unitary group of a division datum
is compact. -/
theorem compactSpace_rationalUnitaryCanonicalQuotient (hD : D.IsDivision)
    (hG₀ : IsConnectedReductive G₀) : CompactSpace (CanonicalQuotient ℚ G₀) := by
  have : IsAffineHom (G₀).X.hom := isAffineHom_of_isAffine _
  have hs := isSplitComponent_canonicalComponent ℚ G₀
  have hc : IsCentral (canonicalComponent ℚ G₀) := hs.1.2
  have ha := D.isAnisotropic_rationalUnitaryGroupScheme hD
  have hmax : IsMaximalSplitTorus (canonicalComponent ℚ G₀) := by
    refine ⟨hs.1.1, fun T i hi f _ => ?_⟩
    have := ha.subsingleton_hom_of_isSplitSubtorus hs.1.1 (canonicalTorus ℚ G₀).toGrp
    have := ha.subsingleton_hom_of_isSplitSubtorus hi T.toGrp
    let g : T.toGrp ⟶ (canonicalTorus ℚ G₀).toGrp :=
      GroupScheme.homOfPoints (fun _ => 1) (fun a _ => (MonObj.comp_one a).symm)
    exact ⟨⟨g, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  have : CompactSpace (AdelicGroupPoints.NormOneRationalQuotient ℚ G₀) :=
    AdelicGroupPoints.HasCompactNormOneRationalCover.compactSpace
      (AdelicSiegelFactors.centralSplitCompactQuotient ℚ G₀ hG₀ _ _ hmax hc)
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  let := Fintype.ofFinite I
  have hi := canonical_characterRestrict_injective ℚ G₀ centralSplitTorusCharacter hG₀
  have := canonical_finiteIndex ℚ G₀ hG₀
  exact (normOneQuotientHomeomorph ℚ G₀ hi
    (canonicalSubgroup_eq_imageSubgroup ℚ G₀) I e hc).compactSpace

end Langlands.Shimura.CentralSimpleUnitaryData
