import Langlands.Shimura.Unitary.HarrisNormOneCompactQuotient
import Langlands.Shimura.Unitary.ClozelScalarUnitaryNormalization
import Langlands.Global.CompactQuotientFixedLevelRestriction

/-! # The canonical quotient map for the Harris division groups -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "T" => Gm (Spec R)
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "scalar" => AdelicGroupPoints.map ℚ (T).toGrp G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Γ" => canonicalRationalSubgroup ℚ G
local notation "Δ" => canonicalRationalSubgroup ℚ U
local notation "Γq" => AdelicGroupPoints.rationalSubgroup ℚ G
local notation "Δq" => AdelicGroupPoints.rationalSubgroup ℚ U

variable (hD : D.IsDivision)

include hD in
/-- In the division case the canonical unitary quotient is the quotient by principal points. -/
theorem clozelCanonicalUnitarySubgroup_eq : Δ = Δq := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos («R» := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  have hU : IsAnisotropic U :=
    AlgebraInvolution.SchemeModel.unitaryGroupScheme_isAnisotropic D.rationalBasis
      D.rationalInvolution hD
  let T₀ := canonicalTorus ℚ U
  let i₀ := canonicalComponent ℚ U
  have hi := isSplitComponent_canonicalComponent ℚ U
  obtain ⟨I, _, ⟨e⟩⟩ := hi.1.1.1
  haveI : IsEmpty I := hU.isEmpty_of_isSplitSubtorus hi.1.1 I e
  let B := (algSpec R).obj (op (CommAlgCat.of ℚ (Adeles ℚ)))
  let b := ((yonedaGrp.mapIso e).app (op B)).groupIsoToMulEquiv.trans
    (splitTorus.pointsEquiv I B)
  have hb : PositiveRealTorus.imageSubgroup ℚ T₀ U i₀ = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro _ ⟨s, _, rfl⟩
    have hs : s = 1 := b.injective (Subsingleton.elim _ _)
    rw [hs, map_one]
    exact Subgroup.one_mem _
  change canonicalSubgroup ℚ U ⊔ Δq = Δq
  rw [canonicalSubgroup_eq_imageSubgroup, hb, bot_sup_eq]

include hD in
/-- The canonical similitude quotient uses positive rational-field homotheties and
principal similitudes. -/
theorem clozelCanonicalSimilitudeSubgroup_eq :
    Γ = PositiveRealTorus.imageSubgroup ℚ T G S ⊔ Γq := by
  have : Nontrivial A := Module.nontrivial_of_finrank_pos («R» := F) (by
    rw [D.dimension]
    have := D.rank_gt_one
    positivity)
  have hS : IsSplitComponent S :=
    AlgebraInvolution.SchemeModel.scalarTorus_isSplitComponent D.rationalBasis
      D.rationalInvolution hD
  change canonicalSubgroup ℚ G ⊔ Γq = _
  rw [imageSubgroup_eq_canonicalSubgroup hS]

include hD in
theorem clozelCanonicalUnitarySubgroup_le_comap : Δ ≤ (Γ).comap (unitary).toMonoidHom := by
  rw [D.clozelCanonicalUnitarySubgroup_eq hD, D.clozelCanonicalSimilitudeSubgroup_eq hD]
  rintro _ ⟨q, rfl⟩
  apply (show Γq ≤ PositiveRealTorus.imageSubgroup ℚ T G S ⊔ Γq from le_sup_right)
  refine ⟨GroupScheme.affinePointsTarget U D.rationalUnitaryInclusion (CommAlgCat.of ℚ ℚ) q, ?_⟩
  exact DFunLike.congr_fun (rational_naturality ℚ U D.rationalUnitaryInclusion) q

/-- The unitary inclusion induces the map of actual canonical adelic quotients. -/
def clozelUnitaryQuotientMap : CanonicalQuotient ℚ U → CanonicalQuotient ℚ G :=
  LeftCosetSpace.subgroupQuotientMap Γ Δ (unitary).toMonoidHom
    (D.clozelCanonicalUnitarySubgroup_le_comap hD)

@[simp] theorem clozelUnitaryQuotientMap_mk (u : Uₐ) :
    D.clozelUnitaryQuotientMap hD (LeftCosetSpace.mk Δ u) = LeftCosetSpace.mk Γ (unitary u) :=
  rfl

theorem continuous_clozelUnitaryQuotientMap : Continuous (D.clozelUnitaryQuotientMap hD) :=
  LeftCosetSpace.continuous_subgroupQuotientMap Γ Δ (unitary).toMonoidHom
    (D.clozelCanonicalUnitarySubgroup_le_comap hD) (unitary).continuous

theorem clozelUnitaryQuotientMap_rightTranslate (u : Uₐ) (x : CanonicalQuotient ℚ U) :
    D.clozelUnitaryQuotientMap hD (LeftCosetSpace.rightTranslate Δ u x) =
      LeftCosetSpace.rightTranslate Γ (unitary u) (D.clozelUnitaryQuotientMap hD x) :=
  LeftCosetSpace.subgroupQuotientMap_rightTranslate Γ Δ (unitary).toMonoidHom
    (D.clozelCanonicalUnitarySubgroup_le_comap hD) u x

private def leftInvarianceSubgroup (f : C(Gₐ, ℂ)) : Subgroup Gₐ where
  carrier := {a | ∀ x : Gₐ, f (a * x) = f x}
  one_mem' := fun x => by rw [one_mul]
  mul_mem' := fun ha hb x => by rw [mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha x
    exact (by simpa only [mul_inv_cancel_left] using ha (a⁻¹ * x) :
      f x = f (a⁻¹ * x)).symm

variable (e : ℕ) (χ : HeckeCharacter ℚ)
  (hχ : ∀ t : ℝˣ, χ.onIdeles (RationalIdeleSign.realInclusion t) =
    RationalIdeleSign.complexOfRealUnit t ^ e)
  (f : C(AdelicGroupPoints ℚ D.rationalGroupScheme, ℂ))
  (hfq : ∀ (q : RationalGroupPoints ℚ D.rationalGroupScheme)
    (x : AdelicGroupPoints ℚ D.rationalGroupScheme),
      f (rational ℚ D.rationalGroupScheme q * x) = f x)
  (hfs : ∀ (s : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp)
    (x : AdelicGroupPoints ℚ D.rationalGroupScheme),
      f (AdelicGroupPoints.map ℚ _ D.rationalGroupScheme
        (AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution) s * x) =
        (clozelUnitaryScalarCharacterOnPoints χ s : ℂ) * f x)

include hD hχ hfq hfs in
theorem clozelCanonicalLeftInvariant : ∀ a ∈ Γ, ∀ x : Gₐ, f (a * x) = f x := by
  change Γ ≤ D.leftInvarianceSubgroup f
  rw [D.clozelCanonicalSimilitudeSubgroup_eq hD]
  refine sup_le ?_ ?_
  · rintro _ ⟨s, hs, rfl⟩ x
    have he := clozelUnitaryScalarCharacterOnPoints_of_mem_intrinsicSubgroup e χ hχ hs
    change f (AdelicGroupPoints.map ℚ _ D.rationalGroupScheme
      (AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution) s * x) = f x
    rw [hfs, he, Units.val_one, one_mul]
  · rintro _ ⟨q, rfl⟩
    exact hfq q

/-- A continuous adelic function with the normalized scalar covariance descends
to the canonical quotient. -/
def clozelCanonicalContinuousFunction : C(CanonicalQuotient ℚ G, ℂ) :=
  let h (a : Γ) := D.clozelCanonicalLeftInvariant hD e χ hχ f hfq hfs a a.property
  ⟨LeftCosetSpace.lift Γ f h, LeftCosetSpace.continuous_lift Γ f h f.continuous⟩

@[simp] theorem clozelCanonicalContinuousFunction_mk (x : Gₐ) :
    D.clozelCanonicalContinuousFunction hD e χ hχ f hfq hfs (LeftCosetSpace.mk Γ x) = f x :=
  rfl

end Langlands.Shimura.CentralSimpleUnitaryData
