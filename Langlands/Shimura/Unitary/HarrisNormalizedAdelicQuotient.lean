import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide

/-! # The compact normalized adelic quotient for the Harris similitude group -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme KottwitzReal

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "GmQ" => Gm (Spec (CommRingCat.of ℚ))
local notation "i" => SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints

omit [IsScalarTower E F A] in
private theorem scalarTorusPoint_image
    (y : AdelicGroupPoints ℚ (GmQ).toGrp)
    (hy : y ∈ PositiveRealTorus.intrinsicSubgroup ℚ GmQ) :
    ∃ r : positiveRealScalars,
      D.adelicPointsContinuousEquiv (PositiveRealTorus.pointMap ℚ (GmQ).toGrp G (Adeles ℚ) i y) =
        (scalarPoint σ r.val, 1) := by
  have hId : Lie.characterValue (𝟙 GmQ) y =
      Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) y := by
    change Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ))
      (y ≫ 𝟙 _) = _
    rw [Category.comp_id]
  have hpos := (PositiveRealTorus.mem_intrinsicSubgroup_iff ℚ GmQ y).mp hy (𝟙 GmQ)
  rw [hId] at hpos
  obtain ⟨t, ht⟩ := hpos
  let a := PositiveRealIdeles.full ℚ t
  have ht0 : 0 < (t.val : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr t.ne_zero)
  let r : positiveRealScalars := ⟨Units.mk0 (t.val : ℝ) ht0.ne', ht0⟩
  let w : AdelicGroupPoints ℚ G := y ≫ (i).hom.hom
  refine ⟨r, ?_⟩
  change D.adelicPointsContinuousEquiv w = _
  have hA : SchemeModel.affinePointsEquiv D.rationalBasis σ (CommAlgCat.of ℚ (Adeles ℚ)) w =
      ((σ).baseChange (Adeles ℚ)).scalarSimilitude a := by
    rw [show w = y ≫ (i).hom.hom by rfl, SchemeModel.affinePointsEquiv_scalarTorus, ← ht]
  have naturality {B : CommAlgCat ℚ} (f : CommAlgCat.of ℚ (Adeles ℚ) ⟶ B) :
      SchemeModel.affinePointsEquiv D.rationalBasis σ B ((G).affinePointMap f w) =
        (σ).pointsMap f.hom (SchemeModel.affinePointsEquiv D.rationalBasis σ _ w) :=
    SchemeModel.affinePointsEquiv_naturality D.rationalBasis σ f w
  let fi := AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
  let ff := AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
  have hi : fi a.val = RationalRealAdelicPoints.infiniteRealAlgebraMap (t.val : ℝ) := by
    funext v
    have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    rw [RationalRealAdelicPoints.infiniteRealAlgebraMap_apply_infinitePlace]
    change PositiveRealIdeles.realEmbedding ℚ Rat.infinitePlace (t.val : ℝ) = _
    rw [PositiveRealIdeles.realEmbedding, dite_eq_left Rat.isReal_infinitePlace]
    rfl
  rw [adelicPointsContinuousEquiv_apply]
  apply Prod.ext
  · let : Module.Finite ℚ A := D.finite_rat
    change (σ).pointsMap
      RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom
      (SchemeModel.affinePointsEquiv D.rationalBasis σ (CommAlgCat.of ℚ (InfiniteAdeles ℚ))
        ((G).affinePointMap (CommAlgCat.ofHom (X := Adeles ℚ) fi) w)) = _
    rw [naturality, hA, pointsMap_scalarSimilitude, pointsMap_scalarSimilitude]
    change _ = ((σ).baseChange ℝ).scalarSimilitude r.val
    congr 1
    apply Units.ext
    change RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm (fi a.val) = t.val
    rw [hi]
    exact RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm_apply_apply _
  · change SchemeModel.affinePointsEquiv D.rationalBasis σ (CommAlgCat.of ℚ (FiniteAdeles ℚ))
      ((G).affinePointMap (CommAlgCat.ofHom (X := Adeles ℚ) ff) w) = 1
    rw [naturality, hA, pointsMap_scalarSimilitude]
    have hf : Units.map ff.toRingHom.toMonoidHom a = 1 := Units.ext rfl
    exact (congrArg ((σ).baseChange (FiniteAdeles ℚ)).scalarSimilitude hf).trans
      (_root_.map_one _)

/-- Normalize only the real multiplier by removing the positive real scalar. The
projection preserves the real multiplier sign and every finite component. -/
def normalizedAdelicProjection : D.AdelicPoints →ₜ* (G₁ × Gf) := by
  let : Module.Finite ℚ A := D.finite_rat
  let e := (splitCentreContinuousEquiv σ).symm
  exact
    { toMonoidHom := ((MonoidHom.snd _ _).comp e.toMonoidHom).prodMap (MonoidHom.id Gf)
      continuous_toFun := (continuous_snd.comp (e.continuous.comp continuous_fst)).prodMk
        continuous_snd }

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
theorem normalizedAdelicProjection_apply (x : D.AdelicPoints) :
    D.normalizedAdelicProjection x = (normalized σ x.1, x.2) := rfl

omit [IsScalarTower ℚ F A] [IsScalarTower E F A] in
private theorem normalizedAdelicProjection_surjective :
    Function.Surjective D.normalizedAdelicProjection := by
  let : Module.Finite ℚ A := D.finite_rat
  intro x
  refine ⟨(x.1.val, x.2), ?_⟩
  rw [normalizedAdelicProjection_apply]
  exact Prod.ext (by simpa only [Subgroup.coe_one, one_mul, _root_.map_one] using
    normalized_scalarPoint_mul_normOne σ 1 x.1) rfl

/-- The rational diagonal with values in the product of the normalized real and finite adelic groups. -/
def normalizedRationalDiagonal : (σ).similitudes →* (G₁ × Gf) :=
  KottwitzGlobal.rationalPoint σ

variable {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- For a division datum the rational left quotient of the actual normalized real
group times the finite adelic group is compact. -/
def HarrisNormalizedAdelicCompactnessStatement
    {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
    [IsTotallyComplex F] [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F] [Ring A]
    [Algebra F A] [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
    [IsScalarTower E F A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n) : Prop :=
  D.IsDivision → CompactSpace (LeftCosetSpace D.normalizedRationalDiagonal.range)

include C in
/-- Removing the positive scalar component identifies the compactness input for the
normalized adelic quotient. -/
theorem compactSpace_harrisNormalizedAdelicQuotient :
    D.HarrisNormalizedAdelicCompactnessStatement := by
  intro hD
  let Γ := D.normalizedRationalDiagonal.range
  let Z := PositiveRealTorus.imageSubgroup ℚ GmQ G i
  let R := AdelicGroupPoints.rationalSubgroup ℚ G
  let e : AdelicGroupPoints ℚ G →ₜ* D.AdelicPoints :=
    { toMonoidHom := D.adelicPointsContinuousEquiv.toMonoidHom
      continuous_toFun := D.adelicPointsContinuousEquiv.continuous }
  let q := D.normalizedAdelicProjection.comp e
  have hZ : Z.map q.toMonoidHom = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨r, hr⟩ := D.scalarTorusPoint_image y hy
    change D.normalizedAdelicProjection (D.adelicPointsContinuousEquiv _) ∈
      (⊥ : Subgroup (G₁ × Gf))
    rw [hr, normalizedAdelicProjection_apply, Subgroup.mem_bot]
    have hnorm : normalized σ (scalarPoint σ r.val) = (1 : G₁) := by
      simpa only [Subgroup.coe_one, mul_one] using normalized_scalarPoint_mul_normOne σ r 1
    exact congrArg (fun z : G₁ => (z, (1 : Gf))) hnorm
  have hR : R.map q.toMonoidHom = Γ := by
    change R.map (D.normalizedAdelicProjection.toMonoidHom.comp
      D.adelicPointsContinuousEquiv.toMonoidHom) = _
    rw [← Subgroup.map_map, D.map_rationalSubgroup_adelicPointsContinuousEquiv]
    exact (MonoidHom.range_comp _ _).symm
  have hΓ : (Z ⊔ R).map q.toMonoidHom = Γ := by rw [Subgroup.map_sup, hZ, hR, bot_sup_eq]
  let f (x : AdelicGroupPoints ℚ G) := LeftCosetSpace.mk Γ (q x)
  have hf (s : ↥(Z ⊔ R)) (x : AdelicGroupPoints ℚ G) : f (s.val * x) = f x := by
    have hs : q s.val ∈ Γ := hΓ ▸ Subgroup.mem_map_of_mem q.toMonoidHom s.property
    change LeftCosetSpace.mk Γ (q (s.val * x)) = _
    rw [_root_.map_mul]
    exact LeftCosetSpace.mk_subgroup_mul Γ ⟨q s.val, hs⟩ (q x)
  let Fq := LeftCosetSpace.lift (Z ⊔ R) f hf
  have hFq : Continuous Fq := LeftCosetSpace.continuous_lift _ _ _
    ((LeftCosetSpace.continuous_mk Γ).comp q.continuous)
  have hsurj : Function.Surjective Fq := by
    intro x
    obtain ⟨y, rfl⟩ := LeftCosetSpace.mk_surjective Γ x
    obtain ⟨z, hz⟩ := D.normalizedAdelicProjection_surjective y
    exact ⟨LeftCosetSpace.mk (Z ⊔ R) (D.adelicPointsContinuousEquiv.symm z), by
      change LeftCosetSpace.mk Γ
        (D.normalizedAdelicProjection (D.adelicPointsContinuousEquiv
          (D.adelicPointsContinuousEquiv.symm z))) = _
      rw [ContinuousMulEquiv.apply_symm_apply, hz]⟩
  let : CompactSpace (LeftCosetSpace (Z ⊔ R)) := (D.compactScalarAndUnitaryQuotients C hD).2
  exact hsurj.compactSpace hFq

end Langlands.Shimura.CentralSimpleUnitaryData
