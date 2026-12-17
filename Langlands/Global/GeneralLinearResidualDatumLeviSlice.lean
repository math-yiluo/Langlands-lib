import Langlands.Global.GeneralLinearResidualCoefficientReproduction
import Langlands.Global.GeneralLinearResidualDatumWeylParameter
import Langlands.Global.AdelicBlockLeviNormOneProduct
import Langlands.Global.AdelicBlockScalarModulus
import Langlands.Global.AdelicNormOneCanonicalTranslate
import Langlands.Global.AdelicIntertwiningLeviRestriction
import Langlands.Global.AdelicIntertwiningNormalizedLevi
import Langlands.Global.LocalWavePacketParabolicIsoTransport

/-! # Normalized standard Levi slices in matrix coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily
open AdelicBlockEisensteinGeometry
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open AdelicBlockDeterminantCharacter AdelicBlockParabolic AdelicBlockScalarSections
open Langlands.GeneralLinear (BlockShape)
open scoped NNReal
open private leviIso_inclusion from Langlands.Global.GeneralLinearResidualDatumWeylParameter
attribute [local instance] blockLeviCoordinatesAffine blockLeviCoordinatesFiniteType
  discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
local notation "M₀" => StandardParabolicFamily.M (fam) J
local notation "P₀" => StandardParabolicFamily.P (fam) J
local notation "MB" => blockLeviScheme (Fin n) 𝕜 (blockShapeWeight B)
local notation "PB" => blockParabolicScheme (Fin n) 𝕜 (blockShapeWeight B)
private local instance : IsAffine (PB).X.left := blockParabolic_isAffine F B
private local instance : LocallyOfFiniteType (PB).X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (isClosedSubgroup_blockParabolicHom (Fin n) 𝕜 (blockShapeWeight B))
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜

private theorem datumHalfModulus_split (a : RestrictionSplitCentre.canonicalSubgroup F M₀) :
    parameterPower F P₀ (halfModulusParameter F P₀) (AdelicGroupPoints.map F M₀ P₀ ((fam).l J) a.val) =
      (leviHalfCharacter F B (leviPointsHom B a.val) : ℂ) := by
  have ha := RestrictionSplitCentre.map_mem_canonicalSubgroup (leviIso F B) a.property
  choose z hz using fun i => exists_matrixLeviPoint_eq_positiveScalar F B ha i
  rw [← parameterRestrict_halfModulusParameter_iso (parabolicIso F B),
    parameterPower_levi_iso (parabolicIso F B) (leviIso F B) (leviIso_inclusion F B),
    AdelicBlockScalarModulus.parameterPower_halfModulus_of_blockScalar F B _
      (fun i => PositiveRealIdeles.full F (z i)) hz, matrixLeviPoint_leviIso]

/-- The standard family's half modulus is the positive matrix half character on
all Levi points, including those away from the split centre. -/
theorem datumHalfModulus (m : AdelicGroupPoints F M₀) :
    parameterPower F P₀ (halfModulusParameter F P₀) (AdelicGroupPoints.map F M₀ P₀ ((fam).l J) m) =
      (leviHalfCharacter F B (leviPointsHom B m) : ℂ) := by
  let hM := ((fam).isCompatible J).levi.isConnectedReductive
  let b := RestrictionSplitCentre.canonicalNormOneProjection hM m
  obtain ⟨a, ha⟩ := RestrictionSplitCentre.exists_canonicalSubgroup_mul_projection hM m
  have hb : ∀ i, determinantNorm F (B.size i) (leviPointsHom B b.val i) = 1 :=
    (mem_normOneSubgroup_iff_blockDeterminantNorm F B b.val).mp b.property
  have h1 : (leviHalfCharacter F B (leviPointsHom B b.val) : ℂ) = 1 := by
    simp only [coe_leviHalfCharacter, leviCharacter_apply, hb, one_pow, div_one, Finset.prod_const_one,
      Units.val_one, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one]
  change m = a.val * b.val at ha
  rw [ha, map_mul, InducedInnerProductIntegrable.parameterPower_mul,
    InducedInnerProductIntegrable.parameterPower_map_of_mem_normOne _ _ b.property, mul_one,
    datumHalfModulus_split, map_mul, map_mul, Units.val_mul, h1, mul_one]

/-- Normalized left translation by a point of the standard Levi. -/
def datumLeviSlice (φ : AdelicGroupPoints F G → ℂ) (g : AdelicGroupPoints F G)
    (m : AdelicGroupPoints F M₀) : ℂ :=
  let p := AdelicGroupPoints.map F M₀ P₀ ((fam).l J) m
  parameterPower F P₀ (-halfModulusParameter F P₀) p *
    φ (AdelicGroupPoints.map F P₀ G ((fam).p J) p * g)

theorem datumLeviSlice_eq (φ : AdelicGroupPoints F G → ℂ) (g : AdelicGroupPoints F G)
    (m : AdelicGroupPoints F M₀) :
    datumLeviSlice F B φ g m = (leviHalfCharacter F B (leviPointsHom B m) : ℂ)⁻¹ *
      (φ ∘ (adelicHomeomorph F n).symm) (B.leviEmbedding (Adeles F) (leviPointsHom B m) *
        adelicEquiv F n g) := by
  unfold datumLeviSlice
  dsimp only
  rw [parameterPower_neg, datumHalfModulus, leviEmbedding_leviPointsHom,
    map_comp_apply_of_hom]
  let p := AdelicGroupPoints.map F M₀ P₀ ((fam).l J) m
  let v := AdelicGroupPoints.map F P₀ G ((fam).p J) p
  change _ * φ (v * g) = _ * φ ((adelicEquiv F n).symm (adelicEquiv F n v * adelicEquiv F n g))
  rw [← map_mul, MulEquiv.symm_apply_apply]

attribute [local instance] cuspLeviTensorRationalGroup cuspLeviTensorContinuousGroup
  cuspLeviTensorSmoothGroup cuspLeviTensorStableGroup cuspLeviTensorFormsGroup
  cuspLeviTensorRealizationGroup

variable {F} [CompactSpace (AdeleQuotient F)] {b : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = n} {S : ∀ i, CuspidalOperatorRealization F (d i)}
local notation "D" => cuspidalDatumShape d hd
local notation "L₀" => StandardParabolicFamily.M (fam) (blockIndex F n D)
local notation "M" => FullLevi F D

/-- Restricting a product expansion to one block after arbitrary right translation
produces a linear combination of translates of coefficients in that block. -/
theorem mem_translatedCoefficientSpan_of_blockCoefficientSpan
    {f : M → ℂ} (hf : f ∈ blockCoefficientSpan F d hd S) (i : Fin b) (m p : M) :
    (fun y => f (Function.update m i y * p)) ∈ translatedCoefficientSpan (S i) := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨v, rfl⟩ := hf
    let E := fun j => (S j).realization.coefficientEvaluation F (v j)
    let c := ∏ j ∈ Finset.univ.erase i, E j (m j * p j)
    let p₀ : AdelicGL F (d i + 1) := p i
    have he : (fun y : AdelicGL F (d i + 1) => blockCoefficientProduct F d hd S v (Function.update m i y * p)) =
        c • (fun y => E i (y * p₀)) := by
      funext y
      change (∏ j, E j (Function.update m i y j * p j)) = c * E i (y * p₀)
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
      refine congrArg (· * E i (y * p₀)) (Finset.prod_congr rfl ?_)
      intro j hj
      rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
    apply (congrArg (fun h => h ∈ translatedCoefficientSpan (S i)) he).mpr
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨(v i, p₀), rfl⟩)
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

/-- The normalized left slice of an input section has translated coefficients
in each block, even when the point to its right is arbitrary. -/
theorem datumLeviSlice_mem_translatedCoefficientSpan
    {φ : AdelicGL F n → ℂ} (hφ : IsCuspidalDatumSection d hd S φ)
    (g : AdelicGroupPoints F G) (i : Fin b) (m : M)
    (u : AdelicGL F (d i + 1) → AdelicGroupPoints F L₀)
    (hu : ∀ y, leviPointsHom D (u y) = Function.update m i y) :
    (fun y => datumLeviSlice F D (φ ∘ adelicHomeomorph F n) g (u y)) ∈
      translatedCoefficientSpan (S i) := by
  obtain ⟨p, k, hg⟩ := exists_parabolic_mul_standardCompact F D (adelicEquiv F n g)
  have hN : ∀ (v : (D).unipotentRadical (Adeles F)) (x : AdelicGL F n), φ (v.val.val * x) = φ x :=
    fun v x => hφ.2.2.2.1 ⟨v.val.val, Subgroup.mem_map.mpr ⟨v.val, v.property, rfl⟩⟩ x
  have he : (fun y => datumLeviSlice F D (φ ∘ adelicHomeomorph F n) g (u y)) =
      (parabolicHalfCharacter F D p : ℂ) • (fun y => normalizedSlice F D φ k
        (Function.update m i y * (D).leviProjection (Adeles F) p)) := by
    funext y
    rw [datumLeviSlice_eq, hu, hg, Function.comp_apply, Function.comp_apply,
      (adelicHomeomorph F n).apply_symm_apply _]
    exact leviHalfCharacter_inv_mul_apply F D φ hN _ p k
  rw [he]
  exact Submodule.smul_mem _ _ (mem_translatedCoefficientSpan_of_blockCoefficientSpan
    (f := normalizedSlice F D φ k) (S := S) (hφ.2.2.2.2 k) i m _)

end Langlands.Global.GeneralLinearResidual
