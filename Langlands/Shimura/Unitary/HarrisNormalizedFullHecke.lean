import Langlands.Shimura.Unitary.HarrisNormalizedRelativeHecke
import Langlands.Shimura.Unitary.SimilitudeCoefficientUnitaryDifferential
import Langlands.Shimura.Unitary.SimilitudeCentralTensorTriviality
import Langlands.Shimura.Unitary.SimilitudeNormOneRelativeCohomology
import Langlands.Representation.Archimedean.RelativeCohomologyRestrictionNaturality

/-! # The full similitude pair and normalized section cohomology -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra _root_.CategoryTheory CategoryTheory.Limits KottwitzReal
  Langlands.Archimedean HarishChandraPair Langlands.Analysis Langlands.Cohomology groupCohomology
  Langlands.Shimura.LevelHecke
open scoped Classical TensorProduct ContDiff

attribute [local instance 100] LieRing.ofAssociativeRing

section Inverse

variable {K L V W : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρV : Representation ℂ K V} {πV : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρW : Representation ℂ K W} {πW : L →ₗ⁅ℂ⁆ Module.End ℂ W}

/-- A two-sided inverse of a coefficient intertwiner is a coefficient intertwiner. -/
theorem mem_coefficientIntertwiners_of_inverse (f : coefficientIntertwiners ρV πV ρW πW)
    {g : W →ₗ[ℂ] V} (hgf : ∀ v, g (f.1 v) = v) (hfg : ∀ w, f.1 (g w) = w) :
    g ∈ coefficientIntertwiners ρW πW ρV πV := by
  obtain ⟨hK, hL⟩ := mem_coefficientIntertwiners.mp f.2
  refine mem_coefficientIntertwiners.mpr ⟨fun k w => ?_, fun x w => ?_⟩
  · calc g (ρW k w) = g (ρW k (f.1 (g w))) := by rw [hfg]
      _ = g (f.1 (ρV k (g w))) := by rw [hK]
      _ = ρV k (g w) := hgf _
  · calc g (πW x w) = g (πW x (f.1 (g w))) := by rw [hfg]
      _ = g (f.1 (πV x (g w))) := by rw [hL]
      _ = πV x (g w) := hgf _

end Inverse

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [IsScalarTower E F A]
  [Module.Finite ℚ A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)
  {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)
  (χ : positiveRealScalars →* ℂˣ) (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Kc" => harrisUnitaryCompact (r + 1) I d
local notation "Q" => harrisUnitaryStabilizerPair (r + 1) I d
local notation "P" => D.archimedeanPair C
local notation "z" => D.positiveRealScalarStabilizer C
local notation "hz" => D.positiveRealScalarStabilizer_commute C
local notation "had" => D.positiveRealScalarStabilizer_ad C
local notation "inc" => D.actualUnitaryPairInclusion C
local notation "Aχ" => D.automorphicCharacterForms C z χ
local notation "σA" => D.automorphicCharacterFiniteAction C z χ
local notation "Forms" => fixedVectors (R := ℂ) (V := Aχ) (σA) U.subgroup
local notation "Wχ" => D.coefficientCharacterVectors C z χ⁻¹ ρ
local notation "ρA" => D.automorphicCharacterLevelKAction C z χ hz U.subgroup
local notation "πA" => D.automorphicCharacterLevelLieAction C z χ had U.subgroup
local notation "ρW" => D.coefficientCharacterKAction C z χ⁻¹ hz ρ
local notation "πW" => D.coefficientCharacterLieAction C z χ⁻¹ had ρ
local notation "ρP" => (ρA).tprod ρW
local notation "πP" => lieTensorRepresentation (πA) (πW)
local notation "τ" => D.coefficientRepresentation ρ
local notation "ξ" => D.unitaryCoefficientLie C ρ
local notation "ρQ" => D.harrisLevelUnitaryKAction C U χ
local notation "πQ" => D.harrisLevelUnitaryLieAction C U χ
local notation "ρu" => D.normalizedUnitaryCoefficientRep C τ
local notation "ρw" => (ρu).comp (Kc).subtype
local notation "ρT" => (ρQ).tprod ρw
local notation "πT" => lieTensorRepresentation (πQ) ξ
local notation "Hk(" g ")" => (doubleCoset U g : LevelHeckeAlgebra ℂ U.subgroup)

private local instance : AddCommGroup Aχ := Submodule.addCommGroup _
private local instance : AddCommGroup Forms := Submodule.addCommGroup _
private local instance : AddCommGroup Wχ := Submodule.addCommGroup _

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
/-- If every coefficient vector has the inverse positive scalar character, the positive real
scalars act on the coefficients by that inverse character. -/
theorem coefficientRepresentation_positiveScalar_of_eq_top (htop : Wχ = ⊤)
    (a : positiveRealScalars) (w : ℂ ⊗[K] W) :
    τ (scalarPoint D.rationalInvolution a.val) w = (χ a : ℂ)⁻¹ • w := by
  have hw : w ∈ Wχ := htop ▸ Submodule.mem_top
  have h := hw a
  change τ (scalarPoint D.rationalInvolution a.val) w = ((χ⁻¹) a : ℂ) • w at h
  rw [h, MonoidHom.inv_apply, Units.val_inv_eq_inv_val]

omit [Module.Finite K W] in
/-- The inclusion of the inverse character coefficients, tensored with the fixed forms, as an
intertwiner from the restriction of the full pair actions to the unitary pair actions. -/
def normalizedCharacterTensorInclusion :
    coefficientIntertwiners ((ρP).comp (inc).groupHom) ((πP).comp (inc).lieHom) ρT πT :=
  ⟨(Wχ).subtype.lTensor Forms, mem_coefficientIntertwiners.mpr
    ⟨fun k v => by
      have h : (Wχ).subtype.lTensor Forms ∘ₗ ((ρP).comp (inc).groupHom) k =
          ρT k ∘ₗ (Wχ).subtype.lTensor Forms := by
        apply TensorProduct.ext'
        intro f w
        rfl
      exact LinearMap.congr_fun h v,
     fun X v => by
      have h : (Wχ).subtype.lTensor Forms ∘ₗ ((πP).comp (inc).lieHom) X =
          πT X ∘ₗ (Wχ).subtype.lTensor Forms := by
        apply TensorProduct.ext'
        intro f w
        simp only [LinearMap.comp_apply, LieHom.comp_apply, lieTensorRepresentation_tmul,
          map_add, LinearMap.lTensor_tmul]
        rfl
      exact LinearMap.congr_fun h v⟩⟩


/-- Restricting the identity of the coefficients to the inverse character space, if that space is
everything. -/
private def characterTop (htop : Wχ = ⊤) : (ℂ ⊗[K] W) →ₗ[ℂ] Wχ :=
  LinearMap.id.codRestrict Wχ (fun w => by rw [htop]; exact Submodule.mem_top)

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
private theorem characterTop_comp_subtype (htop : Wχ = ⊤) :
    D.characterTop C ρ χ htop ∘ₗ (Wχ).subtype = LinearMap.id := by
  apply LinearMap.ext
  intro w
  exact Subtype.ext rfl

omit [IsScalarTower ℚ F A] [Module.Finite ℚ A] [Module.Finite K W] in
private theorem subtype_comp_characterTop (htop : Wχ = ⊤) :
    (Wχ).subtype ∘ₗ D.characterTop C ρ χ htop = LinearMap.id := by
  apply LinearMap.ext
  intro w
  rfl

omit [Module.Finite K W] in
/-- If the inverse character space is everything, the inclusion of
`normalizedCharacterTensorInclusion` has an inverse intertwiner. -/
def normalizedCharacterTensorRetraction (htop : Wχ = ⊤) :
    coefficientIntertwiners ρT πT ((ρP).comp (inc).groupHom) ((πP).comp (inc).lieHom) :=
  ⟨(D.characterTop C ρ χ htop).lTensor Forms,
    mem_coefficientIntertwiners_of_inverse (D.normalizedCharacterTensorInclusion C ρ χ U)
      (fun v => by
        change (D.characterTop C ρ χ htop).lTensor Forms ((Wχ).subtype.lTensor Forms v) = v
        rw [← LinearMap.lTensor_comp_apply, characterTop_comp_subtype, LinearMap.lTensor_id,
          LinearMap.id_apply])
      (fun v => by
        change (Wχ).subtype.lTensor Forms ((D.characterTop C ρ χ htop).lTensor Forms v) = v
        rw [← LinearMap.lTensor_comp_apply, subtype_comp_characterTop, LinearMap.lTensor_id,
          LinearMap.id_apply])⟩

omit [Module.Finite K W] [IsScalarTower ℚ F A] in
theorem normalizedCharacterTensorRetraction_comp (htop : Wχ = ⊤) :
    (D.normalizedCharacterTensorRetraction C ρ χ U htop).1.comp
      (D.normalizedCharacterTensorInclusion C ρ χ U).1 = LinearMap.id := by
  change (D.characterTop C ρ χ htop).lTensor Forms ∘ₗ (Wχ).subtype.lTensor Forms = LinearMap.id
  rw [← LinearMap.lTensor_comp, characterTop_comp_subtype, LinearMap.lTensor_id]

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [FiniteDimensional ℂ V]
  (e : ℂ ⊗[K] W ≃ₗ[ℂ] V)
  (htop : D.coefficientCharacterVectors C (D.positiveRealScalarStabilizer C) χ⁻¹ ρ = ⊤)
  (hD : D.IsDivision)

local notation "hξ" => D.isHarrisUnitaryDifferential_coefficientLie C ρ
local notation "hτ" => D.coefficientRepresentation_positiveScalar_of_eq_top C ρ χ htop
local notation "τn" => D.normalizedRationalCoefficientRep (D.coefficientRepresentation ρ) e
local notation "rel(" i ")" => D.normalizedRelativeToSectionCohomology C χ U τ ξ e hξ hτ hD i
local notation "incl" => D.normalizedCharacterTensorInclusion C ρ χ U
local notation "pull(" i ")" => cohomologyPullback (ρ := (ρP).comp (inc).groupHom)
  (π := (πP).comp (inc).lieHom) (ρ' := ρP) (π' := πP) (inc) (fun _ => rfl) (fun _ => rfl) i

/-- The comparison from the full relative cohomology of fixed forms of positive scalar character
`χ` with coefficients of inverse character to group cohomology with normalized section
coefficients: restriction to the norm-one pair, inclusion of the coefficients, and the normalized
relative comparison. -/
def normalizedFullToSectionCohomology (i : ℕ) :
    D.automorphicCharacterLevelCohomology C z χ hz had U.subgroup ρ i →ₗ[ℂ]
      groupCohomology (D.normalizedLevelSections U (Rep.of τn)) i :=
  rel(i) ∘ₗ (Q).cohomologyMap incl i ∘ₗ pull(i)

omit [Module.Finite K W] [IsScalarTower ℚ F A] in
/-- The restriction to the norm-one pair is injective. -/
private theorem pull_injective (i : ℕ) : Function.Injective pull(i) := by
  have h := (D.actualUnitaryRelativeCohomologyEquiv C (Nat.succ_pos r) ρP πP
    (D.automorphicLevelTensor_positiveRealScalar C ρ χ U.subgroup)
    (D.automorphicLevelTensor_positiveRealScalarLie C ρ χ U.subgroup) i).injective
  exact h

theorem normalizedFullToSectionCohomology_injective (i : ℕ) :
    Function.Injective (D.normalizedFullToSectionCohomology C ρ χ U e htop hD i) := by
  have h2 := (Q).cohomologyMap_injective_of_retraction incl
    (D.normalizedCharacterTensorRetraction C ρ χ U htop)
    (D.normalizedCharacterTensorRetraction_comp C ρ χ U htop) i
  have h3 := D.normalizedRelativeToSectionCohomology_injective C χ U τ ξ e hξ hτ hD i
  exact h3.comp (h2.comp (D.pull_injective C ρ χ U i))


omit [Module.Finite K W] [IsScalarTower ℚ F A] in
/-- The underlying map of the double-coset operator on the full fixed-level tensor cohomology. -/
private theorem characterInclusion_hecke (g : Gf) :
    (Wχ).subtype.lTensor Forms ∘ₗ Algebra.lsmul ℂ ℂ (Forms ⊗[ℂ] Wχ) Hk(g) =
      (Algebra.lsmul ℂ ℂ Forms Hk(g)).rTensor (ℂ ⊗[K] W) ∘ₗ (Wχ).subtype.lTensor Forms := by
  apply TensorProduct.ext'
  intro f w
  rfl

/-- The comparison `normalizedFullToSectionCohomology` intertwines the double-coset operators of
the full fixed-level relative cohomology with those of normalized section cohomology. -/
theorem normalizedFullToSectionCohomology_hecke (i : ℕ) (g : Gf)
    (c : D.automorphicCharacterLevelCohomology C z χ hz had U.subgroup ρ i) :
    letI := D.automorphicCharacterLevelCohomologyModule C z χ hz had U.subgroup ρ i
    D.normalizedFullToSectionCohomology C ρ χ U e htop hD i (Hk(g) • c) =
      D.normalizedLevelCohomologyHecke U (Rep.of τn) i g
        (D.normalizedFullToSectionCohomology C ρ χ U e htop hD i c) := by
  let := D.automorphicCharacterLevelCohomologyModule C z χ hz had U.subgroup ρ i
  let hP : coefficientIntertwiners ρP πP ρP πP :=
    ⟨Algebra.lsmul ℂ ℂ (Forms ⊗[ℂ] Wχ) Hk(g),
      tensorRight_lsmul_mem_coefficientIntertwiners ρW πW
        (hecke_mem_coefficientIntertwiners U.subgroup
          (D.automorphicCharacterKAction C z χ hz) (D.automorphicCharacterLieAction C z χ had)
          (automorphicCharacterFiniteAction_commute_k D C z χ hz)
          (automorphicCharacterFiniteAction_commute_lie D C z χ had)) Hk(g)⟩
  let hQ := D.normalizedTensorHecke C χ U τ ξ g
  have h1 : Hk(g) • c = (P).cohomologyMap hP i c := rfl
  have h2 : pull(i) ((P).cohomologyMap hP i c) =
      (Q).cohomologyMap (restrictCoefficientIntertwiner (inc) hP) i (pull(i) c) :=
    LinearMap.congr_fun (cohomologyPullback_natural (inc) hP i) c
  have hc : coefficientIntertwinersComp (restrictCoefficientIntertwiner (inc) hP) incl =
      coefficientIntertwinersComp incl hQ :=
    Subtype.ext (D.characterInclusion_hecke C ρ χ U g)
  have h3 : (Q).cohomologyMap incl i
      ((Q).cohomologyMap (restrictCoefficientIntertwiner (inc) hP) i (pull(i) c)) =
      (Q).cohomologyMap hQ i ((Q).cohomologyMap incl i (pull(i) c)) :=
    (LinearMap.congr_fun ((Q).cohomologyMap_comp _ incl i) (pull(i) c)).symm.trans
      ((congrArg (fun a => (Q).cohomologyMap a i (pull(i) c)) hc).trans
        (LinearMap.congr_fun ((Q).cohomologyMap_comp incl hQ i) (pull(i) c)))
  have h4 := LinearMap.congr_fun
    (D.normalizedRelativeToSectionCohomology_hecke C χ U τ ξ e hξ hτ hD i g)
    ((Q).cohomologyMap incl i (pull(i) c))
  calc D.normalizedFullToSectionCohomology C ρ χ U e htop hD i (Hk(g) • c)
      = D.normalizedFullToSectionCohomology C ρ χ U e htop hD i ((P).cohomologyMap hP i c) :=
        congrArg (D.normalizedFullToSectionCohomology C ρ χ U e htop hD i) h1
    _ = rel(i) ((Q).cohomologyMap incl i (pull(i) ((P).cohomologyMap hP i c))) := rfl
    _ = rel(i) ((Q).cohomologyMap incl i
          ((Q).cohomologyMap (restrictCoefficientIntertwiner (inc) hP) i (pull(i) c))) :=
        congrArg (fun y => rel(i) ((Q).cohomologyMap incl i y)) h2
    _ = rel(i) ((Q).cohomologyMap hQ i ((Q).cohomologyMap incl i (pull(i) c))) :=
        congrArg (fun y => rel(i) y) h3
    _ = D.normalizedLevelCohomologyHecke U (Rep.of τn) i g
          (rel(i) ((Q).cohomologyMap incl i (pull(i) c))) := h4
    _ = D.normalizedLevelCohomologyHecke U (Rep.of τn) i g
          (D.normalizedFullToSectionCohomology C ρ χ U e htop hD i c) := rfl

end Langlands.Shimura.CentralSimpleUnitaryData
