import Langlands.Shimura.PEL.HarrisTaylorCMFullDeRhamCover
import Langlands.Shimura.PEL.HarrisTaylorCMDeRhamBetti

/-! # The translated ball model of the Harris Betti sheaf -/

noncomputable section

open CategoryTheory TopologicalSpace Topology Opposite Set
open scoped TensorProduct Classical

set_option autoImplicit false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Sheaf.Equivariant SmoothFormDescent SmoothFormExactness
  LocallyConstantScalarDecomposition
open Langlands.Cohomology.CompactScalarExtension Langlands.Cohomology.CompactDirectSum
  Langlands.Sheaf

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
    (harrisCMSection E (algebraMap L F) τ₀))
  [Module.Finite ℚ A]
  (U : SmallCMLevel D)
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W] [Module.Finite K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

local notation "Gf" => D.rationalInvolution.FiniteAdelicPoints
local notation "Kf" => (CompactOpenLevel.inverseOpposite U.obj).subgroup
local notation "ιf" => D.rationalInvolution.finiteAdelicDiagonal
local notation "φ" => harrisBallDomainMap (r := r) (E →+* ℝ) C.distinguished
local notation "Ball" => harrisNegativeBallSet r
local notation "T" => CMHarrisBallTransverse D C
local notation "BΓ" => CMHarrisFullCoverGroup D C U
local notation "Sh" => cmHarrisComplexPoints D C U
local notation "π" => cmHarrisComplexProjection D C U
local notation "p" => cmHarrisFullCoverProjection D C U
local notation "act" => cmHarrisFullCoverAction D C U
local notation "rel" => cmHarrisFullCoverProjection_rel D C U
local notation "Q(" O ")" => π ⁻¹' (O : Set Sh)

/-- The rational coefficient action on the translated ball cover. -/
abbrev cmHarrisFullAK : BΓ → Space Ball T → Space Ball T → W →ₗ[K] W :=
  fun b _ _ => (cmHarrisRationalAction D ρ b.1.1).toLinearMap

local notation "AK" => cmHarrisFullAK D C U ρ

/-- The sheaf of equivariant locally constant functions on the translated ball cover with
coefficients in `W`. -/
abbrev cmHarrisFullLocalSystem : TopCat.Sheaf (ModuleCat.{0} K) Sh :=
  sheafK p (actRel act) rel AK

/-- The map from the cover over an open set to the corresponding open set in `X × G_f`. -/
def cmHarrisFullDomainPoint (O : Opens Sh) : (Opens.map p).obj O → Q(O) :=
  (Q(O)).restrictPreimage (cmHarrisFullCoverDomainPoint D C)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem isOpenQuotientMap_cmHarrisFullDomainPoint (O : Opens Sh) :
    IsOpenQuotientMap (cmHarrisFullDomainPoint D C U O) :=
  (show IsOpenQuotientMap (cmHarrisFullCoverDomainPoint D C) from
    ⟨cmHarrisFullCoverDomainPoint_surjective D C, continuous_cmHarrisFullCoverDomainPoint D C,
      isOpenMap_cmHarrisFullCoverDomainPoint D C⟩).restrictPreimage (Q(O))

local notation "δ" => cmHarrisFullDomainPoint D C U
local notation "Sec(" O ")" => SecK p (actRel act) AK O

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] [Module.Finite K W] in
/-- The rational and level components can be chosen to be trivial between points of one
domain fibre, so equivariant sections are constant on the fibre. -/
theorem cmHarrisFullSection_eq_of_domainPoint_eq (O : Opens Sh) (f : Sec(O))
    (x y : (Opens.map p).obj O) (h : δ O x = δ O y) : f.1 x = f.1 y := by
  have h₁ := congrArg (fun q : Q(O) => q.1.1) h.symm
  have h₂ := congrArg (fun q : Q(O) => q.1.2) h.symm
  change y.1.2.1.ofTopology • φ y.1.1 = x.1.2.1.ofTopology • φ x.1.1 at h₁
  change y.1.2.2 = x.1.2.2 at h₂
  obtain ⟨a, ha⟩ := cmHarrisFullCover_actRel_of_points D C U x.1 y.1 1 1
    (by simpa only [map_one, one_smul] using h₁)
    (by simpa only [map_one, one_mul, Subgroup.coe_one, inv_one, mul_one] using h₂)
  have hf := f.2.2 ((1, 1), a) x y ha
  change f.1 y = cmHarrisRationalAction D ρ 1 (f.1 x) at hf
  rw [map_one] at hf
  exact hf.symm

private def cmHarrisFullDomainLift (O : Opens Sh) : Q(O) → (Opens.map p).obj O :=
  Function.surjInv (isOpenQuotientMap_cmHarrisFullDomainPoint D C U O).surjective

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
private theorem cmHarrisFullDomainLift_spec (O : Opens Sh) (q : Q(O)) :
    δ O (cmHarrisFullDomainLift D C U O q) = q :=
  Function.rightInverse_surjInv (isOpenQuotientMap_cmHarrisFullDomainPoint D C U O).surjective q

/-- Pull back a locally constant section by the map to `X × G_f`. -/
def cmHarrisLocalSectionsToFull (O : Opens Sh) :
    cmHarrisLocalSections D C ρ U (O : Set Sh) →ₗ[K] Sec(O) where
  toFun f := ⟨fun x => f.1 (δ O x),
    f.2.1.comp_continuous (isOpenQuotientMap_cmHarrisFullDomainPoint D C U O).continuous,
    fun b x y h => by
      obtain ⟨hz, ht, hg⟩ := (cmHarrisFullCover_actRel_iff D C U b x.1 y.1).mp h
      refine f.2.2 _ _ b.1.1 ((b.1.2 : Gf)⁻¹) ((Kf).inv_mem b.1.2.2) ?_ hg
      change y.1.2.1.ofTopology • φ y.1.1 = C.rationalMap b.1.1 • (x.1.2.1.ofTopology • φ x.1.1)
      rw [hz, ht, harrisBallDomainMap_positive_smul, ← mul_smul, inv_mul_cancel_right, mul_smul]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Descend an equivariant section using the open quotient map to `X × G_f`. -/
def cmHarrisFullToLocalSections (O : Opens Sh) :
    Sec(O) →ₗ[K] cmHarrisLocalSections D C ρ U (O : Set Sh) where
  toFun f := by
    let value : Q(O) → W := f.1 ∘ cmHarrisFullDomainLift D C U O
    have hv (x : (Opens.map p).obj O) : value (δ O x) = f.1 x :=
      cmHarrisFullSection_eq_of_domainPoint_eq D C U ρ O f _ _
        (cmHarrisFullDomainLift_spec D C U O _)
    refine ⟨value, ?_, ?_⟩
    · intro s
      apply (isOpenQuotientMap_cmHarrisFullDomainPoint D C U O).isQuotientMap.isCoinducing.isOpen_preimage.mp
      have he : value ∘ δ O = f.1 := funext hv
      rw [← Set.preimage_comp, he]
      exact f.2.1 s
    · intro q₁ q₂ γ k hk h₁ h₂
      let x := cmHarrisFullDomainLift D C U O q₁
      let y := cmHarrisFullDomainLift D C U O q₂
      have hx : δ O x = q₁ := cmHarrisFullDomainLift_spec D C U O q₁
      have hy : δ O y = q₂ := cmHarrisFullDomainLift_spec D C U O q₂
      rw [← hx, ← hy] at h₁ h₂
      let u : Kf := ⟨k, hk⟩
      have hg : y.1.2.2 = ιf γ * x.1.2.2 * (↑(u⁻¹) : Gf)⁻¹ := by
        rw [InvMemClass.coe_inv, inv_inv]
        exact h₂
      obtain ⟨a, ha⟩ := cmHarrisFullCover_actRel_of_points D C U x.1 y.1 γ u⁻¹ h₁ hg
      exact f.2.2 ((γ, u⁻¹), a) x y ha
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Local sections on the double quotient can be computed on the translated ball cover. -/
def cmHarrisFullLocalSectionsEquiv (O : Opens Sh) :
    cmHarrisLocalSections D C ρ U (O : Set Sh) ≃ₗ[K] Sec(O) :=
  { cmHarrisLocalSectionsToFull D C U ρ O with
    invFun := cmHarrisFullToLocalSections D C U ρ O
    left_inv := fun f => Subtype.ext (funext fun q =>
      congrArg f.1 (cmHarrisFullDomainLift_spec D C U O q))
    right_inv := fun f => Subtype.ext (funext fun x =>
      cmHarrisFullSection_eq_of_domainPoint_eq D C U ρ O f _ _
        (cmHarrisFullDomainLift_spec D C U O (δ O x))) }

/-- The natural identification on presheaves of the double quotient and ball descriptions. -/
def cmHarrisFullLocalPresheafIso :
    cmHarrisLocalSystemPresheaf D C ρ U ≅ (cmHarrisFullLocalSystem D C U ρ).obj :=
  NatIso.ofComponents (fun O => (cmHarrisFullLocalSectionsEquiv D C U ρ O.unop).toModuleIso)
    (fun _ => rfl)

/-- The translated ball model of the rational Betti sheaf. -/
def cmHarrisFullLocalSystemIso :
    cmHarrisFullLocalSystem D C U ρ ≅ cmHarrisLocalSystem D C ρ U :=
  ObjectProperty.isoMk _ ((cmHarrisLocalSystemPresheafIso D C ρ U) ≪≫
    cmHarrisFullLocalPresheafIso D C U ρ).symm

section Complex

variable [Algebra K ℂ]

local notation "ρF" => cmHarrisComplexCoefficientAction D ρ
local notation "Λ" => (CoefficientIndex K W → ℂ)
local notation "LC" => cmHarrisFullLocallyConstantSheaf D C U ρF

/-- The complex coefficient action on the translated ball cover. -/
abbrev cmHarrisFullAΛ : BΓ → Space Ball T → Space Ball T → Λ →ₗ[ℂ] Λ :=
  fun b _ _ => (actCoeff (cmHarrisFullCoverCoefficient D C U ρF) b).toLinearMap

local notation "AΛ" => cmHarrisFullAΛ D C U ρ

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem cmHarrisFull_ha (b : BΓ) (x y : Space Ball T) (w : W) :
    AΛ b x y (coefficientInclusion w) = coefficientInclusion (AK b x y w) :=
  cmHarrisComplexCoefficientAction_inclusion D ρ b.1.1 w

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem cmHarrisFull_hcoord (b : BΓ) (x y : Space Ball T) (m : Λ) :
    coefficientCoordinates K W (AΛ b x y m) =
      Finsupp.mapRange.linearMap (AK b x y) (coefficientCoordinates K W m) :=
  hcoord_of (X := Space Ball T) AK AΛ (coefficientCoordinates K W)
    coefficientInclusion (cmHarrisFull_ha D C U ρ) (scalarBasis K)
    coefficientCoordinates_symm_single b x y m

/-- The map on equivariant locally constant sheaves induced by coefficient inclusion. -/
def cmHarrisFullInclusion : cmHarrisFullLocalSystem D C U ρ ⟶ (res Sh K ℂ).obj LC :=
  toSheafΛ p (actRel act) rel AK AΛ coefficientInclusion (cmHarrisFull_ha D C U ρ)

/-- After restriction of scalars the complex coefficient sheaf is the locally finite sum
indexed by a basis of `ℂ` over `K`. -/
def cmHarrisFullDecomposition :
    LocallyFiniteSum.sheaf (ScalarIndex K) (cmHarrisFullLocalSystem D C U ρ) ≅
      (res Sh K ℂ).obj LC :=
  decomposition p (actRel act) rel AK AΛ (coefficientCoordinates K W) (cmHarrisFull_hcoord D C U ρ)
    (isOpenMap_cmHarrisFullCoverProjection D C U) (cmHarrisFullCoverProjection_surjective D C U)
    (cmHarrisFullCoverProjection_orbit D C U)

omit [IsCMField F] [IsScalarTower E F A] [IsScalarTower ℚ F A] in
theorem singleNat_comp_cmHarrisFullDecomposition (i : ScalarIndex K) :
    (singleNat i).app (cmHarrisFullLocalSystem D C U ρ) ≫ (cmHarrisFullDecomposition D C U ρ).hom =
      cmHarrisFullInclusion D C U ρ ≫ (res Sh K ℂ).map (smulEnd LC (scalarBasis K i)) :=
  singleNat_comp_decomposition p (actRel act) rel AK AΛ (coefficientCoordinates K W)
    (cmHarrisFull_hcoord D C U ρ) (isOpenMap_cmHarrisFullCoverProjection D C U)
    (cmHarrisFullCoverProjection_surjective D C U) (cmHarrisFullCoverProjection_orbit D C U)
    coefficientInclusion (cmHarrisFull_ha D C U ρ) (scalarBasis K)
    coefficientCoordinates_symm_single i

/-- For division data, complexified Betti cohomology is computed by global equivariant
smooth forms on the translated ball cover. -/
def cmHarrisFullComplexBettiDeRhamEquiv (hdiv : ∀ a : A, a ≠ 0 → IsUnit a) (n : ℕ) :
    ℂ ⊗[K] cmHarrisBettiCohomology D C ρ U n ≃ₗ[ℂ]
      (Langlands.Cohomology.CompactScalarExtensionMap.sectionsComplex
        (cmHarrisFullFormComplex D C U ρF)).homology n :=
  haveI := compactSpace_cmHarrisComplexPoints D C U hdiv
  haveI := t2Space_cmHarrisComplexPoints D C U
    (Classical.choice (cmHarrisCompactComponents D C U hdiv))
  haveI := quasiIso_cmHarrisFullFormResolution D C U ρF hdiv
  LinearEquiv.baseChange K ℂ _ _
      (((Γ Sh K).rightDerived n).mapIso (cmHarrisFullLocalSystemIso D C U ρ).symm).toLinearEquiv ≪≫ₗ
    Langlands.Cohomology.CompactScalarExtensionMap.baseChangeEquiv
      (cmHarrisFullFormResolution D C U ρF)
      (fun i k => isZero_ordinaryCohomology_cmHarrisFullFormSheaf D C U ρF hdiv i k)
      (cmHarrisFullInclusion D C U ρ) n (scalarBasis K)
      (cmHarrisFullDecomposition D C U ρ) (singleNat_comp_cmHarrisFullDecomposition D C U ρ)

end Complex

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
