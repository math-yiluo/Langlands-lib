import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionRegularPointInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCompactTensor
import Langlands.Representation.Plancherel.RationalOperatorContinuationAlgebra

/-! # The continued compact c-value as a signed tensor product -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily UnramifiedOperatorFamily

section Transport

variable {H H' : Type*} [Group H] [Group H'] [TopologicalSpace H] [TopologicalSpace H']
  (e : H ≃ₜ* H') {J : Type*} (ν₀ : J → H →* ℝ≥0ˣ)
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

local notation "ν₁" => fun j => (ν₀ j).comp e.symm.toMulEquiv.toMonoidHom
local notation "φ" => unramifiedCharactersHomeomorph e ν₀
local notation "ψ" => unramifiedRegularFunctionsEquiv e ν₀

private def transportOperatorContinuation
    {U : Set (unramifiedCharacters ν₁)} (A : U → V →ₗ[ℂ] W)
    (p : RationalOperatorContinuationData ((φ) ⁻¹' U)
      (fun x => A (unramifiedParameterPreimageEquiv e ν₀ U x))) :
    RationalOperatorContinuationData U A where
  denominator := ψ p.denominator
  denominator_nonzero y := p.denominator_nonzero ((unramifiedParameterPreimageEquiv e ν₀ U).symm y)
  numerator y := p.numerator ((φ).symm y)
  polynomial v := by
    obtain ⟨r, b, w, hw⟩ := p.polynomial v
    exact ⟨r, fun j => ψ (b j), w, fun y => hw ⟨(φ).symm y.val, Set.mem_univ _⟩⟩
  clears y := by
    let x := (unramifiedParameterPreimageEquiv e ν₀ U).symm y
    exact (p.clears x).trans (congrArg (fun t => p.denominator.val x.val • A t)
      ((unramifiedParameterPreimageEquiv e ν₀ U).apply_symm_apply y))

end Transport

private theorem signedTensorDivide
    {V W V' W' S T : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    [AddCommGroup S] [Module ℂ S] [AddCommGroup T] [Module ℂ T]
    (a b : ℂ) (A : V →ₗ[ℂ] V') (B : W →ₗ[ℂ] W')
    (e : S →ₗ[ℂ] V ⊗[ℂ] W) (f : V' ⊗[ℂ] W' →ₗ[ℂ] T) :
    (a * b)⁻¹ • (f ∘ₗ TensorProduct.map A B ∘ₗ e) =
      f ∘ₗ TensorProduct.map (a⁻¹ • A) (b⁻¹ • B) ∘ₗ e := by
  simp only [TensorProduct.map_smul_left, TensorProduct.map_smul_right, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul, mul_inv, mul_comm]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "eM" => leviRationalPointHomeomorph i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph eM ν₀
set_option hygiene false in
local notation "X" => unramifiedCharacters ν₀

local instance cValueTensorPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

variable (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)

set_option hygiene false in
local notation "K'" => lowerK hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "hK'" => lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "hPK'" => lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "D" => cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj
set_option hygiene false in
local notation "Ω" => (Φ ⁻¹' interior D : Set X)
set_option hygiene false in
local notation "Ωᵛ" => (Inv.inv ⁻¹' Ω : Set X)
set_option hygiene false in
local notation "α₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "α₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "D₊" => cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' α₊ K hK π.obj
set_option hygiene false in
local notation "D₋" => cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') α₋ K hK π.obj.contragredient
set_option hygiene false in
local notation "F₊" => cFactorOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK hCST π.obj K' hK' hPK'
set_option hygiene false in
local notation "F₋" => cFactorOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK hCST π.obj.contragredient K' hK' hPK'
set_option hygiene false in
local notation "source" => (cCompactSourceChart hG hi hν I K hK hPK π.obj).symm.toLinearMap
set_option hygiene false in
local notation "target" => cCompactTargetMap hG hi hν I I' hζ (ζ' := ζ') n hn K hK π.obj K' hK' hPK'
set_option hygiene false in
local notation "CF" => lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
set_option hygiene false in
local notation "CE" => CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM

include hG hi hν in
private theorem jointInterior_subset_pos : Ω ⊆ D₊ :=
  fun _ hx => (interior_subset hx).1

private theorem jointInterior_subset_neg : Ωᵛ ⊆ D₋ := by
  intro x hx
  have h := cFactorDualConvergence hG hi hν I I' hζ hζ' n hn K hK π.obj
    x⁻¹ (interior_subset hx)
  simpa only [inv_inv] using h

set_option hygiene false in
local notation "P" => fun z : Ω => F₊ ⟨z.val, jointInterior_subset_pos hG hi hν I I' hζ hζ' n hn K hK π z.property⟩
set_option hygiene false in
local notation "Q" => fun z : Ωᵛ => F₋ ⟨z.val, jointInterior_subset_neg hG hi hν I I' hζ hζ' n hn K hK π z.property⟩

variable (p : RationalOperatorContinuationData Ω P)
  (q : RationalOperatorContinuationData Ωᵛ Q)

private theorem jointInterior_subset_tensor : Ω ⊆ Ω ∩ Inv.inv ⁻¹' Ωᵛ := by
  intro x hx
  refine ⟨hx, ?_⟩
  change x⁻¹⁻¹ ∈ Ω
  rwa [inv_inv]

set_option hygiene false in
local notation "hsub" => jointInterior_subset_tensor hG hi hν I I' hζ hζ' n hn K hK π

private def jointTensorContinuation :
    RationalOperatorContinuationData Ω (fun x => CF ⟨Φ x.val, interior_subset x.property⟩) := by
  refine (((p.tensor q.inversion).restrict hsub).fixedMaps source target).ofFamilyEq ?_
  intro x
  exact (cCompactFamily_eq_tensor hG hi hν I I' hζ hζ' n hn K hK hCST hPK π.obj K' hK' hPK'
    x.val (interior_subset x.property)).symm

set_option hygiene false in
local notation "Cint" => fun y : interior D => CF ⟨y.val, interior_subset y.property⟩
set_option hygiene false in
local notation "J" => transportOperatorContinuation eM ν₀ Cint
  (jointTensorContinuation hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM p q)

variable {z : unitaryUnramifiedCharacters νM}

set_option hygiene false in
local notation "x" => (Φ).symm (⟨z.val, z.property.1⟩ : unramifiedCharacters νM)

private def jointTensorExtension (C : CE z) (hp : x ∈ p.regularRegion)
    (hq : x⁻¹ ∈ q.regularRegion) : CE z := by
  let L : RationalOperatorContinuationData (interior D) Cint := J
  refine {
    interior_nonempty := C.interior_nonempty
    denominator := L.denominator
    numerator := L.numerator
    polynomial := L.polynomial
    clears := ?_
    regular := ?_ }
  · intro w hw
    have h := L.clears (⟨w, hw⟩ : interior D)
    change L.numerator w = L.denominator.val w • CF ⟨w, interior_subset hw⟩
    apply LinearMap.ext
    intro v
    have hv := DFunLike.congr_fun h v
    with_reducible exact hv
  · change p.denominator.val x * q.denominator.val x⁻¹ ≠ 0
    exact mul_ne_zero (show p.denominator.val x ≠ 0 from hp)
      (show q.denominator.val x⁻¹ ≠ 0 from hq)

/-- The tensor continuation has the same value as any extension regular at that parameter. -/
theorem cExtensionAt_value_eq_signedTensor (C : CE z)
    (hp : x ∈ p.regularRegion) (hq : x⁻¹ ∈ q.regularRegion) :
    C.value = target ∘ₗ TensorProduct.map (p.continuedOperator ⟨x, hp⟩)
      (q.continuedOperator ⟨x⁻¹, hq⟩) ∘ₗ source := by
  let C' := jointTensorExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM p q C hp hq
  refine (C.value_eq C').trans ?_
  change (p.denominator.val x * q.denominator.val x⁻¹)⁻¹ •
    (target ∘ₗ TensorProduct.map (p.numerator x) (q.numerator x⁻¹) ∘ₗ source) =
    target ∘ₗ TensorProduct.map ((p.denominator.val x)⁻¹ • p.numerator x)
      ((q.denominator.val x⁻¹)⁻¹ • q.numerator x⁻¹) ∘ₗ source
  exact signedTensorDivide (p.denominator.val x) (q.denominator.val x⁻¹)
    (p.numerator x) (q.numerator x⁻¹) source target

/-- Wherever both signed continuations are defined, the supplied regular c-value is their
tensor through the same compact charts. The negative continuation is evaluated at the
inverse parameter. -/
def CExtensionAtSignedTensorStatement : Prop :=
  ∀ (z : unitaryUnramifiedCharacters νM) (C : CE z)
    (hp : x ∈ p.regularRegion) (hq : x⁻¹ ∈ q.regularRegion),
    C.value = target ∘ₗ TensorProduct.map (p.continuedOperator ⟨x, hp⟩)
      (q.continuedOperator ⟨x⁻¹, hq⟩) ∘ₗ source

end Langlands.HarishChandraSchwartz.WeakExpansion
