import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionWeightedCValue
import Langlands.Representation.Plancherel.ActualCommonLeviV3GenericLocus

/-! # Unweighted continuation from a weighted extension on a dense unitary locus -/

noncomputable section

set_option maxRecDepth 8000

universe u uV

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining RationalPointFamily UnramifiedOperatorFamily

private theorem clear_unweighted {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a b d : ℂ} {N v : V} (h : b ≠ 0 → N = d • ((a / b) • v)) :
    (b * b) • N = (b * a * d) • v := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [h hb, smul_smul, smul_smul]
    congr 1
    field_simp

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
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
  (hν : IsGenericCocharacter i ν) (I : Finset (SimpleRoot i ν))

set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ν₀" => fun ψ => (rationalNormCharacters M₀ ψ).toMul
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "X" => unramifiedCharacters νM
set_option hygiene false in
local notation "U" => unitaryUnramifiedCharacters νM
set_option hygiene false in
local notation "S" => unramifiedRegularFunctions νM
set_option hygiene false in
local notation "eM" => leviRationalPointHomeomorph i ν I

attribute [local instance] weightedDomainPointTopology

include hG hi hν in
private theorem dense_regularNonzero (b : S) (hb : b ≠ 0) :
    Dense {z : X | b.val z ≠ 0} := by
  let E : unramifiedRegularFunctions ν₀ ≃ₐ[ℂ] S := unramifiedRegularFunctionsEquiv eM ν₀
  let Φ := unramifiedCharactersHomeomorph eM ν₀
  have hb₀ := (map_ne_zero_iff E.symm E.symm.injective).mpr hb
  have hd := rationalUnramifiedRegular_dense_nonzero M₀
    (continuous_rationalValuationImageProjection M₀) (lowerAmbient_isConnectedReductive hG hi hν I)
    (E.symm b) hb₀
  apply (hd.preimage Φ.symm.isOpenMap).mono
  intro z hz
  have he : b.val z = (E.symm b).val (Φ.symm z) :=
    congrArg (fun f : S => f.val z) (E.apply_symm_apply b).symm
  exact fun heq => hz (he.symm.trans heq)

include hG hi hν in
private theorem dense_unitaryRegularNonzero (b : S) (hb : b ≠ 0) :
    Dense {z : U | b.val ⟨z.val, z.property.1⟩ ≠ 0} := by
  let E : unramifiedRegularFunctions ν₀ ≃ₐ[ℂ] S := unramifiedRegularFunctionsEquiv eM ν₀
  let Φ := unitaryUnramifiedCharactersHomeomorph eM ν₀
  have hb₀ := (map_ne_zero_iff E.symm E.symm.injective).mpr hb
  have hd := ActualCommonLeviV3.dense_rationalUnitaryRegularRestriction_ne_zero M₀
    (lowerAmbient_isConnectedReductive hG hi hν I) (E.symm b) hb₀
  apply (hd.preimage Φ.symm.isOpenMap).mono
  intro z hz
  have he : b.val ⟨z.val, z.property.1⟩ =
      rationalUnitaryRegularRestriction M₀ (E.symm b) (Φ.symm z) :=
    congrArg (fun f : S => f.val ⟨z.val, z.property.1⟩) (E.apply_symm_apply b).symm
  exact fun heq => hz (he.symm.trans heq)

omit [LocallyOfFiniteType G.X.hom] in
private theorem isOpen_unitaryRegularNonzero (b : S) :
    IsOpen {z : U | b.val ⟨z.val, z.property.1⟩ ≠ 0} :=
  isOpen_ne_fun ((continuous_unramifiedRegularFunction νM b).comp
    (continuous_subtype_val.subtype_mk _)) continuous_const

variable (I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi i ν I))
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG
    (SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)
  (hN : CommonCompactNormalization hG hi hν I I' hζ n hn K hRefl hCST π PG PM)

set_option hygiene false in
local notation "D" => cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj
set_option hygiene false in
local notation "D₀" => cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM
set_option hygiene false in
local notation "χG" => CommGroupScheme.groupHom ζ ≫ i
set_option hygiene false in
local notation "zG" => standardLeviUnramifiedRestrict hG hi hν I hζ
set_option hygiene false in
local notation "V" => ProductInducedCompactPicture
  (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K π.obj
set_option hygiene false in
local notation "E" => WeightedCExtension hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
set_option hygiene false in
local notation "C" => CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
set_option hygiene false in
local notation "c" => lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
set_option hygiene false in
local notation "Ratio" => fun a b : S => ∀ w : D₀,
  rationalValueAt (packageDensity PG) w.property.2.1 *
    (rationalValueAt (packageDensity PM) w.property.2.2.fst)⁻¹ = a.val w.val / b.val w.val

set_option maxHeartbeats 1400000 in
private theorem scalarNumerator_ne_zero (hGμ : packageDensity PG ≠ 0)
    (hne : (interior D₀).Nonempty) (a b : S) (hRatio : Ratio a b) : a ≠ 0 := by
  obtain ⟨m, d, hm, hr, hv⟩ := exists_reducedFraction_regularAt (parameterScheme χG)
    (DynamicOppositeCanonicalScalar.parameterProjection_continuous χG)
    (parameterScheme_isConnectedReductive χG hG) (packageDensity PG)
  let L := regularFunctionTransport (standardLeviParameterIso hG hi hν I hζ) eM
  have hLm : L m ≠ 0 := (map_ne_zero_iff L L.injective).mpr (hm.mpr hGμ)
  have hdense := dense_regularNonzero hG hi hν I (L m) hLm
  obtain ⟨w, hw, hw₀⟩ := (dense_iff_inter_open.mp hdense) (interior D₀) isOpen_interior hne
  have hwD := interior_subset hw
  have hm' : m.val (zG w) ≠ 0 :=
    fun he => hw₀ ((standardTransport_val hG hi hν I hζ m w).trans he)
  have hd' := (hr (zG w)).mp hwD.2.1
  have hμ : rationalValueAt (packageDensity PG) hwD.2.1 ≠ 0 :=
    fun he => div_ne_zero hm' hd' ((hv (zG w) hwD.2.1).symm.trans he)
  have hproduct := mul_ne_zero hμ (inv_ne_zero hwD.2.2.snd)
  intro ha
  have ha' : a.val w = 0 := congrArg (fun f : S => f.val w) ha
  exact hproduct ((hRatio ⟨w, hwD⟩).trans (by rw [ha', zero_div]))

set_option maxHeartbeats 500000 in
private theorem mem_weightedInterior_of_mem_interior {b : S}
    (hDomain : D₀ = D ∩ {w : X | b.val w ≠ 0}) {w : X}
    (hw : w ∈ interior D) (hb : b.val w ≠ 0) : w ∈ interior D₀ := by
  let B : Set X := {w | b.val w ≠ 0}
  have hOpen : IsOpen B :=
    isOpen_ne_fun (continuous_unramifiedRegularFunction νM b) continuous_const
  have hsub : interior D ∩ B ⊆ D₀ := fun z hz =>
    Eq.mpr (congrArg (fun Q : Set X => z ∈ Q) hDomain) ⟨interior_subset hz.1, hz.2⟩
  exact interior_maximal hsub (isOpen_interior.inter hOpen) ⟨hw, hb⟩

set_option maxHeartbeats 1400000 in
private theorem unweightedClears_apply (extn : E) (a b : S)
    (hDomain : D₀ = D ∩ {w : X | b.val w ≠ 0}) (hRatio : Ratio a b)
    (w : X) (hw : w ∈ interior D) (v : V) :
    (b.val w * b.val w) • extn.numerator w v =
      (b.val w * a.val w * extn.denominator.val w) • c ⟨w, interior_subset hw⟩ v := by
  apply clear_unweighted
  intro hb
  have hw₀ := mem_weightedInterior_of_mem_interior hG hi hν I I' hζ hζ' n hn K hK hRefl hCST
    π PG PM hDomain hw hb
  have h₁ := WeightedCExtension.numerator_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
    π PG PM hN extn v w hw₀
  have h₂ := weightedCompactFamily_smul_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
    π PG PM hN (extn.denominator.val w) w (interior_subset hw₀) v
  have h₃ := weightedCompactFamily_apply_eq_smul' hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
    π PG PM hN w (interior_subset hw₀) (interior_subset hw) v
  have h₄ := congrArg (fun r : ℂ => r • c ⟨w, interior_subset hw⟩ v)
    (hRatio ⟨w, interior_subset hw₀⟩)
  exact h₁.trans (h₂.trans (congrArg (fun y => extn.denominator.val w • y) (h₃.trans h₄)))

set_option maxHeartbeats 1400000 in
private theorem unweightedClears (extn : E) (a b : S)
    (hDomain : D₀ = D ∩ {w : X | b.val w ≠ 0}) (hRatio : Ratio a b)
    (w : X) (hw : w ∈ interior D) :
    (b * b).val w • extn.numerator w =
      (b * a * extn.denominator).val w • c ⟨w, interior_subset hw⟩ :=
  LinearMap.ext fun v =>
    (LinearMap.smul_apply _ (extn.numerator w) v).trans
      ((unweightedClears_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
        extn a b hDomain hRatio w hw v).trans
        (lowerCompactCFamily_smul_apply hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
          ((b * a * extn.denominator).val w) w (interior_subset hw) v).symm)

set_option maxHeartbeats 1400000 in
private def cExtensionAt_of_weighted (extn : E) (a b : S)
    (hDomain : D₀ = D ∩ {w : X | b.val w ≠ 0}) (hRatio : Ratio a b)
    (z : U) (ha : a.val ⟨z.val, z.property.1⟩ ≠ 0) (hb : b.val ⟨z.val, z.property.1⟩ ≠ 0) : C z where
  interior_nonempty := extn.interior_nonempty.mono (interior_mono fun _ hw => hw.1)
  denominator := b * a * extn.denominator
  numerator w := (b * b).val w • extn.numerator w
  polynomial := extn.polynomial.regular_smul (b * b)
  clears := unweightedClears hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
    extn a b hDomain hRatio
  regular := mul_ne_zero (mul_ne_zero hb ha) (extn.unitary_regular z)

set_option maxHeartbeats 2200000 in
/-- If the upper density is nonzero and the weighted c-family has an extension, the unweighted
c-family has an extension regular at each point of some dense open unitary locus. -/
theorem exists_dense_cExtensionAt (extn : E) (hGμ : packageDensity PG ≠ 0) :
    ∃ Q : Set U, IsOpen Q ∧ Dense Q ∧ ∀ z ∈ Q, Nonempty (C z) := by
  obtain ⟨a, b, -, hDomain, hRatio⟩ :=
    weightedCScalarPresentation hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM
  have ha := scalarNumerator_ne_zero hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM
    hGμ extn.interior_nonempty a b hRatio
  have hb : b ≠ 0 := by
    obtain ⟨w, hw⟩ := extn.interior_nonempty
    have h := Eq.mp (congrArg (fun Q : Set X => w ∈ Q) hDomain) (interior_subset hw)
    exact fun hb => h.2 (congrArg (fun f : S => f.val w) hb)
  have hOpenA := isOpen_unitaryRegularNonzero I a
  have hOpenB := isOpen_unitaryRegularNonzero I b
  have hdA := dense_unitaryRegularNonzero hG hi hν I a ha
  have hdB := dense_unitaryRegularNonzero hG hi hν I b hb
  refine ⟨_, hOpenA.inter hOpenB, hdA.inter_of_isOpen_right hdB hOpenB, fun z hz => ⟨?_⟩⟩
  exact cExtensionAt_of_weighted hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
    extn a b hDomain hRatio z hz.1 hz.2

end Langlands.HarishChandraSchwartz.WeakExpansion
