import Langlands.Representation.Plancherel.DynamicCommonLeviPairDual
import Langlands.Representation.Plancherel.DynamicOppositeUnitaryNonnegativity
import Langlands.Representation.Plancherel.RationalUnitaryNormPoleClearing
import Langlands.Representation.Plancherel.RationalRankOneOperatorDenominator
import Langlands.Representation.Plancherel.PolynomialOperatorFactorDivision
import Langlands.Representation.Plancherel.DynamicOppositeContragredientScalarReduction

/-! # Clearing the poles of an integral by transposition -/

noncomputable section

universe u uG uV uW uV' uW'

open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel

section Nondegenerate

open Aubert.General

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

omit [LocallyCompactSpace G] [SecondCountableTopology G] in
/-- **Nondegeneracy of the compact duality pairing.** If `A` carries an invariant positive
definite form `b`, every nonzero compact-picture section `φ` of `A` pairs nontrivially with
the section `k ↦ b(φ(k), ·)` of the smooth contragredient. -/
theorem exists_compactPictureDualPairing_ne_zero_of_form (A : SmoothRep.{0, uG, uV} ℂ M)
    (b : InvariantPositiveForm A.representation) {φ : CompactInductionPicture h K A}
    (hφ : φ ≠ 0) :
    ∃ φ' : CompactInductionPicture h K A.contragredient,
      compactPictureDualPairing h K hK A φ φ' ≠ 0 := by
  obtain ⟨L, hL⟩ := φ.property
  let f : K → SmoothDual A.representation := fun k =>
    b.toSmoothDual A.isSmooth (Induction.eval _ _ φ k)
  have hcov : ∀ (p : P.comap K.toSubgroup.subtype) (x : K),
      f (p * x) = compactPictureInducingRepresentation h K A.contragredient p (f x) := by
    intro p x
    have h1 : Induction.eval _ _ φ ((p : K) * x) =
        compactPictureInducingRepresentation h K A p (Induction.eval _ _ φ x) := φ.1.2 p x
    simp only [f, h1]
    exact b.toSmoothDual_apply_action A.isSmooth _ _
  have hfix : ∀ (k : L) (x : K), f (x * k) = f x := by
    intro k x
    have h1 : Induction.eval _ _ φ (x * k) = Induction.eval _ _ φ x :=
      congrArg (fun F => F.1 x) (hL k)
    simp only [f, h1]
  refine ⟨Induction.smoothFunctionOf _ _ f hcov L hfix, ?_⟩
  have he : compactPictureDualPairing h K hK A φ (Induction.smoothFunctionOf _ _ f hcov L hfix) =
      compactPictureHermitianPairing h K hK A b φ φ := rfl
  rw [he]
  exact compactPictureHermitianPairing_self_ne_zero h K hK A b hφ

end Nondegenerate

/-- **Representing a functional on finitely many vectors.** Let `s` be a bilinear form whose
left kernel is zero. For finitely many vectors `wᵢ` and a linear functional `ℓ`, some `w'`
satisfies `s(wᵢ, w') = ℓ(wᵢ)` for every `i`. -/
theorem exists_bilin_eq_on_fin {W : Type uW} [AddCommGroup W] [Module ℂ W]
    {W' : Type uW'} [AddCommGroup W'] [Module ℂ W'] (s : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ)
    (hs : ∀ w, (∀ w', s w w' = 0) → w = 0) {n : ℕ} (w : Fin n → W) (ℓ : W →ₗ[ℂ] ℂ) :
    ∃ w' : W', ∀ i, s (w i) w' = ℓ (w i) := by
  classical
  let Ψ : W' →ₗ[ℂ] (Fin n → ℂ) := LinearMap.pi fun i => s (w i)
  let t : Fin n → ℂ := fun i => ℓ (w i)
  by_contra hcon
  have ht : t ∉ LinearMap.range Ψ := by
    rintro ⟨w', hw'⟩
    exact hcon ⟨w', fun i => congrFun hw' i⟩
  obtain ⟨f0, hf0t, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  have hf0Ψ : ∀ w', f0 (Ψ w') = 0 := by
    intro w'
    have hmem : f0 (Ψ w') ∈ (LinearMap.range Ψ).map f0 :=
      Submodule.mem_map_of_mem (LinearMap.mem_range_self Ψ w')
    rw [hf0] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  let c : Fin n → ℂ := fun i => f0 (Pi.single i 1)
  have hf0x : ∀ x : Fin n → ℂ, f0 x = ∑ i, x i * c i := by
    intro x
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin n → ℂ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  let u : W := ∑ i, c i • w i
  have hsu : ∀ w', s u w' = f0 (Ψ w') := by
    intro w'
    have hs' : s u = ∑ i, c i • s (w i) := by
      simp only [u, _root_.map_sum, map_smul]
    rw [hs', LinearMap.sum_apply, hf0x]
    exact Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.smul_apply, smul_eq_mul, mul_comm]
      rfl
  have hu : u = 0 := hs u fun w' => (hsu w').trans (hf0Ψ w')
  apply hf0t
  rw [hf0x]
  calc ∑ i, t i * c i = ℓ u := by
        simp only [u, _root_.map_sum, map_smul, smul_eq_mul, t]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = 0 := by rw [hu, map_zero]

section GenericTranspose

open UnramifiedOperatorFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : GroupScheme (Spec (CommRingCat.of F))) [IsAffine L.X.left] [LocallyOfFiniteType L.X.hom]

local instance transposeClearingPointTopology :
    TopologicalSpace (GroupScheme.rationalPoints L) :=
  rationalPointTopology F L.X

set_option hygiene false in
set_option quotPrecheck false in
local notation "RL" => unramifiedRegularFunctions (fun a => (rationalNormCharacters L a).toMul)
set_option hygiene false in
set_option quotPrecheck false in
local notation "XL" => unramifiedCharacters (fun a => (rationalNormCharacters L a).toMul)

omit [LocallyOfFiniteType L.X.hom] in
theorem unramifiedRegular_sum_smul_val {n : ℕ} (c : Fin n → ℂ) (f : Fin n → RL) (z : XL) :
    (∑ i, c i • f i).val z = ∑ i, c i * (f i).val z := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
  rfl

variable (hL : GroupScheme.IsConnectedReductive L)
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
  {W' : Type uW'} [AddCommGroup W'] [Module ℂ W']
  {Ω Λ : Set XL} {A : Ω → V →ₗ[ℂ] W} {B : Λ → W' →ₗ[ℂ] V'}

include hL in
/-- **Clearing by transposition.** Let `p` continue a family `A : V → W` and `q'` a family
`B : W' → V'`, both with nonzero global denominators, adjoint at inverse parameters for bilinear
forms `sV`, `sW` wherever both are regular, and let the left kernel of `sW` be zero. If `c · (numerator of q') = (denominator of
q') · N'` with `N'` polynomial, then `c(z⁻¹) · (numerator of p)(z) = (denominator of p)(z) · N(z)`
for a polynomial family `N`. -/
theorem exists_transposeClearing_of_adjoint
    (sV : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (sW : W →ₗ[ℂ] W' →ₗ[ℂ] ℂ)
    (hsW : ∀ w, (∀ w', sW w w' = 0) → w = 0)
    (p : RationalOperatorContinuationData Ω A) (q' : RationalOperatorContinuationData Λ B)
    (hpd : p.denominator ≠ 0) (hqd : q'.denominator ≠ 0)
    (hadj : ∀ (z : XL) (hz : z ∈ p.regularRegion) (hz' : z⁻¹ ∈ q'.regularRegion) (v : V)
      (w' : W'), sW (p.continuedOperator ⟨z, hz⟩ v) w' =
        sV v (q'.continuedOperator ⟨z⁻¹, hz'⟩ w'))
    (c : RL) (N' : XL → W' →ₗ[ℂ] V')
    (hN' : IsPolynomialOperatorOn Set.univ (fun z => N' z.val))
    (hclear' : ∀ y, c.val y • q'.numerator y = q'.denominator.val y • N' y) :
    ∃ N : XL → V →ₗ[ℂ] W, IsPolynomialOperatorOn Set.univ (fun z => N z.val) ∧
      ∀ x, (unramifiedRegularInversion _ c).val x • p.numerator x =
        p.denominator.val x • N x := by
  let hp := continuous_rationalValuationImageProjection L
  let σc := unramifiedRegularInversion (fun a => (rationalNormCharacters L a).toMul) c
  have hdP : Dense p.regularRegion := rationalUnramifiedRegular_dense_nonzero L hp hL _ hpd
  have hdQ : Dense (Inv.inv ⁻¹' q'.regularRegion) :=
    (rationalUnramifiedRegular_dense_nonzero L hp hL _ hqd).preimage
      (Homeomorph.inv XL).isOpenMap
  have hO : IsOpen (p.regularRegion ∩ Inv.inv ⁻¹' q'.regularRegion) :=
    p.regularRegion_isOpen.inter (q'.regularRegion_isOpen.preimage continuous_inv)
  have hneO : (p.regularRegion ∩ Inv.inv ⁻¹' q'.regularRegion).Nonempty :=
    (hdP.inter_open_nonempty _ (q'.regularRegion_isOpen.preimage continuous_inv)
      hdQ.nonempty).mono fun x hx => ⟨hx.2, hx.1⟩
  have hpoly : IsPolynomialOperatorOn Set.univ
      (fun z => σc.val z.val • p.numerator z.val) := fun v => (p.polynomial v).regular_smul σc
  obtain ⟨N, hN, hNe⟩ := exists_quotient_of_testDivides L hL p.denominator hpd
    (fun x => σc.val x • p.numerator x) hpoly (by
      intro v ℓ
      obtain ⟨n, a, w, hw⟩ := p.polynomial v
      obtain ⟨w', hw'⟩ := exists_bilin_eq_on_fin sW hsW w ℓ
      obtain ⟨m, bb, ww, hww⟩ := hN' w'
      let cR : RL := ∑ i, sV v (ww i) •
        unramifiedRegularInversion (fun a => (rationalNormCharacters L a).toMul) (bb i)
      have hcR : ∀ z, cR.val z = sV v (N' z⁻¹ w') := by
        intro z
        have h1 : N' z⁻¹ w' = ∑ i, (bb i).val z⁻¹ • ww i := hww ⟨z⁻¹, Set.mem_univ _⟩
        rw [h1, _root_.map_sum, unramifiedRegular_sum_smul_val]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul, smul_eq_mul, unramifiedRegularInversion_apply, mul_comm]
      let aR : RL := ∑ i, ℓ (w i) • a i
      have haR : ∀ z, aR.val z = ℓ (p.numerator z v) := by
        intro z
        have h1 : p.numerator z v = ∑ i, (a i).val z • w i := hw ⟨z, Set.mem_univ _⟩
        rw [h1, _root_.map_sum, unramifiedRegular_sum_smul_val]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hsWa : ∀ z, sW (p.numerator z v) w' = aR.val z := by
        intro z
        have h1 : p.numerator z v = ∑ i, (a i).val z • w i := hw ⟨z, Set.mem_univ _⟩
        rw [haR, h1, _root_.map_sum, _root_.map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_smul, map_smul, LinearMap.smul_apply, hw' i]
      have hclaim : p.denominator * cR - σc * aR = 0 := by
        apply rationalUnramifiedRegular_eq_zero_of_isOpen L hp hL _ hO hneO
        intro z hz
        have hzp : p.denominator.val z ≠ 0 := hz.1
        have hzq : q'.denominator.val z⁻¹ ≠ 0 := hz.2
        have hnum : p.numerator z v =
            p.denominator.val z • p.continuedOperator ⟨z, hz.1⟩ v := by
          change p.numerator z v =
            p.denominator.val z • ((p.denominator.val z)⁻¹ • p.numerator z v)
          rw [smul_smul, mul_inv_cancel₀ hzp, one_smul]
        have hq : N' z⁻¹ w' = c.val z⁻¹ • q'.continuedOperator ⟨z⁻¹, hz.2⟩ w' := by
          have h1 := LinearMap.congr_fun (hclear' z⁻¹) w'
          simp only [LinearMap.smul_apply] at h1
          change N' z⁻¹ w' =
            c.val z⁻¹ • ((q'.denominator.val z⁻¹)⁻¹ • q'.numerator z⁻¹ w')
          rw [smul_comm, h1, smul_smul, inv_mul_cancel₀ hzq, one_smul]
        have hA' := hadj z hz.1 hz.2 v w'
        have e1 : aR.val z =
            p.denominator.val z * sV v (q'.continuedOperator ⟨z⁻¹, hz.2⟩ w') := by
          rw [← hsWa, hnum, map_smul, LinearMap.smul_apply, smul_eq_mul, hA']
        have e2 : cR.val z = c.val z⁻¹ * sV v (q'.continuedOperator ⟨z⁻¹, hz.2⟩ w') := by
          rw [hcR, hq, map_smul, smul_eq_mul]
        change p.denominator.val z * cR.val z - c.val z⁻¹ * aR.val z = 0
        rw [e1, e2]
        ring
      refine ⟨cR, fun z => ?_⟩
      have key := congrArg (fun f : RL => f.val z) (sub_eq_zero.mp hclaim)
      change p.denominator.val z * cR.val z = c.val z⁻¹ * aR.val z at key
      change p.denominator.val z * cR.val z = ℓ (σc.val z • p.numerator z v)
      rw [map_smul, smul_eq_mul, ← haR, key]
      rfl)
  exact ⟨N, hN, hNe⟩

end GenericTranspose

namespace DynamicCommonLeviPairTransposeClearing

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily Haar
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open OppositeIntertwiningHermitianAdjunction OppositeIntertwiningDualAdjunction
open DynamicOppositeHermitianAdjunctionProof DynamicOppositeDualAdjunctionProof
open DynamicOppositeContragredientDomain DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicCommonLeviPairDual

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
  Langlands.Plancherel.hermitianAdjunctionPointMeasurable
  Langlands.Plancherel.hermitianAdjunctionPointBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Borel structure on the literal Levi. -/
local instance transposeClearingLeviMeasurable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (levi χ) := borel _
local instance transposeClearingLeviBorel (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (levi χ) := ⟨rfl⟩
local instance transposeClearingLeviLocallyCompact (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (levi χ) :=
  (levi_isClosed χ).locallyCompactSpace
local instance transposeClearingLeviSecondCountable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (levi χ) :=
  TopologicalSpace.Subtype.secondCountableTopology (levi χ : Set (RationalPoint F G.X))
/-- Borel structure on an actual dynamic radical. -/
local instance transposeClearingRadicalMeasurable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (radical ψ) := borel _
local instance transposeClearingRadicalBorel (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (radical ψ) := ⟨rfl⟩
local instance transposeClearingRadicalLocallyCompact (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (radical ψ) :=
  (radical_isClosed ψ).locallyCompactSpace
local instance transposeClearingRadicalSecondCountable (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    SecondCountableTopology (radical ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology (radical ψ : Set (RationalPoint F G.X))
/-- Borel structure on the intersection of two actual radicals. -/
local instance transposeClearingIntersectionMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace ((radical ψ).subgroupOf (radical ψ')) := borel _
local instance transposeClearingIntersectionBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace ((radical ψ).subgroupOf (radical ψ')) := ⟨rfl⟩
/-- Borel structure on the quotient of an actual radical by an intersection. -/
local instance transposeClearingQuotientMeasurable (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    MeasurableSpace (QuotientSpace (U := radical ψ) (radical ψ')) := borel _
local instance transposeClearingQuotientBorel (ψ ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    BorelSpace (QuotientSpace (U := radical ψ) (radical ψ')) := ⟨rfl⟩

variable (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

set_option hygiene false in
local notation "Γ" => RationalPoint F G.X
set_option hygiene false in
local notation "h₀" => commonDecomposition χ ψ hψ
set_option hygiene false in
local notation "h₁" => commonDecomposition χ ψ' hψ'
set_option hygiene false in
local notation "Lχ" => parameterScheme χ
set_option hygiene false in
local notation "Rχ" => unramifiedRegularFunctions (normCharacters χ)
set_option hygiene false in
local notation "Xχ" => unramifiedCharacters (normCharacters χ)

variable (hG : IsConnectedReductive G)
  (K : OpenSubgroup (RationalPoint F G.X))
  (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ, ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : RationalPoint F G.X,
    ∃ p : parabolic ψ', ∃ k : K, g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (hbot : radical ψ ⊓ radical ψ' = ⊥)
  (hrec : ∀ m : levi χ,
    HaarModulus.closedRestrictCharacter (radical ψ) (radical_isClosed ψ) (levi χ)
        (h₀).levi_le_normalizer m *
      HaarModulus.closedRestrictCharacter (radical ψ') (radical_isClosed ψ') (levi χ)
        (h₁).levi_le_normalizer m = 1)
  (hδ : SquaredModulusCompatibility (h₀) (radical_isClosed ψ) (h₁) (radical_isClosed ψ'))
  (hδ' : SquaredModulusCompatibility (h₁) (radical_isClosed ψ') (h₀) (radical_isClosed ψ))


include hG in
/-- **A pole presentation clears the continuation itself.** If `U · Q · (numerator of pres) =
(denominator of pres) · N` for a pole presentation `pres` of a continuation `p`, then
`(U Q) · (numerator of p) = (denominator of p) · N`. -/
theorem clearing_of_polePresentation {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (b₀ : Rχ) (N₀ : Xχ → V →ₗ[ℂ] W)
    (hN₀ : IsPolynomialOperatorOn Set.univ (fun z => N₀ z.val))
    (pres : RationalOperatorPolePresentation Lχ b₀ N₀) (Q : Rχ) (N : Xχ → V →ₗ[ℂ] W)
    (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val))
    (hclear : ∀ z, pres.factors.remainder.val z • Q.val z • pres.numerator z =
      pres.denominator.val z • N z) (z : Xχ) :
    (pres.factors.remainder * Q).val z • N₀ z = b₀.val z • N z := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  have hden : pres.denominator ≠ 0 := by
    rw [pres.factors.factorization]
    have hrem : pres.factors.remainder ≠ 0 := by
      intro h0
      apply pres.factors.remainder_nonzero 1
      rw [h0]
      rfl
    have := rationalUnramifiedRegularFunctions_isDomain Lχ hp hL
    refine mul_ne_zero ?_ hrem
    change (pres.factors.poles.map (fun r => r.factor Lχ)).prod ≠ 0
    apply List.prod_ne_zero
    intro h0
    obtain ⟨r, -, hr⟩ := List.mem_map.mp h0
    exact r.factor_ne_zero Lχ hL hr
  have hd : Dense {x : (Set.univ : Set Xχ) | pres.denominator.val x.val ≠ 0} :=
    rationalUnramifiedRegular_dense_nonzero_on_open Lχ hp hL _ hden isOpen_univ
  apply LinearMap.ext
  intro v
  have heq := polynomial_eq_of_regular_smul_eq (U := (Set.univ : Set Xχ)) pres.denominator hd
    (f := fun x => (pres.factors.remainder * Q).val x.val • N₀ x.val v)
    (g := fun x => b₀.val x.val • N x.val v)
    (((hN₀ v).regular_smul (pres.factors.remainder * Q)))
    (((hN v).regular_smul b₀)) (fun x => by
      have hc := LinearMap.congr_fun (pres.cross x.val) v
      have hq := LinearMap.congr_fun (hclear x.val) v
      simp only [LinearMap.smul_apply] at hc hq
      change pres.denominator.val x.val •
          ((pres.factors.remainder.val x.val * Q.val x.val) • N₀ x.val v) =
        pres.denominator.val x.val • (b₀.val x.val • N x.val v)
      calc pres.denominator.val x.val •
            ((pres.factors.remainder.val x.val * Q.val x.val) • N₀ x.val v)
          = (pres.factors.remainder.val x.val * Q.val x.val) •
              (pres.denominator.val x.val • N₀ x.val v) := smul_comm _ _ _
        _ = (pres.factors.remainder.val x.val * Q.val x.val) •
              (b₀.val x.val • pres.numerator x.val v) := by rw [hc]
        _ = b₀.val x.val • (pres.factors.remainder.val x.val • Q.val x.val •
              pres.numerator x.val v) := by rw [smul_comm, mul_smul]
        _ = b₀.val x.val • (pres.denominator.val x.val • N x.val v) := by rw [hq]
        _ = pres.denominator.val x.val • (b₀.val x.val • N x.val v) := smul_comm _ _ _)
  exact congrFun heq ⟨z, Set.mem_univ _⟩

set_option maxHeartbeats 3200000 in
include hG hψK hψ'K hbot hrec in
/-- **Clearing the forward integral by transposition** (Waldspurger IV.1 (11)). Let `A` be
admissible with an invariant positive definite form and `K` stable under the two Levi
projections. Let `p` continue the compact integral from `P(ψ)` to `P(ψ')` on `A` and `q'` the
integral back on `Ǎ`, on their full domains, and let `D` be a nonempty open subset of the
forward full domain. If `c · (numerator of q') = (denominator of q') · N'` with `N'`
polynomial, then there is a polynomial `N` with
`c(z⁻¹) · (numerator of p)(z) = (denominator of p)(z) · N(z)`. -/
theorem exists_transposeClearing
    (hKsplit : ∀ p : parabolic ψ, (p : Γ) ∈ K → ((h₀).projection p : Γ) ∈ K)
    (hK'split : ∀ p : parabolic ψ', (p : Γ) ∈ K → ((h₁).projection p : Γ) ∈ K)
    (A : SmoothRep.{0, u, uV} ℂ (levi χ)) (hA : A.IsAdmissible)
    (b : InvariantPositiveForm A.representation)
    (p : RationalOperatorContinuationData (pairFullDomainRegion χ K hK ψ hψ ψ' A)
      (compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A))
    (q' : RationalOperatorContinuationData
      (pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient)
      (compactFamily χ hG K hK ψ' hψ' hψ'K ψ hψ hψK hδ' A.contragredient))
    {D : Set Xχ} (hD : IsOpen D) (hne : D.Nonempty)
    (hDΩ : D ⊆ pairFullDomainRegion χ K hK ψ hψ ψ' A)
    (c : Rχ) (N' : Xχ → CompactInductionPicture (h₁) K A.contragredient →ₗ[ℂ]
      CompactInductionPicture (h₀) K A.contragredient)
    (hN' : IsPolynomialOperatorOn Set.univ (fun z => N' z.val))
    (hclear' : ∀ y, c.val y • q'.numerator y = q'.denominator.val y • N' y) :
    ∃ N : Xχ → CompactInductionPicture (h₀) K A →ₗ[ℂ] CompactInductionPicture (h₁) K A,
      IsPolynomialOperatorOn Set.univ (fun z => N z.val) ∧
      ∀ x, (unramifiedRegularInversion (normCharacters χ) c).val x • p.numerator x =
        p.denominator.val x • N x := by
  let hL := parameterScheme_isConnectedReductive χ hG
  let hp := parameterProjection_continuous χ
  have hinvD : ∀ w ∈ D, w⁻¹ ∈ pairFullDomainRegion χ K hK ψ' hψ' ψ A.contragredient :=
    fun w hw => inv_mem_pairFullDomainRegion_contragredient χ hG K hK ψ hψ hψK ψ' hψ' hψ'K
      hbot hrec hδ' A hA b (hDΩ hw)
  obtain ⟨y₀, hy₀⟩ := hne
  have hpd : p.denominator ≠ 0 := by
    intro h0
    exact p.denominator_nonzero ⟨y₀, hDΩ hy₀⟩ (by rw [h0]; rfl)
  have hqd : q'.denominator ≠ 0 := by
    intro h0
    exact q'.denominator_nonzero ⟨y₀⁻¹, hinvD y₀ hy₀⟩ (by rw [h0]; rfl)
  have hsW : ∀ w : CompactInductionPicture (h₁) K A,
      (∀ w', compactPictureDualBilin (h₁) K hK A w w' = 0) → w = 0 := by
    intro w hw
    by_contra hw0
    obtain ⟨w', hw'⟩ := exists_compactPictureDualPairing_ne_zero_of_form (h₁) K hK A b hw0
    exact hw' (hw w')
  exact exists_transposeClearing_of_adjoint Lχ hL (compactPictureDualBilin (h₀) K hK A)
    (compactPictureDualBilin (h₁) K hK A) hsW p q' hpd hqd
    (fun z hz hz' v w' => continuedOperator_dualAdjoint Lχ hp hL
      (compactPictureDualBilin (h₀) K hK A) (compactPictureDualBilin (h₁) K hK A) p q' hD
      ⟨y₀, hy₀⟩ hDΩ hinvD
      (fun w hw u u' => compactFamily_dualAdjunction χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hbot hrec
        hδ hδ' hKsplit hK'split A ⟨w, hDΩ hw⟩ (hinvD w hw) u u') ⟨z, hz⟩ hz' v w')
    c N' hN' hclear'

end DynamicCommonLeviPairTransposeClearing

end Langlands.Plancherel
