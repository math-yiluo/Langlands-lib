import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCSignedCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCAmbientBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCompactTensor
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionTargets
import Langlands.Representation.Plancherel.RationalUnitaryCompactFactorization

/-! # Compact factorization of the weighted c-family -/

noncomputable section

set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option hygiene false

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal TensorProduct

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open Induction UnramifiedOperatorFamily StandardIntertwining DynamicCommonLeviComposition
  DynamicCommonLeviCompact DynamicCommonLeviContinuation ActualCommonLeviTensor
  DynamicOppositeCanonicalScalar ActualCommonLeviV3 DynamicCommonLeviPresentations
  ActualCommonLeviCompactTensor ActualCommonLeviIwasawa

universe u uV uW

open DynamicOppositeStandardIntertwining RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

section BoundTransfer

variable {H₀ J₀ : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine H₀.X.left] [IsAffine J₀.X.left] [LocallyOfFiniteType J₀.X.hom]

local instance sourceParameterPointTopology : TopologicalSpace (rationalPoints H₀) :=
  rationalPointTopology F H₀.X

local instance targetParameterPointTopology : TopologicalSpace (rationalPoints J₀) :=
  rationalPointTopology F J₀.X

local notation "X[" H "]" => unramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul)
local notation "R[" H "]" => unramifiedRegularFunctions (fun ψ => (rationalNormCharacters H ψ).toMul)

private theorem exists_boundModel_of_clearing
    (hJ : IsConnectedReductive J₀) (f : H₀ ≅ J₀)
    {V W Wn V' : Type*} {W' : Type uW}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [NormedAddCommGroup Wn] [NormedSpace ℂ Wn]
    [AddCommGroup V'] [Module ℂ V'] [AddCommGroup W'] [Module ℂ W']
    (eNorm : W ≃ₗ[ℂ] Wn)
    {Ω : Set X[J₀]} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    {S : Set X[H₀]} (hSo : IsOpen S) (hSd : Dense S)
    {family : Ω → V' →ₗ[ℂ] W'}
    (N : X[H₀] → V →ₗ[ℂ] W) (d : R[H₀]) (hd : d ≠ 0)
    (hN : IsPolynomialOperatorOn Set.univ (fun z => N z.val))
    (hB : HasClearedUnitaryBound H₀ (fun z => eNorm.toLinearMap.comp (N z)) d)
    (P : X[J₀] → V' →ₗ[ℂ] V) (hP : IsPolynomialOperatorOn Set.univ (fun z => P z.val))
    (L : W →ₗ[ℂ] W')
    (hA : ∀ z (hz : z ∈ Ω), rationalUnramifiedCharacterRestrict f.hom z ∈ S →
      d.val (rationalUnramifiedCharacterRestrict f.hom z) • family ⟨z, hz⟩ =
        L.comp ((N (rationalUnramifiedCharacterRestrict f.hom z)).comp (P z))) :
    ∃ (E : Type uW) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (e : W' ≃ₗ[ℂ] E),
      ∀ r : RationalOperatorContinuationData Ω family,
        HasClearedUnitaryBound J₀ (fun z => e.toLinearMap.comp (r.numerator z)) r.denominator := by
  let eParam := rationalCharacterRestrictionHomeomorph f
  let U := eParam ⁻¹' S
  let O := Ω ∩ U
  have hU : Dense U := eParam.isOpenQuotientMap.dense_preimage_iff.mpr hSd
  have hO : IsOpen O := hΩ.inter (hSo.preimage eParam.continuous)
  have hOne : O.Nonempty := hU.inter_open_nonempty Ω hΩ hne
  have hOΩ : O ⊆ Ω := Set.inter_subset_left
  obtain ⟨E, nE, sE, ⟨e⟩⟩ := exists_normedComplexModel W'
  let := nE
  let := sE
  refine ⟨E, nE, sE, e, fun r => ?_⟩
  refine hasClearedUnitaryBound_of_compactFactorization hJ f e.toLinearMap hO hOne hOΩ r
    (fun z => eNorm.toLinearMap.comp (N z)) d hd (hN.postcomp eNorm.toLinearMap) hB P hP
    (L.comp eNorm.symm.toLinearMap) ?_
  intro z hz
  simpa only [rationalUnramifiedRegularFunctionsMap_apply, LinearMap.comp_assoc,
    LinearEquiv.symm_comp_assoc] using hA z hz.1 hz.2

end BoundTransfer

/-- Compare two scalar multiples of linear maps one component at a time. -/
private theorem smul_eq_of_parts {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] {c c' : ℂ} {F F' G G' : V →ₗ[ℂ] W}
    (hc : c = c') (hF : F = F') (hG : G = G') (h : c' • F' = G') : c • F = G := by
  subst hc hF hG
  exact h

/-- Scalar multiples of linear maps agree when their scalars and maps agree. -/
private theorem smul_congr_parts {V W : Type*} [AddCommMonoid V] [Module ℂ V]
    [AddCommMonoid W] [Module ℂ W] {c c' : ℂ} {F F' : V →ₗ[ℂ] W}
    (hc : c = c') (hF : F = F') : c • F = c' • F' := by
  subst hc hF
  rfl

private theorem tensor_eq_of_factorizations
    {U₀ V₀ U₁ V₁ U₂ V₂ U₃ V₃ : Type*}
    [AddCommMonoid U₀] [Module ℂ U₀] [AddCommMonoid V₀] [Module ℂ V₀]
    [AddCommMonoid U₁] [Module ℂ U₁] [AddCommMonoid V₁] [Module ℂ V₁]
    [AddCommMonoid U₂] [Module ℂ U₂] [AddCommMonoid V₂] [Module ℂ V₂]
    [AddCommMonoid U₃] [Module ℂ U₃] [AddCommMonoid V₃] [Module ℂ V₃]
    {P : U₀ →ₗ[ℂ] U₁} {Q : V₀ →ₗ[ℂ] V₁}
    {J : U₁ →ₗ[ℂ] U₂} {J' : V₁ →ₗ[ℂ] V₂}
    {R : U₂ →ₗ[ℂ] U₃} {R' : V₂ →ₗ[ℂ] V₃}
    {F₁ : U₀ →ₗ[ℂ] U₃} {F₂ : V₀ →ₗ[ℂ] V₃}
    (hF₁ : F₁ = R ∘ₗ J ∘ₗ P) (hF₂ : F₂ = R' ∘ₗ J' ∘ₗ Q) :
    TensorProduct.map F₁ F₂ =
      TensorProduct.map R R' ∘ₗ TensorProduct.map J J' ∘ₗ TensorProduct.map P Q := by
  simp only [hF₁, hF₂, TensorProduct.map_comp]

private theorem weighted_comp_eq_of_factorizations
    {Src U₀ U₁ U₂ U₃ Tgt : Type*}
    [AddCommMonoid Src] [Module ℂ Src] [AddCommMonoid Tgt] [Module ℂ Tgt]
    [AddCommMonoid U₀] [Module ℂ U₀] [AddCommMonoid U₁] [Module ℂ U₁]
    [AddCommMonoid U₂] [Module ℂ U₂] [AddCommMonoid U₃] [Module ℂ U₃]
    {e : Src →ₗ[ℂ] U₀} {target : U₃ →ₗ[ℂ] Tgt}
    {P : U₀ →ₗ[ℂ] U₁} {J : U₁ →ₗ[ℂ] U₂} {R : U₂ →ₗ[ℂ] U₃} {M M' : U₀ →ₗ[ℂ] U₃}
    {C : Src →ₗ[ℂ] Tgt} {c : ℂ}
    (hC : C = c • (target ∘ₗ M ∘ₗ e)) (hM : M' = R ∘ₗ J ∘ₗ P) (hTensor : M = M') :
    C = (target ∘ₗ R) ∘ₗ (c • J) ∘ₗ (P ∘ₗ e) := by
  subst hTensor
  simp only [hC, hM, LinearMap.comp_assoc, LinearMap.smul_comp, LinearMap.comp_smul]

private theorem clears_of_factorized_family
    {Src U W Tgt : Type*}
    [AddCommMonoid Src] [Module ℂ Src] [AddCommMonoid Tgt] [Module ℂ Tgt]
    [AddCommMonoid U] [Module ℂ U] [AddCommMonoid W] [Module ℂ W]
    {C : Src →ₗ[ℂ] Tgt} {P : Src →ₗ[ℂ] U} {R : W →ₗ[ℂ] Tgt} {N J J' : U →ₗ[ℂ] W}
    {b : ℂ} (hC : C = R ∘ₗ J ∘ₗ P) (hN : N = b • J')
    (input : Src →ₗ[ℂ] U) (output : W →ₗ[ℂ] Tgt)
    (hInput : P = input) (hMiddle : J = J') (hOutput : R = output) :
    b • C = output ∘ₗ N ∘ₗ input := by
  simp only [hC, hN, hInput, hMiddle, hOutput, LinearMap.smul_comp, LinearMap.comp_smul]

private theorem tensor_map_congr_parts
    {U₁ V₁ U₂ V₂ : Type*}
    [AddCommMonoid U₁] [Module ℂ U₁] [AddCommMonoid V₁] [Module ℂ V₁]
    [AddCommMonoid U₂] [Module ℂ U₂] [AddCommMonoid V₂] [Module ℂ V₂]
    {P P' : U₁ →ₗ[ℂ] U₂} {Q Q' : V₁ →ₗ[ℂ] V₂} (hp : P = P') (hq : Q = Q') :
    TensorProduct.map P Q = TensorProduct.map P' Q' :=
  congrArg₂ TensorProduct.map hp hq

attribute [local instance] factorCompactAmbientAffine factorCompactLeviAffineHom
  factorCompactLeviAffine factorCompactLeviFiniteType

local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
local notation "M" => RationalPointFamily.levi i ν I
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
local notation "H" => lowerAmbient i ν (rootSet i ν I')
local notation "m" => (n : rationalPoints G)
local notation "χG" => CommGroupScheme.groupHom ζ ≫ i
local notation "χ" => χG ≫ (G.innerIso m).hom
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
local notation "eG" => standardLeviDynamicHomeomorph hG hi hν I hζ
local notation "h₊" => outerCentralizer_pos hG hi hν I' hζ'
local notation "h₋" => outerCentralizer_neg hG hi hν I' hζ'
local notation "f" => weightedCParameterIso hG hi hν I hζ n
local notation "L" => parameterScheme χ
local notation "liftParam" => rationalUnramifiedCharacterRestrict (f).hom
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
local notation "X" => unramifiedCharacters ν₀
local notation "Z" => unramifiedCharacters (normCharacters χ)
local notation "Reg" => unramifiedRegularFunctions (normCharacters χ)
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀
local notation "B" => π.obj
local notation "A" => conjugateRepresentation χG m (SmoothRep.pullback eG B)
local notation "Vertex" => GalleryVertex χ
local notation "θ" => (⟨χ, rfl⟩ : Vertex)
local notation "x" => weightedCAuxiliaryVertex hG hi hν I I' hζ n hn ζ' h₊
local notation "y" => weightedCAuxiliaryVertex hG hi hν I I' hζ n hn (-ζ') h₋
local notation "s" => (weightedC_conjugatedCocharacter_eq (i := i) (ζ := ζ) n).symm
local notation "K'" => lowerK hG hi hν I I' hζ n hn hRefl hCST π PM
local notation "hK'" => lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM
local notation "hPK'" => lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM
local notation "ι" => rationalPoints.map (Standard.leviHom i ν (rootSet i ν I'))
local notation "e₊" => weightedC_factorCoefficientEquiv hG hi hν I I' hζ n hn ζ' h₊ B
local notation "e₋" => weightedC_dualFactorCoefficientEquiv hG hi hν I I' hζ hζ' n hn B
local notation "L₊" => cFactorAmbientInput hG hi hν I I' hζ n hn ζ' h₊ K hK hPK B A e₊ θ s
local notation "L₋" => cFactorAmbientInput hG hi hν I I' hζ n hn (-ζ') h₋ K hK hPK
  (B).contragredient (A).contragredient e₋ θ s
local notation "R₊" => cFactorAmbientOutput hG hi hν I I' hζ n hn ζ' h₊ K hK hPK B A e₊ K' hK' hPK'
local notation "R₋" => cFactorAmbientOutput hG hi hν I I' hζ n hn (-ζ') h₋ K hK hPK
  (B).contragredient (A).contragredient e₋ K' hK' hPK'
local notation "FS" => cCompactSourceChart hG hi hν I K hK hPK B
local notation "FT" => cCompactTargetMap hG hi hν I I' hζ (ζ' := ζ') n hn K hK B K' hK' hPK'
local notation "D₀" => cWeightedDomain hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM
local notation "Gδ" => weightedCAmbientDensityValue hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM
local notation "Lδ" => weightedCLowerDensityValue hG hi hν I I' hζ hζ' n hn K hK hRefl hCST π PG PM
local notation "A₀" => weightedCompactFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PG PM hN
local notation "W₀" => ProductInducedCompactPicture
  (isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)) K B
local notation "Wₛ" => ProductInducedCompactPicture (decomposition χs) K' (SmoothRep.pullback (eₛ).symm B)
local notation "V[" v "]" => CompactInductionPicture
  (commonDecomposition χ (v : Vertex).val (v : Vertex).property) K A
local notation "D[" v "]" => CompactInductionPicture
  (commonDecomposition χ (v : Vertex).val (v : Vertex).property) K (A).contragredient
local notation "Input" => weightedCCompactInput hG hi hν I I' hζ hζ' n hn K hK hPK π
local notation "Output" => weightedCCompactOutput hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
local notation "Datum[" v "," w "]" => GenericComparisonData χ hG K hK
  (v : Vertex).val (v : Vertex).property (iw v) (w : Vertex).val (w : Vertex).property (iw w) A
local notation "Locus[" d "," v "," w "]" => genericLocus χ hG K hK (v : Vertex).val
  (v : Vertex).property (iw v) (w : Vertex).val (w : Vertex).property (iw w) A (d).forward (d).reverse
local notation "N[" a "]" => galleryWeightedNumerator χ hG A K hK iw p y θ x g₀ a
local notation "B[" d "]" => galleryWeightedDenominator χ hG A K hK iw p y θ x g₀ d
local notation "Ex" => compactNormModel χ hG A K hK (x).val (x).property (iw x) bForm
local notation "Ey" => compactNormModel χ hG (A).contragredient K hK (y).val (y).property (iw y)
  (dualInvariantForm bForm (compactOpenCofinal_of_nonarchimedean (levi χ)) hsq.1)
local notation "Ω" => (Φ) ⁻¹' interior D₀
local notation "Family" => fun z : (Ω : Set X) => A₀ ⟨(Φ) z.val, interior_subset z.property⟩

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
  ActualCommonLeviV3.leviLocallyCompact ActualCommonLeviV3.leviMeasurable ActualCommonLeviV3.leviBorel

attribute [local instance] factorCompactPointTopology ActualCommonLeviV3.ambientMeasurable
  ActualCommonLeviV3.ambientBorel

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M))
  (PG : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG (SmoothRep.pullback eG π.obj))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)
  (hN : CommonCompactNormalization hG hi hν I I' hζ n hn K hRefl hCST π PG PM)

include hN in
private theorem lowerK_mapsTo : ∀ k : K', ι (k : rationalPoints H) ∈ K := by
  intro k
  have hk := k.property
  change (k : rationalPoints H) ∈ PM.K.toSubgroup at hk
  rw [hN.lower] at hk
  exact hk

private def weightedCCompactInput (z : X) : W₀ →ₗ[ℂ] (V[θ] ⊗[ℂ] D[θ]) :=
  TensorProduct.map (L₊ z) (L₋ z⁻¹) ∘ₗ (FS).symm.toLinearMap

private def weightedCCompactOutput : (V[x] ⊗[ℂ] D[y]) →ₗ[ℂ] Wₛ :=
  FT ∘ₗ TensorProduct.map (R₊ 1) (R₋ 1)

private theorem weightedCCompactInput_polynomial :
    IsPolynomialOperatorOn Set.univ (fun z => Input z.val) := by
  have hInputPlus := cFactorAmbientInput_polynomial hG hi hν I I' hζ n hn ζ' h₊ K hK hPK B A e₊ θ s
  have hInputMinus := cFactorAmbientInput_polynomial hG hi hν I I' hζ n hn (-ζ') h₋ K hK hPK
    (B).contragredient (A).contragredient e₋ θ s
  have hInv : IsPolynomialOperatorOn Set.univ (fun z => L₋ (z.val : X)⁻¹) :=
    fun v => (hInputMinus v).inversion
  exact (hInputPlus.tensor hInv).precomp (FS).symm.toLinearMap

private theorem tensorClearingSquare
    {U₀ V₀ U₁ V₁ U₂ V₂ U₃ V₃ Src Tgt : Type*}
    [AddCommGroup U₀] [Module ℂ U₀] [AddCommGroup V₀] [Module ℂ V₀]
    [AddCommGroup U₁] [Module ℂ U₁] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup U₂] [Module ℂ U₂] [AddCommGroup V₂] [Module ℂ V₂]
    [AddCommGroup U₃] [Module ℂ U₃] [AddCommGroup V₃] [Module ℂ V₃]
    [AddCommGroup Src] [Module ℂ Src] [AddCommGroup Tgt] [Module ℂ Tgt]
    (e : Src →ₗ[ℂ] (U₀ ⊗[ℂ] V₀)) (target : (U₃ ⊗[ℂ] V₃) →ₗ[ℂ] Tgt)
    (P : U₀ →ₗ[ℂ] U₁) (Q : V₀ →ₗ[ℂ] V₁)
    (opPlus : U₁ →ₗ[ℂ] U₂) (opMinus : V₁ →ₗ[ℂ] V₂)
    (R : U₂ →ₗ[ℂ] U₃) (outMinus : V₂ →ₗ[ℂ] V₃)
    (b c : ℂ) (N : (U₁ ⊗[ℂ] V₁) →ₗ[ℂ] (U₂ ⊗[ℂ] V₂)) (C : Src →ₗ[ℂ] Tgt)
    {F₁ : U₀ →ₗ[ℂ] U₃} {F₂ : V₀ →ₗ[ℂ] V₃}
    (hC : C = c • (target ∘ₗ TensorProduct.map F₁ F₂ ∘ₗ e))
    (hF₁ : F₁ = R ∘ₗ opPlus ∘ₗ P) (hF₂ : F₂ = outMinus ∘ₗ opMinus ∘ₗ Q)
    (hN : N = b • (c • TensorProduct.map opPlus opMinus)) :
    b • C = (target ∘ₗ TensorProduct.map R outMinus) ∘ₗ N ∘ₗ (TensorProduct.map P Q ∘ₗ e) := by
  simp only [hC, hF₁, hF₂, hN, TensorProduct.map_comp, LinearMap.comp_assoc,
    LinearMap.smul_comp, LinearMap.comp_smul]

private theorem weightedCompactFamily_eq_smul (q : D₀) :
    A₀ q = (Gδ q * (Lδ q)⁻¹) •
      cCompactFamily hG hi hν I I' hζ hζ' n hn K hK hCST hPK hK' hPK' B ⟨q.val, q.property.1⟩ := by
  simp only [weightedCompactFamily, cWeightedCompactFamily, weightedCAmbientDensityValue,
    weightedCLowerDensityValue]

private theorem smul_eq_of_weight_and_tensor {T : Type*} [SMul ℂ T]
    {weighted plain tensor : T} {a b : ℂ}
    (hWeight : weighted = a • plain) (hScalar : a = b) (hTensor : plain = tensor) :
    weighted = b • tensor :=
  hWeight.trans (congrArg₂ (· • ·) hScalar hTensor)

variable (iw : ∀ (v : Vertex) (g : rationalPoints G), ∃ p : parabolic v.val, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (p : CompactContinuationSystem χ hG A K hK iw)

variable (g₀ : Datum[y,θ]) (g₁ : Datum[x,y])

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem weightedCCompact_clears [Nontrivial A] [Nontrivial (A).contragredient]
    (hadm : (A).IsAdmissible) (a d : Reg) (z : X) (hz : (Φ) z ∈ D₀)
    (hp : (liftParam) z ∈ (p θ x).regularRegion)
    (hg₀ : (liftParam) z ∈ Locus[g₀,y,θ]) (hg₁ : (liftParam) z ∈ Locus[g₁,x,y])
    (hd : d.val ((liftParam) z) ≠ 0)
    (hw : Gδ ⟨(Φ) z, hz⟩ * (Lδ ⟨(Φ) z, hz⟩)⁻¹ = a.val ((liftParam) z) / d.val ((liftParam) z)) :
    (B[d]).val ((liftParam) z) • A₀ ⟨(Φ) z, hz⟩ = Output ∘ₗ (N[a] ((liftParam) z) ∘ₗ Input z) := by
  have hKL := lowerK_mapsTo hG hi hν I I' hζ n hn K hRefl hCST π PG PM hN
  have hT := cCompactFamily_eq_tensor hG hi hν I I' hζ hζ' n hn K hK hCST hPK B K' hK' hPK' z hz.1
  have hDual := cFactorDualConvergence hG hi hν I I' hζ hζ' n hn K hK B z hz.1
  have hA := weightedC_plusFactor_continued hG hi hν I I' hζ hζ' n hn K hK hPK hCST B K' hK' hPK'
    hKL iw p g₀ g₁ ⟨z, hz.1.1⟩ hp hg₀ hg₁
  have hB := weightedC_minusFactor_continued hG hi hν I I' hζ hζ' n hn K hK hPK hCST B K' hK' hPK'
    hKL iw g₀ hadm z hDual hg₀
  have hC := galleryWeightedNumerator_clears χ hG A K hK iw p y θ x g₀ a d ((liftParam) z) hd hp
    hg₀.choose.2
  have hWeight := weightedCompactFamily_eq_smul hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
    π PG PM hN ⟨(Φ) z, hz⟩
  have hWeighted := smul_eq_of_weight_and_tensor hWeight hw hT
  simp only [compactContinuationValue] at hC
  simp only [RationalOperatorContinuationData.continuedOperator, Subtype.coe_mk] at hA hB
  have hMaps := tensor_eq_of_factorizations hA hB
  have hLhs := weighted_comp_eq_of_factorizations hWeighted hMaps rfl
  have hClear := clears_of_factorized_family hLhs hC (Input z) Output rfl
    (by
      refine smul_congr_parts ?hWeight ?hTensor
      case hWeight => rfl
      case hTensor =>
        refine tensor_map_congr_parts ?hPlus ?hMinus
        case hPlus => exact smul_congr_parts rfl rfl
        case hMinus => exact smul_congr_parts rfl rfl)
    rfl
  refine smul_eq_of_parts ?hc ?hF ?hG hClear
  case hc => rfl
  case hF => rfl
  case hG => rfl

variable (C : Subgroup (levi χ)) [C.Normal] (hC : C ≤ Subgroup.center (levi χ))
  [MeasurableSpace (levi χ ⧸ C)] [BorelSpace (levi χ ⧸ C)]
  (mq : Measure (levi χ ⧸ C)) [mq.IsHaarMeasure] [mq.IsInvInvariant]
  (hsq : IsSquareIntegrableModCentralSubgroup C hC (A).representation mq)
  (hIr : (A).IsIrreducible) (hCs : IsActualSplitCenter χ C)
  (bForm : InvariantPositiveForm (A).representation)
  {Tc : CommGroupScheme (Spec (CommRingCat.of F))}
  {sc : Tc.toGrp ⟶ L} (hs : IsSplitComponent sc)

include iw p g₀ g₁ hsq hIr hCs bForm hs in
set_option backward.isDefEq.respectTransparency false in
/-- The mixed ambient tensor bound gives one normed lower compact model
that works for every rational continuation of the actual weighted family. -/
theorem weightedC_hasClearedUnitaryBound_of_translatedData
    [Nontrivial A] [Nontrivial (A).contragredient]
    (hPG : PG.canonicalScalar ≠ 0) (hPM : PM.canonicalScalar ≠ 0) (hne : (interior D₀).Nonempty) :
    ∃ (E : Type (max u uV)) (_ : NormedAddCommGroup E) (_ : NormedSpace ℂ E) (e : Wₛ ≃ₗ[ℂ] E),
      ∀ r : RationalOperatorContinuationData Ω Family,
        HasClearedUnitaryBound M₀ (fun z => e.toLinearMap.comp (r.numerator z)) r.denominator := by
  classical
  have hAmbient := exists_weightedCAmbientCompactBound hG hi hν I I' hζ hζ' n hn K hK hRefl hCST
    π PG PM hN iw p g₀ g₁ C hC mq hsq hIr hCs bForm hs hPG hPM
  refine hAmbient.elim fun a ha => ha.elim fun d hd => hd.elim fun S hS => ?_
  have hΩ : IsOpen (Ω : Set X) := isOpen_interior.preimage (Φ).continuous
  have hΩne : (Ω : Set X).Nonempty := hne.preimage (Φ).surjective
  have hSo := (hS.2.1 : IsDenseOpenUnitaryRegion L S).isOpen
  have hSd := (hS.2.1 : IsDenseOpenUnitaryRegion L S).dense
  have hM := BruhatTits.SpecialCompact.standardLevi_isConnectedReductive hG i hi ν hν
    (rootSet i ν I) (rootSet_subset i ν I)
  have hPolynomial := galleryWeightedNumerator_polynomial χ hG A K hK iw p y θ x g₀ a
  have hInput := weightedCCompactInput_polynomial hG hi hν I I' hζ hζ' n hn K hK hPK π
  refine exists_boundModel_of_clearing hM f (family := Family) (TensorProduct.congr (Ex) (Ey))
    hΩ hΩne hSo hSd (N[a]) (B[d]) hS.1 hPolynomial hS.2.2.2.1 Input hInput Output ?_
  intro z hz hzS
  have hzD : (Φ) z ∈ D₀ := interior_subset hz
  have hReg := hS.2.2.1 ((liftParam) z) hzS
  have hWeight := hS.2.2.2.2 z hzD hzS
  have hθ : θ ∈ ({θ, GalleryVertex.opposite θ, x, GalleryVertex.opposite x, y} : Finset Vertex) := by simp
  have hx : x ∈ ({θ, GalleryVertex.opposite θ, x, GalleryVertex.opposite x, y} : Finset Vertex) := by simp
  have hp : (liftParam) z ∈ (p θ x).regularRegion := hReg.1 θ hθ x hx
  have hClear := weightedCCompact_clears hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK
    π PG PM hN iw p g₀ g₁ hsq.1 a d z hzD hp hReg.2.2.1 hReg.2.2.2 hReg.2.1 hWeight
  refine smul_eq_of_parts ?hc ?hF ?hG hClear
  case hc => rfl
  case hF => rfl
  case hG => rfl

end Langlands.HarishChandraSchwartz.WeakExpansion
