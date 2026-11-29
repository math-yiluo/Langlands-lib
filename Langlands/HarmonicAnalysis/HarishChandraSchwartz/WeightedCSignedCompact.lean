import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCFactorAmbient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.WeightedCRoundTripVertices
import Langlands.Representation.Plancherel.ActualCommonLeviV3GenericData

/-! # The two signed compact c-factors on the generic comparison region -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
set_option quotPrecheck false
set_option hygiene false

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open Induction UnramifiedOperatorFamily StandardIntertwining DynamicCommonLeviComposition
  DynamicCommonLeviCompact DynamicCommonLeviContinuation ActualCommonLeviTensor
  DynamicOppositeCanonicalScalar ActualCommonLeviV3 DynamicCommonLeviPresentations

universe u uV

open DynamicOppositeStandardIntertwining RationalPointFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] factorCompactAmbientAffine factorCompactLeviAffineHom
  factorCompactLeviAffine factorCompactLeviFiniteType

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

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')
  (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))

local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
local notation "M" => RationalPointFamily.levi i ν I
local notation "H" => lowerAmbient i ν (rootSet i ν I')
local notation "m" => (n : rationalPoints G)
local notation "χG" => CommGroupScheme.groupHom ζ ≫ i
local notation "χ" => χG ≫ (G.innerIso m).hom
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
local notation "eG" => standardLeviDynamicHomeomorph hG hi hν I hζ
local notation "h₊" => outerCentralizer_pos hG hi hν I' hζ'
local notation "h₋" => outerCentralizer_neg hG hi hν I' hζ'
local notation "f" => weightedCParameterIso hG hi hν I hζ n
local notation "L" => rationalUnramifiedCharacterRestrict (f).hom
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
local notation "X" => unramifiedCharacters ν₀
local notation "Z" => unramifiedCharacters (normCharacters χ)
local notation "Φ" => unramifiedCharactersHomeomorph (leviRationalPointHomeomorph i ν I) ν₀

attribute [local instance] factorCompactPointTopology ActualCommonLeviV3.ambientMeasurable
  ActualCommonLeviV3.ambientBorel

attribute [local instance]
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel

variable (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (hCST : CentralSplitTorusCharacterStatement.{u}) (B : SmoothRep.{0, u, uV} ℂ M)
  (K' : OpenSubgroup (rationalPoints H)) (hK' : IsCompact (K' : Set (rationalPoints H)))
  (hPK' : ∀ g : rationalPoints H, ∃ p : parabolic χs, ∃ k : K',
    g = (p : rationalPoints H) * (k : rationalPoints H))

local notation "A" => conjugateRepresentation χG m (SmoothRep.pullback eG B)
local notation "Vertex" => GalleryVertex χ
local notation "θ" => (⟨χ, rfl⟩ : Vertex)
local notation "x" => weightedCAuxiliaryVertex hG hi hν I I' hζ n hn ζ' h₊
local notation "y" => weightedCAuxiliaryVertex hG hi hν I I' hζ n hn (-ζ') h₋
local notation "s" => (weightedC_conjugatedCocharacter_eq (i := i) (ζ := ζ) n).symm
local notation "e₊" => weightedC_factorCoefficientEquiv hG hi hν I I' hζ n hn ζ' h₊ B

/-- The fixed coefficient equivalence for the negative factor is induced by
contragredience and compatibility of smooth duals with pullback. -/
def weightedC_dualFactorCoefficientEquiv :
    let j := leviChange (y).val χ (y).property.symm
    (SmoothRep.pullback j (A).contragredient).representation.Equiv
      (conjugateRep hG hi hν I I' hζ n hn (-ζ') h₋ B.contragredient).representation := by
  let j := leviChange (y).val χ (y).property.symm
  let e := conjugationEquiv m (auxiliaryLevi_conj_iff hG hi hν I I' hζ n hn (-ζ') h₋)
  let b := weightedC_factorCoefficientEquiv hG hi hν I I' hζ n hn (-ζ') h₋ B
  exact (SmoothRep.equivOfIso (contragredientPullbackIso j (A)).symm).trans
    ((SmoothRep.equivOfIso (SmoothRep.contragredientIso (SmoothRep.mkIso b)).symm).trans
      (SmoothRep.equivOfIso (contragredientPullbackIso e B)))

local notation "e₋" => weightedC_dualFactorCoefficientEquiv hG hi hν I I' hζ hζ' n hn B
local notation "L₊" => cFactorAmbientInput hG hi hν I I' hζ n hn ζ' h₊ K hK hPK B A e₊ θ s
local notation "L₋" => cFactorAmbientInput hG hi hν I I' hζ n hn (-ζ') h₋ K hK hPK
  B.contragredient (A).contragredient e₋ θ s
local notation "R₊" => cFactorAmbientOutput hG hi hν I I' hζ n hn ζ' h₊ K hK hPK B A e₊ K' hK' hPK'
local notation "R₋" => cFactorAmbientOutput hG hi hν I I' hζ n hn (-ζ') h₋ K hK hPK
  B.contragredient (A).contragredient e₋ K' hK' hPK'
local notation "F₊" => cFactorOnCompact hG hi hν I I' hζ n hn ζ' h₊ K hK hPK hCST B K' hK' hPK'
local notation "F₋" => cFactorOnCompact hG hi hν I I' hζ n hn (-ζ') h₋ K hK hPK hCST
  B.contragredient K' hK' hPK'
local notation "D₊" => cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' h₊ K hK B
local notation "D₋" => cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') h₋ K hK B.contragredient
local notation "ι" => rationalPoints.map (Standard.leviHom i ν (rootSet i ν I'))

variable (hKL : ∀ k : K', ι (k : rationalPoints H) ∈ K)
  (iw : ∀ (v : Vertex) (g : rationalPoints G), ∃ p : parabolic v.val, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (p : CompactContinuationSystem χ hG A K hK iw)

local notation "Datum[" v "," w "]" => GenericComparisonData χ hG K hK
  (v : Vertex).val (v : Vertex).property (iw v) (w : Vertex).val (w : Vertex).property (iw w) A

variable (g₀ : Datum[y,θ]) (g₁ : Datum[x,y])

local notation "Locus[" d "," v "," w "]" => genericLocus χ hG K hK (v : Vertex).val
  (v : Vertex).property (iw v) (w : Vertex).val (w : Vertex).property (iw w) A (d).forward (d).reverse
local notation "I[" v "," w "]" => (normalizedInductionFunctor
  (commonDecomposition χ (v : Vertex).val (v : Vertex).property) (radical_isClosed (v : Vertex).val)).obj
  (twistObject χ w A)
local notation "Iₗ[" v "," w "]" => UnramifiedLeviInduction
  (commonDecomposition χ (v : Vertex).val (v : Vertex).property) (radical_isClosed (v : Vertex).val)
  (leviNormCharacters χ) (parameterTransport χ w) A
local notation "Iᵛ[" v "," w "]" => UnramifiedLeviInduction
  (commonDecomposition χ (v : Vertex).val (v : Vertex).property) (radical_isClosed (v : Vertex).val)
  (leviNormCharacters χ) (parameterTransport χ w) (A).contragredient

include hKL in
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The positive factor is the continued map from the translated source to the
positive auxiliary parabolic, followed by the fixed lower restriction. -/
theorem weightedC_plusFactor_continued [Nontrivial A] (z : D₊)
    (hp : (L) z.val ∈ (p θ x).regularRegion)
    (hg₀ : (L) z.val ∈ Locus[g₀,y,θ]) (hg₁ : (L) z.val ∈ Locus[g₁,x,y]) :
    F₊ z = R₊ 1 ∘ₗ (p θ x).presentation.continuedOperator ⟨(L) z.val, hp⟩ ∘ₗ L₊ z.val := by
  let w := (L) z.val
  have hIr (v : Vertex) (hv : (I[v,w]).IsIrreducible) : (Iₗ[v,w]).IsIrreducible :=
    (Langlands.isIrreducible_iff_of_equiv (normalizedInductionLeviEquiv
      (commonDecomposition χ v.val v.property) (radical_isClosed v.val)
      (radical_unimodular v.val hG) (twistObject χ w A))).mp hv
  have ha := cFactorOnCompact_continued hG hi hν I I' hζ n hn ζ' h₊ K hK hPK hCST B A e₊ K' hK' hPK'
    θ s iw (p θ x) z hp (hIr θ ((g₀).irreducible ⟨w, hg₀⟩).2) (hIr x ((g₁).irreducible ⟨w, hg₁⟩).1)
  have hR : R₊ z.val = R₊ 1 :=
    cFactorAmbientOutput_eq hG hi hν I I' hζ n hn ζ' h₊ K hK hPK B A e₊ K' hK' hPK' hKL z.val 1
  exact ha.trans (congrArg (fun R => R ∘ₗ (p θ x).presentation.continuedOperator ⟨w, hp⟩ ∘ₗ L₊ z.val) hR)

include hKL in
set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The negative factor is the reverse dual continuation of the comparison
from the negative auxiliary parabolic to the translated source. Both are
read at the inverse of the original parameter. -/
theorem weightedC_minusFactor_continued [Nontrivial (A).contragredient] (hadm : (A).IsAdmissible)
    (z : X) (hz : z⁻¹ ∈ D₋) (hg₀ : (L) z ∈ Locus[g₀,y,θ]) :
    F₋ ⟨z⁻¹, hz⟩ = R₋ 1 ∘ₗ (g₀).reverse.presentation.continuedOperator
      ⟨((L) z)⁻¹, hg₀.choose.2⟩ ∘ₗ L₋ z⁻¹ := by
  let w := (L) z
  let q := (g₀).reverse
  have hw : (L) z⁻¹ = w⁻¹ := map_inv (L) z
  have hReg : (L) z⁻¹ ∈ q.regularRegion := by
    rw [hw]
    exact hg₀.choose.2
  have hTwist : (twistObject χ w A).IsAdmissible :=
    (SmoothRep.isAdmissible_twist_iff _ _ _).mpr hadm
  have hIr (v : Vertex) (hv : (I[v,w]).IsIrreducible) : (Iᵛ[v,(L) z⁻¹]).IsIrreducible := by
    rw [hw]
    exact actualDualInduction_isIrreducible χ A hG v.val v.property K hK (iw v) w hTwist hv
  have ha := cFactorOnCompact_continued hG hi hν I I' hζ n hn (-ζ') h₋ K hK hPK hCST
    B.contragredient (A).contragredient e₋ K' hK' hPK' θ s iw q ⟨z⁻¹, hz⟩ hReg
    (hIr θ ((g₀).irreducible ⟨w, hg₀⟩).2) (hIr y ((g₀).irreducible ⟨w, hg₀⟩).1)
  have hR : R₋ z⁻¹ = R₋ 1 := cFactorAmbientOutput_eq hG hi hν I I' hζ n hn (-ζ') h₋ K hK hPK
    B.contragredient (A).contragredient e₋ K' hK' hPK' hKL z⁻¹ 1
  have hparam : (⟨(L) z⁻¹, hReg⟩ : q.regularRegion) = ⟨w⁻¹, hg₀.choose.2⟩ := Subtype.ext hw
  change F₋ ⟨z⁻¹, hz⟩ = R₋ z⁻¹ ∘ₗ q.presentation.continuedOperator
    (⟨(L) z⁻¹, hReg⟩ : q.regularRegion) ∘ₗ L₋ z⁻¹ at ha
  rw [hparam, hR] at ha
  exact ha

end Langlands.HarishChandraSchwartz.WeakExpansion
