import Langlands.GroupScheme.AffineLinearEmbeddingProof
import Langlands.Global.ReductiveInfiniteAdelicManifold
import Langlands.Shimura.Unitary.ClozelProjectedArchimedeanSlice
import Langlands.Shimura.Unitary.SimilitudeArchimedeanMaximalCompact
import Langlands.Shimura.Unitary.SimilitudeAutomorphicUnitaryFactors

/-! # A similitude tensor realization with a prescribed unitary occurrence -/

noncomputable section

open NumberField CategoryTheory Opposite AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

attribute [local instance 100] LieRing.ofAssociativeRing

open AlgebraInvolution Langlands.Archimedean Langlands.Global Langlands.GroupScheme
open RestrictionSplitCentre AdelicGroupPoints
open Langlands.Shimura.HarrisClozel (IsClosedIrreducible)
open Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame (unitaryFiniteAdelicInclusion)

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {r : ℕ} (D : CentralSimpleUnitaryData E F A (r + 1))
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1) Φ)

local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "H" => Lp ℂ 2 (canonicalMeasure ℚ G)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure ℚ U)
local notation "ι" => D.unitaryArchimedeanPairInclusion C

set_option maxHeartbeats 1500000 in
/-- A joint tensor realization of a scalar-character similitude summand with
finite and archimedean occurrence in a specified unitary summand. -/
structure ClozelSimilitudeTensorRealization [Module.Finite ℚ A]
    (hG : IsConnectedReductive G) (hU : IsConnectedReductive U)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ U centralSplitTorusCharacter hU)) where
  exponent : ℕ
  character : HeckeCharacter ℚ
  exponent_le_one : exponent ≤ 1
  character_infinity : ∀ t : ℝˣ, character.onIdeles (RationalIdeleSign.realInclusion t) =
    RationalIdeleSign.complexOfRealUnit t ^ exponent
  norm_character : ∀ x : Ideles ℚ,
    ‖(character.onIdeles x : ℂ)‖ = ((IdeleAbsoluteValue.full ℚ x : NNReal) : ℝ) ^ exponent
  subspace : Submodule ℂ H
  irreducible : Langlands.Analysis.IsIrreducibleSubrepresentation
    (canonicalL2RightAction ℚ G centralSplitTorusCharacter hG) subspace
  scalarCharacter : subspace ≤ D.ClozelScalarL2 hG (clozelUnitaryScalarCharacterOnPoints character)
  adelicCompact : Subgroup (AdelicGroupPoints ℚ G)
  maximalCompact : IsMaximalCompactSubgroup ℚ G adelicCompact
  comap_compact : adelicCompact.comap (ofInfinite ℚ G).toMonoidHom = D.infiniteArchimedeanCompact C
  dimension : ℕ
  smooth : SmoothOfRelativeDimension dimension (G).X.hom
  matrixRank : ℕ
  matrixRep : MatrixRepresentation G (Fin matrixRank)
  joint : D.JointAutomorphicFormsRealization C hG adelicCompact matrixRep smooth subspace
  factors : D.AutomorphicTensorFactors C joint.toForms
  unitaryIrreducible : IsIrreducibleGKModule
    (factors.compactAction.comp (ι).groupHom) (factors.lieAction.comp (ι).lieHom)
  archimedeanEmbedding : factors.archimedean →ₗ[ℂ] H₀
  isArchimedeanEmbedding : D.IsUnitaryArchimedeanEmbedding C centralSplitTorusCharacter hU T₀
    (factors.compactAction.comp (ι).groupHom) (factors.lieAction.comp (ι).lieHom) archimedeanEmbedding
  finiteIntertwiner : Representation.IntertwiningMap
    (factors.finiteAction.comp (unitaryFiniteAdelicInclusion D))
    (T₀.toRepresentation.comp (ofFinite ℚ U).toMonoidHom)
  finiteIntertwiner_ne_zero : finiteIntertwiner ≠ 0

omit [IsScalarTower E F A] in
set_option maxHeartbeats 800000 in
private theorem matrixRank_pos {N : ℕ} (ρ : MatrixRepresentation G (Fin N))
    (hρ : IsClosedSubgroup ρ) : 0 < N := by
  by_contra! h
  have hN : N = 0 := by omega
  subst N
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  let : Mono ρ.hom.hom := Over.mono_of_mono_left _
  let S := CommAlgCat.of ℚ ℝ
  let e := D.rationalAffinePointsEquiv S
  let a := D.realScalar 2 (by norm_num)
  have ha : e.symm a = e.symm 1 := ρ.pointMatrix_injective _ (Subsingleton.elim _ _)
  have he : a = 1 := e.symm.injective ha
  have hν := congrArg (fun x : D.rationalInvolution.Points ℝ =>
    (((D.rationalInvolution.baseChange ℝ).multiplier x : ℝˣ) : ℝ)) he
  change (2 : ℝ) ^ 2 = 1 at hν
  norm_num at hν

set_option maxHeartbeats 2500000 in
/-- Choose the similitude summand and factor its finite vectors using the same
archimedean compact as in the nonvanishing of projected restriction. -/
theorem exists_clozelSimilitudeTensorRealization [Module.Finite ℚ A]
    (hD : D.IsDivision) (hpos : 3 ≤ r + 1 ∨ ∃ i, i ≠ C.distinguished)
    (hG : IsConnectedReductive G) (hU : IsConnectedReductive U)
    (T₀ : Subrepresentation (canonicalL2RightAction ℚ U centralSplitTorusCharacter hU))
    (hT₀ : IsClosedIrreducible T₀) :
    Nonempty (D.ClozelSimilitudeTensorRealization C hG hU T₀) := by
  obtain ⟨hcompactU, hcompactG⟩ := D.compactCanonicalRationalQuotients C hD
  let : CompactSpace (CanonicalQuotient ℚ U) := hcompactU
  let : CompactSpace (CanonicalQuotient ℚ G) := hcompactG
  obtain ⟨K, hK, hKinf⟩ := D.exists_maximalCompact_archimedeanCompact C hpos
  obtain ⟨e, χ, V, he, hinf, hnorm, hV, hχ, w, hwV, hwK, hw⟩ :=
    D.exists_clozelSimilitudeSummand_projectedRestriction hG hU hD C hpos T₀ hT₀ K hK.1
  let hψ := norm_clozelUnitaryScalarCharacterOnPoints χ
  obtain ⟨d, hd⟩ := hG.exists_smoothOfRelativeDimension
  let : Smooth (G).X.hom := hG.smooth
  obtain ⟨N, ρ, hρ⟩ := affineLinearEmbeddingStatement ℚ G hG.isAffineHom inferInstance
  obtain ⟨R⟩ := D.exists_jointAutomorphicFormsRealization C hD hpos hG K hK hKinf ρ
    (matrixRank_pos D ρ hρ) hρ hd V hV
  obtain ⟨S⟩ := R.exists_tensorFactors D C
  have hQ := S.projectedUnitaryMap_ne_zero hχ hU hD hpos hψ T₀ hT₀ w hwV hwK hw
  obtain ⟨y, hy⟩ := S.exists_projectedArchimedeanSlice_ne_zero hχ hU hD hpos hψ T₀ hT₀ hQ
  have hirr := S.unitaryRestriction_irreducible (Nat.succ_pos r) hD
  have hemb := S.isUnitaryArchimedeanEmbedding_projectedSlice hχ hU hD hpos hψ T₀ hT₀
    hK hV hirr y hy
  obtain ⟨f, hf⟩ := S.exists_nonzero_finiteUnitaryIntertwiner hχ hU hD hpos hψ T₀ hT₀ w hwV hwK hw
  exact ⟨{
    exponent := e
    character := χ
    exponent_le_one := he
    character_infinity := hinf
    norm_character := hnorm
    subspace := V
    irreducible := hV
    scalarCharacter := hχ
    adelicCompact := K
    maximalCompact := hK
    comap_compact := hKinf
    dimension := d
    smooth := hd
    matrixRank := N
    matrixRep := ρ
    joint := R
    factors := S
    unitaryIrreducible := hirr
    archimedeanEmbedding := _
    isArchimedeanEmbedding := hemb
    finiteIntertwiner := f
    finiteIntertwiner_ne_zero := hf }⟩

end Langlands.Shimura.CentralSimpleUnitaryData
