import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexLeviCharacterModels
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtensionStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesMapRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotientProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy
import Langlands.Representation.Archimedean.ComplexPairLFactorRegularityProof

/-!
# Complex tempered holomorphy by distributional descent

Given Banach extension for complex minimal principal series, the maps from Langlands
parameters to actual inducing blocks are distribution quotients. The quotient data
before and after permutation give normalized holomorphy on the closed inversion cone.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean
open BlockShape

set_option backward.isDefEq.respectTransparency false

local instance complexTemperedLeviCompactMeasurable (n : ℕ) : MeasurableSpace (unitaryCompact ℂ n) := borel _
local instance complexTemperedLeviCompactBorel (n : ℕ) : BorelSpace (unitaryCompact ℂ n) := ⟨rfl⟩

variable {N : ℕ} {B : BlockShape N}

/-- The blockwise distributions realizing a quotient of the principal series of the
specified character list of every complex Levi block. -/
structure ComplexLeviQuotientData (π : Blocks ℂ B) (d : ∀ i, Fin (B.size i) → ComplexCharacterData) where
  order : Fin B.length → ℕ
  words : ∀ i, Fin (order i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) ℂ)
  coeff : ∀ i, Fin (order i) → ℂ
  measures : ∀ i, Fin (order i) → Measure (unitaryCompact ℂ (B.size i))
  finite : ∀ i j, IsFiniteMeasure (measures i j)
  skew : ∀ i j, ∀ X ∈ words i j, X.conjTranspose = -X
  mapsTo : ∀ i, ∀ w ∈ kFiniteFunctions (complexStandardModule (B.size i) (List.ofFn (d i)))
      (unitaryCompact ℂ (B.size i)), distributionTransform ℂ (words i) (coeff i) (measures i) w ∈ (π i).KFinite
  surjOn : ∀ i, ∀ v ∈ (π i).KFinite, ∃ w ∈ kFiniteFunctions
      (complexStandardModule (B.size i) (List.ofFn (d i))) (unitaryCompact ℂ (B.size i)),
      distributionTransform ℂ (words i) (coeff i) (measures i) w = v

namespace ComplexLeviQuotientData

variable {π : Blocks ℂ B} {d : ∀ i, Fin (B.size i) → ComplexCharacterData}
  (Q : ComplexLeviQuotientData π d)

/-- Reorder the block distributions with the Levi blocks. -/
def permute (σ : Equiv.Perm (Fin B.length)) :
    ComplexLeviQuotientData (permutedBlocks σ π) (fun i => d (σ⁻¹ i)) where
  order i := Q.order (σ⁻¹ i)
  words i := Q.words (σ⁻¹ i)
  coeff i := Q.coeff (σ⁻¹ i)
  measures i := Q.measures (σ⁻¹ i)
  finite i := Q.finite (σ⁻¹ i)
  skew i := Q.skew (σ⁻¹ i)
  mapsTo i := Q.mapsTo (σ⁻¹ i)
  surjOn i := Q.surjOn (σ⁻¹ i)

private theorem complexPositionCharacter_spec (ds : List ComplexCharacterData) (p : ℕ) :
    Continuous (complexPositionCharacter ds p) ∧ complexPositionCharacter ds p 1 = 1 ∧
      ∀ a b, complexPositionCharacter ds p (a * b) =
        complexPositionCharacter ds p a * complexPositionCharacter ds p b := by
  induction ds generalizing p with
  | nil => simp [complexPositionCharacter, continuous_const]
  | cons c cs ih =>
    cases p with
    | zero =>
      exact ⟨Units.continuous_val.comp c.character.continuous, by simp [complexPositionCharacter],
        by intro a b; simp [complexPositionCharacter]⟩
    | succ p => exact ih p

/-- Induction of the blockwise distribution quotients to the ambient group. -/
theorem isLeviQuotient : IsLeviQuotient B π (complexLeviFineBlocks B d) Q.words Q.coeff Q.measures := by
  let χ (i : Fin B.length) := complexPositionCharacter (List.ofFn (d i))
  have hspan (p : Fin N) : (complexLeviFineBlocks B d p).space = Submodule.span ℂ
      {fun g : Langlands.GeneralLinear 1 ℂ => χ (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2
        (Matrix.GeneralLinearGroup.det g)} := by
    have hχ (i : Fin B.length) (j : Fin (B.size i)) : χ i j = fun z => ((d i j).character z : ℂ) := by
      dsimp only [χ]
      rw [ComplexPermutation.complexPositionCharacter_eq_get _ _
        (by rw [List.length_ofFn]; exact j.2)]
      simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta]
    rw [hχ]
    rfl
  have h := inducedDistributionQuotient.2 N B π χ Q.order Q.words Q.coeff Q.measures
    (complexLeviFineBlocks B d) (fun i p => complexPositionCharacter_spec _ p)
    Q.finite Q.skew Q.mapsTo Q.surjOn hspan
  exact ⟨Q.finite, Q.skew, fun s f hf => ((h s).1 f hf).1, fun s f hf => ((h s).1 f hf).2,
    fun s => (h s).2⟩

end ComplexLeviQuotientData

/-- Banach extension realizes the nonzero Langlands quotient maps as the distributions
needed for Levi descent. -/
theorem exists_complexLeviQuotientData (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0})
    (π : Blocks ℂ B) (d : ∀ i, Fin (B.size i) → ComplexCharacterData)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hpar : IsBlockParameters complexParameterSystem π (fun i => List.ofFn (d i))) :
    Nonempty (ComplexLeviQuotientData π d) := by
  choose A hA₀ hA using fun i => (hpar i).2.2
  have hD (i : Fin B.length) := hasPrincipalSeriesDistributionRealization_of_intertwines (π i) (hπ i)
    (hext (B.size i) (List.ofFn (d i)) List.length_ofFn) (A i) (hA i).map_complexStandardRep
    (fun X => (hA i).map_complexStandardLie (1 ⊗ₜ X))
  choose r D c ν hν hW hQeq using hD
  refine ⟨⟨r, D, c, ν, hν, hW, ?_, ?_⟩⟩
  · intro i w hw
    exact (hQeq i ⟨w, hw⟩).symm ▸ (A i ⟨w, hw⟩).2
  · intro i v hv
    obtain ⟨f, hf⟩ := surjective_of_isComplexStandardIntertwining (B.size i) (hπ i).1
      (hA i) (hA₀ i) ⟨v, hv⟩
    exact ⟨f.val, f.2, (hQeq i f).trans (congrArg Subtype.val hf)⟩

/-- Closed-cone normalized holomorphy for arbitrary complex tempered blocks. -/
def ComplexTemperedClosedConeHolomorphy : Prop :=
  ∀ (a : ℂˣ) (N : ℕ) (B : BlockShape N) (π : Blocks ℂ B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
      IsNormalizedHolomorphicAt complexParameterSystem a σ π s

set_option maxHeartbeats 1300000 in
/-- The normalized holomorphy of the refined unitary characters descends to the actual
complex tempered blocks using the Banach extension quotients. -/
theorem complexTemperedClosedConeHolomorphy_of_banachExtension
    (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0}) : ComplexTemperedClosedConeHolomorphy := by
  intro a N B π hπ σ s hs
  choose ds hds ht using fun i => (hπ i).2
  let d (i : Fin B.length) (j : Fin (B.size i)) : ComplexCharacterData :=
    (ds i).get (Fin.cast (hds i).1.symm j)
  have hlist (i : Fin B.length) : List.ofFn (d i) = ds i :=
    (List.ofFn_congr (hds i).1 (ds i).get).symm.trans (List.ofFn_get _)
  have hpar (i : Fin B.length) : IsComplexLanglandsParameter (π i) (List.ofFn (d i)) :=
    (hlist i).symm ▸ hds i
  let δ := complexLeviFineBlocks B d
  let τ := singletonPermutation B σ
  let t := singletonParameter B s
  let y := complexLeviCharacter B d
  obtain ⟨Q⟩ := exists_complexLeviQuotientData hext π d (fun i => (hπ i).1) hpar
  have hδ (p : Fin N) : (δ p).IsIrreducibleAdmissible :=
    GLOneBlock.isIrreducibleAdmissible_complexCharacterBlock (y p)
  have hd (p : Fin N) : IsComplexLanglandsParameter (δ p) [y p] :=
    GLOneBlock.isComplexLanglandsParameter_complexCharacterBlock (y p)
  have hy (p : Fin N) : complexParameterSystem.IsDiscrete (y p) :=
    ht _ _ (List.get_mem _ _)
  have hP : IsNormalizedHolomorphicAt complexParameterSystem a τ δ t :=
    complexDiscreteSeriesClosedConeHolomorphy a N (singletons N) δ
      (fun p => ⟨hδ p, _, y p, hd p, hy p, rfl⟩) 1 τ t
      (fun ij hij => hs _ (mem_permutationInversions_of_singletonPermutation B σ hij))
  have hp : (permutedBlocks τ δ : Blocks ℂ (singletons N)) =
      complexLeviFineBlocks (permutedShape B σ) (fun i => d (σ⁻¹ i)) := by
    funext p
    exact congrArg GLOneBlock.complexCharacterBlock (complexLeviCharacter_perm B d σ p)
  have hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks τ δ : Blocks ℂ (singletons N)) (r := fun i => Q.order (σ⁻¹ i))
      (fun i => Q.words (σ⁻¹ i)) (fun i => Q.coeff (σ⁻¹ i)) (fun i => Q.measures (σ⁻¹ i)) := by
    rw [hp]
    exact (Q.permute σ).isLeviQuotient
  refine normalizedHolomorphicAt_of_leviQuotient complexParameterSystem a Q.isLeviQuotient hQ'
    (complexLeviFineCharacter B d) (complexLeviFineCharacter_apply B d) (complexLeviFineCharacter_mem B d)
    (fun p => complexLeviFineCharacter B d (τ⁻¹ p))
    (fun p => complexLeviFineCharacter_apply B d (τ⁻¹ p)) (fun p => complexLeviFineCharacter_mem B d (τ⁻¹ p))
    (complexLeviFineBlocks_hasLeviQuotientMajorants B d _ σ) (fun i => (hπ (σ⁻¹ i)).1.2)
    (complexPairEpsilon_differentiable a) ?_ hP
  intro ds' hds'
  have hd' : ds' = complexSingletonParameters B d := by
    funext p
    exact List.perm_singleton.mp (complexLanglandsParameter_perm (hδ p) (hds' p) (hd p))
  subst ds'
  refine ⟨fun i => List.ofFn (d i), hpar, ?_, fun u =>
    ⟨normalizingNumerator_complexSingletonParameters B σ d u,
      normalizingDenominator_complexSingletonParameters B σ d a u⟩⟩
  exact exists_normalizingNumerator_ne_zero
    (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h) σ _

end Langlands.NormalizedIntertwining.Archimedean
