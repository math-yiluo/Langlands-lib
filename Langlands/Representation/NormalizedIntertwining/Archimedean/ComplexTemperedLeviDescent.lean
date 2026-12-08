import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexLeviCharacterModels
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtensionStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesMapRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotientProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformInjectivity
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonEqualInversions
import Langlands.Representation.Archimedean.ComplexPairLFactorRegularityProof
import Langlands.Representation.Archimedean.ComplexTemperedStandardIrreducibleProof

/-!
# Complex tempered holomorphy by distributional descent

Given Banach extension for complex minimal principal series, the maps from Langlands
parameters to actual inducing blocks are distribution quotients. The quotient data
before and after permutation give normalized holomorphy on the closed inversion cone
and injectivity when every real inversion difference vanishes.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.Geometric Langlands.LocalFactor.Archimedean
open BlockShape

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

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

private theorem complexPositionCharacter_ofFn (i : Fin B.length) (j : Fin (B.size i)) :
    complexPositionCharacter (List.ofFn (d i)) j = fun z => ((d i j).character z : ℂ) := by
  rw [ComplexPermutation.complexPositionCharacter_eq_get _ _
    (by rw [List.length_ofFn]; exact j.2)]
  simp only [List.get_eq_getElem, List.getElem_ofFn, Fin.eta]

/-- Induction of the blockwise distribution quotients to the ambient group. -/
theorem isLeviQuotient : IsLeviQuotient B π (complexLeviFineBlocks B d) Q.words Q.coeff Q.measures := by
  let χ (i : Fin B.length) := complexPositionCharacter (List.ofFn (d i))
  have hspan (p : Fin N) : (complexLeviFineBlocks B d p).space = Submodule.span ℂ
      {fun g : Langlands.GeneralLinear 1 ℂ => χ (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2
        (Matrix.GeneralLinearGroup.det g)} := by
    rw [show χ _ _ = _ from complexPositionCharacter_ofFn _ _]
    rfl
  have h := inducedDistributionQuotient.2 N B π χ Q.order Q.words Q.coeff Q.measures
    (complexLeviFineBlocks B d) (fun i p => complexPositionCharacter_spec _ p)
    Q.finite Q.skew Q.mapsTo Q.surjOn hspan
  exact ⟨Q.finite, Q.skew, fun s f hf => ((h s).1 f hf).1, fun s f hf => ((h s).1 f hf).2,
    fun s => (h s).2⟩

/-- The complex Levi quotient is injective when all the realized block distributions are
injective on the block standard modules. -/
theorem toLinearMap_injective
    (hQ : HasInjectiveLeviDistributions (fun i => complexPositionCharacter (List.ofFn (d i)))
      Q.words Q.coeff Q.measures)
    (s : Fin B.length → ℂ) (u : Fin N → ℂ) (hu : u = singletonParameter B s) :
    Function.Injective (Q.isLeviQuotient.toLinearMap s u hu) := by
  apply Q.isLeviQuotient.toLinearMap_injective_of_distributions (complexLeviFineCharacter B d)
    _ (complexLeviFineCharacter_apply B d) _ hQ
  intro i j x
  rw [complexPositionCharacter_ofFn]
  have hij : B.indexEquiv.symm (B.index i j) = ⟨i, j⟩ :=
    B.indexEquiv.symm_apply_apply ⟨i, j⟩
  have hpos : complexLeviCharacter B d (B.index i j) = d i j :=
    congrArg (fun w : Σ l, Fin (B.size l) => d w.1 w.2) hij
  simp [complexLeviFineCharacter, hpos, GeneralLinear.scalar,
    Matrix.GeneralLinearGroup.det_scalar]

end ComplexLeviQuotientData

/-- Banach extension realizes the nonzero Langlands quotient maps as the distributions
needed for Levi descent. Their kernels are trivial on the irreducible source standard modules. -/
theorem exists_complexLeviQuotientData_with_injective_distributions
    (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0})
    (π : Blocks ℂ B) (d : ∀ i, Fin (B.size i) → ComplexCharacterData)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hpar : IsBlockParameters complexParameterSystem π (fun i => List.ofFn (d i))) :
    ∃ Q : ComplexLeviQuotientData π d, ∀ i,
      IsIrreducibleGKModule (complexStandardRep (B.size i) (List.ofFn (d i)))
        (complexStandardLie (B.size i) (List.ofFn (d i))) →
      ∀ w ∈ kFiniteFunctions (complexStandardModule (B.size i) (List.ofFn (d i)))
        (unitaryCompact ℂ (B.size i)),
        distributionTransform ℂ (Q.words i) (Q.coeff i) (Q.measures i) w = 0 → w = 0 := by
  choose A hA₀ hA using fun i => (hpar i).2.2
  have hD (i : Fin B.length) := hasPrincipalSeriesDistributionRealization_of_intertwines (π i) (hπ i)
    (hext (B.size i) (List.ofFn (d i)) List.length_ofFn) (A i) (hA i).map_complexStandardRep
    (fun X => (hA i).map_complexStandardLie (1 ⊗ₜ X))
  choose r D c ν hν hW hQeq using hD
  refine ⟨⟨r, D, c, ν, hν, hW, ?_, ?_⟩, ?_⟩
  · intro i w hw
    exact (hQeq i ⟨w, hw⟩).symm ▸ (A i ⟨w, hw⟩).2
  · intro i v hv
    obtain ⟨f, hf⟩ := surjective_of_isComplexStandardIntertwining (B.size i) (hπ i).1
      (hA i) (hA₀ i) ⟨v, hv⟩
    exact ⟨f.val, f.2, (hQeq i f).trans (congrArg Subtype.val hf)⟩
  · intro i hi w hw hz
    have hinj := Langlands.Archimedean.injective_of_isIrreducibleGKModule hi (hA i) (hA₀ i)
    have hzero : A i ⟨w, hw⟩ = A i 0 := by
      rw [map_zero]
      exact Subtype.ext ((hQeq i ⟨w, hw⟩).symm.trans hz)
    exact congrArg Subtype.val (hinj hzero)

/-- Banach extension realizes the Langlands quotient maps by block distributions. -/
theorem exists_complexLeviQuotientData (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0})
    (π : Blocks ℂ B) (d : ∀ i, Fin (B.size i) → ComplexCharacterData)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hpar : IsBlockParameters complexParameterSystem π (fun i => List.ofFn (d i))) :
    Nonempty (ComplexLeviQuotientData π d) := by
  obtain ⟨Q, _⟩ := exists_complexLeviQuotientData_with_injective_distributions hext π d hπ hpar
  exact ⟨Q⟩

/-- Closed-cone normalized holomorphy for arbitrary complex tempered blocks. -/
def ComplexTemperedClosedConeHolomorphy : Prop :=
  ∀ (a : ℂˣ) (N : ℕ) (B : BlockShape N) (π : Blocks ℂ B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
      IsNormalizedHolomorphicAt complexParameterSystem a σ π s

set_option maxHeartbeats 2000000 in
private theorem complexTemperedRegularPresentation
    (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0})
    (a : ℂˣ) (π : Blocks ℂ B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π i))
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (hs : ∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) :
    ∃ R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation complexParameterSystem a σ π R ∧ R.IsRegularAt s ∧
      ((∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
        Function.Injective (R.value s).val) := by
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
  obtain ⟨Q, hQinj⟩ := exists_complexLeviQuotientData_with_injective_distributions hext π d
    (fun i => (hπ i).1) hpar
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
  have hfact (ds' : Fin N → List ComplexCharacterData) (hds' : IsBlockParameters complexParameterSystem δ ds') :
      ∃ dss, IsBlockParameters complexParameterSystem π dss ∧
        (∃ u, normalizingNumerator complexParameterSystem σ dss u ≠ 0) ∧
        ∀ u, normalizingNumerator complexParameterSystem τ ds' (singletonParameter B u) =
            normalizingNumerator complexParameterSystem σ dss u ∧
          normalizingDenominator complexParameterSystem τ ds' a (singletonParameter B u) =
            normalizingDenominator complexParameterSystem σ dss a u := by
    have hd' : ds' = complexSingletonParameters B d := by
      funext p
      exact List.perm_singleton.mp (complexLanglandsParameter_perm (hδ p) (hds' p) (hd p))
    subst ds'
    refine ⟨fun i => List.ofFn (d i), hpar, ?_, fun u =>
      ⟨normalizingNumerator_complexSingletonParameters B σ d u,
        normalizingDenominator_complexSingletonParameters B σ d a u⟩⟩
    exact exists_normalizingNumerator_ne_zero
      (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h) σ _
  obtain ⟨P, hP, hPs⟩ := hP
  obtain ⟨R, hR, hden, hcomm⟩ := exists_normalizedPresentation_of_leviQuotient
    complexParameterSystem a Q.isLeviQuotient hQ'
    (complexLeviFineCharacter B d) (complexLeviFineCharacter_apply B d) (complexLeviFineCharacter_mem B d)
    (fun p => complexLeviFineCharacter B d (τ⁻¹ p))
    (fun p => complexLeviFineCharacter_apply B d (τ⁻¹ p)) (fun p => complexLeviFineCharacter_mem B d (τ⁻¹ p))
    (complexLeviFineBlocks_hasLeviQuotientMajorants B d _ σ) (fun i => (hπ (σ⁻¹ i)).1.2)
    (complexPairEpsilon_differentiable a) hfact P hP hPs
  have hRs : R.IsRegularAt s := by rwa [MeromorphicFamily.IsRegularAt, congrFun hden s]
  refine ⟨R, hR, hRs, fun hs₀ => ?_⟩
  have hirr (i : Fin B.length) :
      IsIrreducibleGKModule (complexStandardRep (B.size i) (List.ofFn (d i)))
        (complexStandardLie (B.size i) (List.ofFn (d i))) := by
    apply complexTemperedStandardIrreducible _ _ List.length_ofFn
    intro x hx y hy
    rw [hlist i] at hx hy
    exact (ht i x hx).trans (ht i y hy).symm
  let t' := permutedParameter τ t
  let s' := permutedParameter σ s
  have hs' : t' = singletonParameter (permutedShape B σ) s' :=
    permutedParameter_singletonParameter B σ s
  have htarget : Function.Injective (hQ'.toLinearMap s' t' hs') := by
    have hblock : HasInjectiveLeviDistributions (B := permutedShape B σ)
        (fun i => complexPositionCharacter (List.ofFn (d (σ⁻¹ i))))
        (Q.permute σ).words (Q.permute σ).coeff (Q.permute σ).measures :=
      fun i => hQinj (σ⁻¹ i) (hirr (σ⁻¹ i))
    clear hcomm
    revert hQ'
    rw [hp]
    intro hQ'
    exact (Q.permute σ).toLinearMap_injective hblock s' t' hs'
  have hδt (p : Fin N) : (δ p).IsIrreducibleAdmissible ∧
      IsTemperedBlock complexParameterSystem (δ p) :=
    ⟨hδ p, [y p], hd p, fun x hx => (List.mem_singleton.mp hx).symm ▸ hy p⟩
  have hfine : Function.Injective (P.value t).val :=
    complexSingletonEqualInversionsInjectivity a N δ hδt 1 τ t
      (fun ij hij => hs₀ _ (mem_permutationInversions_of_singletonPermutation B σ hij))
      (P.value t) ⟨P, hP, hPs, rfl⟩
  intro v w hvw
  obtain ⟨fv, rfl⟩ := Q.isLeviQuotient.toLinearMap_surjective s t rfl v
  obtain ⟨fw, rfl⟩ := Q.isLeviQuotient.toLinearMap_surjective s t rfl w
  exact congrArg (Q.isLeviQuotient.toLinearMap s t rfl)
    (hfine (htarget ((hcomm fv).symm.trans (hvw.trans (hcomm fw)))))

/-- The regular presentations for the singleton refinements give coarse normalized holomorphy
on the closed inversion cone. -/
theorem complexTemperedClosedConeHolomorphy_of_banachExtension
    (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0}) : ComplexTemperedClosedConeHolomorphy := by
  intro a N B π hπ σ s hs
  obtain ⟨R, hR, hRs, _⟩ := complexTemperedRegularPresentation hext a π hπ σ s hs
  exact ⟨R, hR, hRs⟩

/-- At zero real inversion differences, complex tempered blocks have an injective regular
normalized exchange value. -/
def ComplexTemperedHasInjectiveValueOnEqualInversions : Prop :=
  ∀ (a : ℂˣ) (N : ℕ) (B : BlockShape N) (π : Blocks ℂ B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
      HasInjectiveNormalizedValue complexParameterSystem a σ π s

/-- At zero real inversion differences the injective refined value descends through a
surjective source Levi map and an injective target Levi map. -/
theorem complexTemperedHasInjectiveValueOnEqualInversions_of_banachExtension
    (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0}) :
    ComplexTemperedHasInjectiveValueOnEqualInversions := by
  intro a N B π hπ σ s hs
  obtain ⟨R, hR, hRs, hinj⟩ := complexTemperedRegularPresentation hext a π hπ σ s
    (fun ij hij => (hs ij hij).ge)
  exact ⟨R.value s, ⟨R, hR, hRs, rfl⟩, hinj hs⟩

/-- Uniqueness of regular values extends the injectivity result to every presentation
at the same point. -/
theorem complexTemperedInjectivityOnEqualInversions_of_banachExtension
    (hext : ComplexPrincipalSeriesBanachExtensionStatement.{0}) :
    TemperedInjectivityOnEqualInversions complexParameterSystem := by
  intro a N B π hπ σ s hs A hA
  obtain ⟨D, hD, hinj⟩ := complexTemperedHasInjectiveValueOnEqualInversions_of_banachExtension
    hext a N B π hπ σ s hs
  suffices A = D from this ▸ hinj
  refine normalizedValue_eq_of_normalizingNumerator_ne_zero
    (fun i => complexLanglandsParameter_perm (hπ i).1)
    (fun hx hy => complexPairLFactor_perm hx hy)
    (fun hx hy z => complexPairEpsilon_perm hx hy a _ _ z)
    (complexPairEpsilon_differentiable a) ?_ hA hD
  intro ds hds
  have ht := complexBlockParameters_tempered (fun i => (hπ i).1) (fun i => (hπ i).2) hds
  exact (complexNormalizingFactors_ne_zero_of_tempered σ ds s ht.2).1
    (fun ij hij => (hs ij hij).ge)

end Langlands.NormalizedIntertwining.Archimedean
