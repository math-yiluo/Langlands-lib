import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexCharacterAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle

/-!
# The normalized cocycle on complex singleton character blocks

Over `ℂ`, the cleared normalized cocycle holds for length-additive pairs of permutations of
arbitrary irreducible admissible blocks, and for all pairs of permutations of tuples of
irreducible admissible blocks of `GL_1(ℂ)`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean BlockShape Set

open private clearedComposition_of_values_on_open regularLocus_permuted openDense_den openDense_inter
  from Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle
open private normalizingNumerator_eq_of_perm
  from Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedLengthAdditiveHolomorphy

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "PS" => complexParameterSystem

/-- The cleared normalized cocycle over `ℂ` for a length-additive pair of permutations of
arbitrary irreducible admissible blocks. -/
theorem complexNormalizedCocycleAt_of_lengthAdditive {n : ℕ} {B : BlockShape n}
    {π : Blocks ℂ B} (hπ : ∀ l, (π l).IsIrreducibleAdmissible) (a : ℂˣ)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ) :
    NormalizedCocycleAt PS a σ τ π := by
  intro P Q R hP hQ hR
  obtain ⟨ds, U, hds, hU, hRU⟩ := hR
  have hR : IsNormalizedPresentation PS a (τ * σ) π R := ⟨ds, U, hds, hU, hRU⟩
  have hpar (l : Fin B.length) {xs ys : List ComplexCharacterData}
      (hx : IsComplexLanglandsParameter (π l) xs) (hy : IsComplexLanglandsParameter (π l) ys) :
      xs.Perm ys :=
    complexLanglandsParameter_perm (hπ l) hx hy
  let α := normalizingNumerator PS (τ * σ) ds
  have hα : ∃ t, α t ≠ 0 :=
    exists_normalizingNumerator_ne_zero (S := PS)
      (fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h) (τ * σ) ds
  have hA : IsOpen {t | α t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable (τ * σ) ds).continuous continuous_const
  have hO := openDense_inter (openDense_inter (openDense_den P)
    (regularLocus_permuted Q.den_differentiable Q.den_ne_zero σ)) (openDense_den R)
  let hadm := fun l => (hπ (σ⁻¹ l)).2
  refine clearedComposition_of_values_on_open P Q R hadm (hA.inter hO.1)
    (hO.2.inter_open_nonempty _ hA hα) ?_
  rintro t ⟨ht, ⟨hPt, hQt⟩, hRt⟩
  have hn : α t ≠ 0 := ht
  let T := P.compPermuted Q (fun l => (hπ (σ⁻¹ l)).2) hPt hQt
  have hT : IsNormalizedPresentation PS a (τ * σ) π T :=
    isNormalizedPresentation_compPermuted_of_lengthAdditive hlen hπ hpar
      (fun hx hy => complexPairLFactor_perm hx hy)
      (fun hx hy z => complexPairEpsilon_perm hx hy a _ _ z) ⟨U, hU⟩ hP hQ hPt hQt
  have hTval : IsNormalizedValue PS a (τ * σ) π t (T.value t) :=
    ⟨T, hT, mul_ne_zero hPt hQt, rfl⟩
  have hRval : IsNormalizedValue PS a (τ * σ) π t (R.value t) := ⟨R, hR, hRt, rfl⟩
  have hn' (es : Fin B.length → List ComplexCharacterData) (hes : IsBlockParameters PS π es) :
      normalizingNumerator PS (τ * σ) es t ≠ 0 := by
    rw [normalizingNumerator_eq_of_perm (τ * σ) (fun hx hy => complexPairLFactor_perm hx hy)
      (fun l => hpar l (hes l) (hds l)) t]
    exact hn
  have hval := normalizedValue_eq_of_normalizingNumerator_ne_zero hpar
    (fun hx hy => complexPairLFactor_perm hx hy)
    (fun hx hy z => complexPairEpsilon_perm hx hy a _ _ z)
    (complexPairEpsilon_differentiable a) hn' hTval hRval
  refine ⟨hPt, hQt, hRt, ?_⟩
  exact congrArg Subtype.val
    ((P.compPermuted_value Q (fun l => (hπ (σ⁻¹ l)).2) hPt hQt t).symm.trans hval)

/-- The complex parameter system in which every character counts as discrete: its
discrete-series blocks are exactly the irreducible admissible blocks of `GL_1(ℂ)`, and its
normalized presentations are those of `complexParameterSystem`. -/
private def characterSystem : ParameterSystem ℂ :=
  { complexParameterSystem with IsDiscrete := fun _ => True }

private theorem characterSystem_presentation :
    DiscreteSeriesNormalizedPresentationExistenceFor ℂ characterSystem := by
  intro a n B π hπ σ
  exact exists_complexNormalizedPresentation unnormalizedPresentationExistence.2 a
    (fun i => (hπ i).1) σ

private theorem characterSystem_lengthAdditive :
    LengthAdditiveDiscreteSeriesCocycleFor ℂ characterSystem := by
  intro a n B π hπ σ τ hlen P Q R hP hQ hR
  exact complexNormalizedCocycleAt_of_lengthAdditive (fun i => (hπ i).1) a hlen P Q R hP hQ hR

private theorem characterSystem_adjacentInverse :
    DiscreteSeriesAdjacentInverseFor ℂ characterSystem := by
  intro a N B π hπ
  choose r x hx _ _ using fun i => (hπ i).2
  have hB : B = singletons N := eq_singletons_of_size_one fun i =>
    (show IsComplexLanglandsParameter (π i) [x i] from hx i).1.symm
  subst B
  intro i j hij
  have hjlt : j.val < N := j.isLt
  have hp : i.val + 2 ≤ N := by omega
  have hi : ComplexBlock.pos i.val hp 0 = i := by
    apply Fin.ext
    simp [ComplexBlock.pos_val]
  have hj : ComplexBlock.pos i.val hp 1 = j := by
    apply Fin.ext
    simpa [ComplexBlock.pos_val] using hij
  have h := ComplexAdjacent.complexCharacterAdjacentInverse_singletons i.val hp a π
    (fun l => (hπ l).1)
  rw [hi, hj] at h
  exact h

/-- The normalized cocycle for tuples of irreducible admissible blocks of `GL_1(ℂ)`. -/
def ComplexSingletonNormalizedCocycleStatement : Prop :=
  ∀ (a : ℂˣ) (n : ℕ) (π : Blocks ℂ (singletons n)),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    ∀ (σ τ : Equiv.Perm (Fin n)), NormalizedCocycleAt (B := singletons n) PS a σ τ π

/-- The normalized cocycle holds for all pairs of permutations of tuples of irreducible
admissible blocks of `GL_1(ℂ)`. -/
theorem complexSingletonNormalizedCocycle : ComplexSingletonNormalizedCocycleStatement := by
  intro a n π hπ σ τ
  refine discreteSeriesNormalizedCocycle_of_adjacentInverse characterSystem_presentation
    characterSystem_lengthAdditive characterSystem_adjacentInverse a n (singletons n) π ?_ σ τ
  obtain ⟨ds, hds⟩ := exists_complexBlockParameters hπ
  intro i
  refine ⟨hπ i, ?_⟩
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (hds i).1
  exact ⟨_, x, hx ▸ hds i, trivial, rfl⟩

end Langlands.NormalizedIntertwining.Archimedean
