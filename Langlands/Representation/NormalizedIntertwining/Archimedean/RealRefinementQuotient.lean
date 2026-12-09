import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteAdjacentInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardBlockModel
import Langlands.Representation.NormalizedIntertwining.Archimedean.StandardInductionBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesMapRealization
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonPrincipalSeries

/-!
# Real irreducible blocks as quotients of the principal series of their parameter characters

An irreducible admissible block of `GL_n(ℝ)` with Langlands parameter `ds` is a quotient of the
`K`-finite principal series of the ordered characters of `ds`. See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape

set_option backward.isDefEq.respectTransparency false

local instance realRefinementCompactMeasurable (n : ℕ) :
    MeasurableSpace (unitaryCompact ℝ n) := borel _
local instance realRefinementCompactBorel (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

/-- The concatenation of the character lists of the blocks of `ds` is the flattening of the
per-block lists. -/
theorem flat_realBlockCharacters (ds : List RealBlock) :
    RealLeviSlices.flat (fun i : Fin ds.length =>
        (realBlockCharacters (ds.get i)).map RealBlock.character) =
      (ds.flatMap realBlockCharacters).map RealBlock.character := by
  rw [RealLeviSlices.flat, List.map_flatMap]
  conv_rhs => rw [← List.ofFn_get ds]
  rw [List.flatMap, List.map_ofFn]
  rfl

/-- The position characters of the concatenated character list, at the coordinates of the
`i`th block of the standard shape, are those of the characters of the `i`th block. -/
theorem realPositionCharacter_parameterCharacters {n : ℕ} (ds : List RealBlock)
    (hr : realRank ds = n) (i : Fin ds.length) (a : Fin ((realStandardShape ds hr).size i)) :
    realPositionCharacter ((ds.flatMap realBlockCharacters).map RealBlock.character)
        ((realStandardShape ds hr).indexEquiv ⟨i, a⟩) =
      realPositionCharacter ((realBlockCharacters (ds.get i)).map RealBlock.character) a := by
  let L := fun i : Fin ds.length => (realBlockCharacters (ds.get i)).map RealBlock.character
  have hsz : RealLeviSlices.sz L = (realStandardShape ds hr).size := by
    funext j
    change realRank (L j) = (ds.get j).rank
    rw [realRank_map_character]
    exact length_realBlockCharacters (RealCartanBlockLayout.realRank_singleton _)
  have h := RealLeviSlices.realPositionCharacter_flat L i a (by rw [hsz]; exact a.2)
  rw [hsz] at h
  rw [← flat_realBlockCharacters, LeviTensor.val_indexEquiv]
  exact h

/-- The concatenated character list of `ds` has length the rank of `ds`. -/
theorem length_flatMap_realBlockCharacters {n : ℕ} (ds : List RealBlock) (hr : realRank ds = n) :
    (ds.flatMap realBlockCharacters).length = n := by
  let L := fun i : Fin ds.length => (realBlockCharacters (ds.get i)).map RealBlock.character
  have hsz : RealLeviSlices.sz L = (realStandardShape ds hr).size := by
    funext j
    change realRank (L j) = (ds.get j).rank
    rw [realRank_map_character]
    exact length_realBlockCharacters (RealCartanBlockLayout.realRank_singleton _)
  rw [← realRank_map_character, ← flat_realBlockCharacters, RealLeviSlices.realRank_flat]
  change ∑ i, RealLeviSlices.sz L i = n
  rw [hsz]
  exact (realStandardShape ds hr).sum_eq

/-- The characters of the blocks of the standard shape of `ds`: on the `i`th block, the
position characters of the ordered characters of the `i`th entry of `ds`. -/
def realParameterLeviCharacters {n : ℕ} (ds : List RealBlock) (hr : realRank ds = n) :
    RealLeviCharacters (realStandardShape ds hr) :=
  ⟨fun i => realPositionCharacter ((realBlockCharacters (ds.get i)).map RealBlock.character),
   fun _ => realPositionCharacter_map_character_isCharacter _⟩

/-- At zero twist, the singleton characters of the refinement give the position characters of
the concatenated character list. -/
theorem singletonTwistedCharacter_parameterCharacters {n : ℕ} (ds : List RealBlock)
    (hr : realRank ds = n) :
    singletonTwistedCharacter (realParameterLeviCharacters ds hr).fineCharacter 0 =
      realPositionCharacter ((ds.flatMap realBlockCharacters).map RealBlock.character) := by
  funext k a
  by_cases hk : k < n
  · rw [singletonTwistedCharacter, dite_eq_left hk]
    obtain ⟨⟨i, b⟩, he⟩ := (realStandardShape ds hr).indexEquiv.surjective ⟨k, hk⟩
    have hv := congrArg Fin.val he
    subst hv
    have hp : (⟨_, hk⟩ : Fin n) = (realStandardShape ds hr).index i b := Fin.ext rfl
    simp only [singletonCoordinateWeight, Pi.zero_apply, add_zero, Complex.cpow_zero, one_mul]
    rw [hp, RealLeviCharacters.fineCharacter_index_apply,
      realPositionCharacter_parameterCharacters]
    rfl
  · rw [singletonTwistedCharacter, dite_eq_right hk]
    refine (RealCharacterCrossing.realPositionCharacter_map_character_of_le _ k ?_ a).symm
    rw [length_flatMap_realBlockCharacters ds hr]
    omega

/-- A list of real blocks is the list of its entries twisted by zero. -/
theorem realTwistedList_get_zero (ds : List RealBlock) :
    LeviTensor.realTwistedList ds.get 0 = ds := by
  refine Eq.trans ?_ (List.ofFn_get ds)
  apply congrArg (List.ofFn (n := ds.length))
  funext i
  cases ds.get i with
  | character d =>
    simp [RealComplexTwist.realBlockComplexTwist, RealCharacterCrossing.charData_eta]
  | induced d =>
    simp [RealComplexTwist.realBlockComplexTwist, characterOfParams_eta]

/-- **Real parameter quotient.** An irreducible admissible block of `GL_n(ℝ)` with Langlands
parameter `ds` receives a surjective map of `(𝔤, K)`-modules from the `K`-finite principal
series of the concatenated ordered characters of the entries of `ds`. -/
theorem exists_realParameterCharacterSurjection {n : ℕ} {π : Block ℝ n}
    (hπ : π.IsIrreducibleAdmissible) {ds : List RealBlock} (hds : IsRealLanglandsParameter π ds) :
    ∃ A : kFiniteFunctions (principalSeries ℝ n
        (realPositionCharacter ((ds.flatMap realBlockCharacters).map RealBlock.character)))
        (unitaryCompact ℝ n) →ₗ[ℂ] π.KFinite,
      Function.Surjective A ∧
      (∀ k w, A (principalSeriesRep ℝ n
          (realPositionCharacter ((ds.flatMap realBlockCharacters).map RealBlock.character)) k w) =
        π.gkRep k (A w)) ∧
      ∀ (X : Matrix (Fin n) (Fin n) ℝ) w,
        A (principalSeriesLie ℝ n
          (realPositionCharacter ((ds.flatMap realBlockCharacters).map RealBlock.character))
          (1 ⊗ₜ X) w) = π.gkLie (1 ⊗ₜ X) (A w) := by
  obtain ⟨hr, -, hw, T, hT0, hT⟩ := hds
  set χf := realPositionCharacter ((ds.flatMap realBlockCharacters).map RealBlock.character)
    with hχf
  let C := realStandardShape ds hr
  let δ : Blocks ℝ C := realStandardFactors ds hr
  have hδ (i : Fin C.length) := realStandardFactor_parameter (ds.get i)
    (fun d hd => hw d ((List.mem_singleton.mp hd).symm ▸ List.get_mem ds i))
  choose r W c ν hν hW hmaps hsurj using fun i : Fin C.length =>
    real_singleParameter_distributionQuotient (hδ i).1 (hδ i).2
  let χ := realParameterLeviCharacters ds hr
  let Q : RealLeviDistributions C := ⟨r, W, c, ν, hν, hW⟩
  have hQ : IsLeviQuotient C δ χ.fineBlocks Q.words Q.coeff Q.measures :=
    Q.isLeviQuotient χ δ (fun i w => hmaps i w.val w.2) (fun i v => by
      obtain ⟨f, hf, he⟩ := hsurj i v.val v.2
      exact ⟨⟨f, hf⟩, he⟩)
  have hPS : inducedKFinite χ.fineBlocks (singletonParameter C 0) =
      kFiniteFunctions (principalSeries ℝ n χf) (unitaryCompact ℝ n) := by
    rw [singletonParameter_zero, inducedKFinite_singletons_eq_principalSeries χ.fineCharacter
      χ.fineCharacter_apply χ.fineCharacter_mem, singletonTwistedCharacter_parameterCharacters]
  have hstd : inducedKFinite δ 0 =
      kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) := by
    have h := inducedKFinite_realStandardSingletonBlocks (B := C) ds.get (fun _ => rfl) 0
    rw [realTwistedList_get_zero] at h
    exact h
  let Φ : kFiniteFunctions (principalSeries ℝ n χf) (unitaryCompact ℝ n) →ₗ[ℂ]
      kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n) :=
    (LinearEquiv.ofEq _ _ hstd).toLinearMap ∘ₗ hQ.toLinearMap 0 _ rfl ∘ₗ
      (LinearEquiv.ofEq _ _ hPS.symm).toLinearMap
  have hΦ (w : kFiniteFunctions (principalSeries ℝ n χf) (unitaryCompact ℝ n)) :
      ((Φ w : kFiniteFunctions (realStandardModule n ds) (unitaryCompact ℝ n)) :
        Langlands.GeneralLinear n ℝ → ℂ) =
      leviDistributionTransform C Q.words Q.coeff Q.measures w := rfl
  have hΦK (k : Matrix.unitaryGroup (Fin n) ℝ)
      (w : kFiniteFunctions (principalSeries ℝ n χf) (unitaryCompact ℝ n)) :
      Φ (principalSeriesRep ℝ n χf k w) = realStandardRep n ds k (Φ w) := by
    apply Subtype.ext
    rw [hΦ, realStandardRep_apply_coe, hΦ]
    exact leviDistributionTransform_rightTranslation _ _ _ _ _ _
  have hΦX (X : Matrix (Fin n) (Fin n) ℝ)
      (w : kFiniteFunctions (principalSeries ℝ n χf) (unitaryCompact ℝ n)) :
      Φ (principalSeriesLie ℝ n χf (1 ⊗ₜ X) w) = realStandardLie n ds (1 ⊗ₜ X) (Φ w) := by
    apply Subtype.ext
    rw [hΦ, principalSeriesLie, kFiniteLie_one_tmul_apply_coe, realStandardLie,
      kFiniteLie_one_tmul_apply_coe, hΦ]
    exact (hQ.rightDerivative 0 w.val (by rw [hPS]; exact w.2) X).symm
  refine ⟨T ∘ₗ Φ, (hT.surjective hπ.1 hT0).comp ?_, fun k w => ?_, fun X w => ?_⟩
  · exact (LinearEquiv.ofEq _ _ hstd).surjective.comp ((hQ.toLinearMap_surjective 0 _ rfl).comp
      (LinearEquiv.ofEq _ _ hPS.symm).surjective)
  · rw [LinearMap.comp_apply, hΦK, hT.map_realStandardRep]
    rfl
  · rw [LinearMap.comp_apply, hΦX, hT.map_realStandardLie]
    rfl

/-- Blocks with real Langlands parameters `dss` are common Levi quotients of the principal series
of the concatenated ordered characters of the entries of their parameters. -/
theorem exists_realParameterLeviQuotient {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) {dss : Fin B.length → List RealBlock}
    (hd : IsBlockParameters realParameterSystem π dss) :
    ∃ (χ : RealLeviCharacters B) (D : RealLeviDistributions B),
      (∀ i, χ.character i =
        realPositionCharacter (((dss i).flatMap realBlockCharacters).map RealBlock.character)) ∧
      IsCommonRealLeviQuotient χ D D (π := π) (δ := π)
        (fun i => LinearEquiv.refl ℂ (π i).KFinite) := by
  choose A hA hAK hAX using fun i => exists_realParameterCharacterSurjection (hπ i) (hd i)
  let χ : RealLeviCharacters B :=
    ⟨fun i => realPositionCharacter (((dss i).flatMap realBlockCharacters).map RealBlock.character),
     fun _ => realPositionCharacter_map_character_isCharacter _⟩
  have hR (i : Fin B.length) := hasPrincipalSeriesDistributionRealization_of_intertwines (π i)
    (hπ i) (realCharacterList_banachExtension _
      (length_flatMap_realBlockCharacters (dss i) (hd i).1)) (A i) (hAK i) (hAX i)
  choose r W c ν hν hW hQeq using hR
  let D : RealLeviDistributions B := ⟨r, W, c, ν, hν, hW⟩
  have hmem (i : Fin B.length) (w : RealLeviDistributions.BlockPrincipalSeries χ i) :
      D.onBlock i w.val ∈ (π i).KFinite := by
    change distributionTransform ℝ (W i) (c i) (ν i) w.val ∈ _
    rw [hQeq i w]
    exact (A i w).2
  refine ⟨χ, D, fun _ => rfl, hmem, fun i v => ?_, fun _ _ => rfl⟩
  obtain ⟨w, hw⟩ := hA i v
  exact ⟨w, (hQeq i w).trans (congrArg Subtype.val hw)⟩

end Langlands.NormalizedIntertwining.Archimedean
