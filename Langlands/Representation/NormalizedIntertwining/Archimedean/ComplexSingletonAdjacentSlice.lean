import Langlands.Representation.Archimedean.ComplexBlockRestriction
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonEqualExponents

/-! # Rank-two restriction for complex adjacent singleton operators -/

noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open ComplexExponentDeformation (shiftCharacter)

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

namespace ComplexSingletonSlice

variable {n : ℕ} {i j : Fin n} {π : Blocks ℂ (singletons n)}

private def pairBlocks (π : Blocks ℂ (singletons n)) (i j : Fin n) : Blocks ℂ (singletons 2) :=
  ![π i, π j]

private def pairParameter (i j : Fin n) (t : Fin n → ℂ) : Fin 2 → ℂ :=
  ![t i + ComplexBlock.shift n i.val, t j + ComplexBlock.shift n i.val]

private theorem pairParameter_sub (t : Fin n → ℂ) :
    pairParameter i j t 0 - pairParameter i j t 1 = t i - t j := by
  change (t i + _) - (t j + _) = _
  ring

private theorem pairParameter_differentiable (i j : Fin n) :
    Differentiable ℂ (pairParameter i j) := by
  rw [differentiable_pi]
  intro l
  fin_cases l
  · exact (differentiable_apply i).add_const _
  · exact (differentiable_apply j).add_const _

private theorem pair_character (d : Fin n → ComplexCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (complexSingletonChar d k g : ℂ) * v.val 1) :
    ∀ l (v : (pairBlocks π i j l).KFinite) g,
      v.val g = (complexSingletonChar ![d i, d j] l g : ℂ) * v.val 1 := by
  intro l
  fin_cases l
  · exact hχ i
  · exact hχ j

private theorem pair_character_mem (d : Fin n → ComplexCharacterData)
    (hχmem : ∀ k, (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space) :
    ∀ l, (fun g => (complexSingletonChar ![d i, d j] l g : ℂ)) ∈ (pairBlocks π i j l).space := by
  intro l
  fin_cases l
  · exact hχmem i
  · exact hχmem j

private def pairSlice (hij : j.val = i.val + 1) (d : Fin n → ComplexCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (complexSingletonChar d k g : ℂ) * v.val 1)
    (hχmem : ∀ k, (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space)
    (t : Fin n → ℂ) (k : unitaryCompact ℂ n) (f : inducedKFinite π t) :
    inducedKFinite (pairBlocks π i j) (pairParameter i j t) := by
  let hp : i.val + 2 ≤ n := by omega
  let ds := complexSingletonStandardParameters d t
  let pre := ds.take i.val
  let post := ds.drop (j.val + 1)
  let x := shiftCharacter (d i) (t i)
  let y := shiftCharacter (d j) (t j)
  have hlen : ds.length = n := by simp [ds, complexSingletonStandardParameters]
  have hpre : pre.length = i.val := by simp [pre, hlen]
  have hsplit : ds = pre ++ x :: y :: post := by
    have hi' : i.val < ds.length := by simpa only [hlen] using i.isLt
    have hj' : i.val + 1 < ds.length := by simpa only [hlen, ← hij] using j.isLt
    calc
      ds = pre ++ ds.drop i.val := (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hj']
        simp [ds, complexSingletonStandardParameters, x, y, post, ← hij]
  let fk : Langlands.GeneralLinear n ℂ → ℂ := fun g => f.val (g * k.val)
  have hf : f.val ∈ ComplexBlock.KFs n ds := by
    change f.val ∈ kFiniteFunctions (complexStandardModule n (complexSingletonStandardParameters d t))
      (unitaryCompact ℂ n)
    rw [← inducedKFinite_complexSingletons_eq_standard d hχ hχmem t]
    exact f.property
  have hfk : fk ∈ ComplexBlock.KFs n (pre ++ x :: y :: post) := by
    rw [← hsplit]
    exact rightTranslation_mem_kFiniteFunctions_complexStandardModule n ds hf k.2
  refine ⟨fun g => f.val (ComplexBlock.block i.val hp g * k.val), ?_⟩
  rw [inducedKFinite_complexSingletons_eq_standard ![d i, d j]
    (pair_character d hχ) (pair_character_mem d hχmem)]
  have hshift (e : ComplexCharacterData) (z c : ℂ) :
      ComplexBlock.twist c (shiftCharacter e z) = shiftCharacter e (z + c) := by
    simp only [shiftCharacter, ComplexBlock.twist,
      characterOfParams_weight, characterOfParams_exponent, add_assoc]
  have hparams : complexSingletonStandardParameters ![d i, d j] (pairParameter i j t) =
      [ComplexBlock.twist (ComplexBlock.shift n i.val) x,
        ComplexBlock.twist (ComplexBlock.shift n i.val) y] := by
    rw [hshift, hshift]
    rfl
  rw [hparams]
  exact (ComplexBlock.res i.val hp pre post x y hpre ⟨fk, hfk⟩).property

private theorem compactRestriction_eval {N : ℕ} {B : BlockShape N} {ρ : Blocks ℂ B}
    {t : Fin B.length → ℂ} (f : inducedKFinite ρ t) (k : unitaryCompact ℂ N) :
    compactRestriction f k 1 = f.val k.val := by
  change slice B t f.val k.val 1 = _
  rw [slice, PrincipalSeries.inducingCharacter_one, inv_one, one_mul, map_one, one_mul]

private theorem compactRestriction_eq_of_compact_eval {N : ℕ} {B : BlockShape N}
    {ρ : Blocks ℂ B} (χ : ∀ l, Langlands.GeneralLinear (B.size l) ℂ →* ℂˣ)
    (hχ : ∀ l (v : (ρ l).KFinite) g, v.val g = (χ l g : ℂ) * v.val 1)
    {s t : Fin B.length → ℂ} {f : inducedKFinite ρ s} {g : inducedKFinite ρ t}
    (h : ∀ k : unitaryCompact ℂ N, f.val k.val = g.val k.val) :
    compactRestriction f = compactRestriction g := by
  funext k m
  change (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding ℂ m * k.val) =
    (inducingCharacter B t m)⁻¹ * g.val (B.leviEmbedding ℂ m * k.val)
  rw [inducedKFinite_character_covariance χ hχ, inducedKFinite_character_covariance χ hχ]
  simp only [characterInducingMultiplier, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m),
    inv_mul_cancel₀ (inducingCharacter_ne_zero t m), one_mul, h k]

private theorem pairSlice_compact_flat (hij : j.val = i.val + 1) (d : Fin n → ComplexCharacterData)
    (hχ : ∀ l (v : (π l).KFinite) g, v.val g = (complexSingletonChar d l g : ℂ) * v.val 1)
    (hχmem : ∀ l, (fun g => (complexSingletonChar d l g : ℂ)) ∈ (π l).space)
    (s t : Fin n → ℂ) (k : unitaryCompact ℂ n) (f : inducedKFinite π s) :
    compactRestriction (pairSlice hij d hχ hχmem t k (changeExponents (singletons n) π s t f)) =
      compactRestriction (pairSlice hij d hχ hχmem s k f) := by
  apply compactRestriction_eq_of_compact_eval (complexSingletonChar ![d i, d j]) (pair_character d hχ)
  intro u
  let k' : unitaryCompact ℂ n :=
    ⟨ComplexBlock.block i.val (by omega) u.val,
      ComplexBlock.block_mem_unitaryCompact _ _ u.property⟩ * k
  change (changeExponents (singletons n) π s t f).val k'.val = f.val k'.val
  rw [← compactRestriction_eval _ k', ← compactRestriction_eval _ k', compactRestriction_changeExponents]

private theorem signedChart_eq (hij : j.val = i.val + 1) (z : ℂ) :
    adjacentSignedChart ℂ i j (by omega) z =
      Iwasawa.diagonalUnits (adjacentDiagonal ℂ i j (-1) 1) * ComplexSwapJacquet.chart i j hij z := by
  have hw : permutation n ℂ (Equiv.swap i j) = Matrix.GeneralLinearGroup.swap ℂ i j :=
    Units.ext (permutation_swap_val (F := ℂ) i j)
  rw [adjacentSignedChart, ComplexSwapJacquet.chart, hw]

private theorem block_signedChart (hij : j.val = i.val + 1) (z : ℂ) :
    ComplexBlock.block i.val (by omega) (adjacentSignedChart ℂ (0 : Fin 2) 1 (by decide) z) =
      adjacentSignedChart ℂ i j (by omega) z := by
  have hp : i.val + 2 ≤ n := by omega
  have h₀ : ComplexBlock.pos i.val hp 0 = i := by
    apply Fin.ext
    simp [ComplexBlock.pos]
  have h₁ : ComplexBlock.pos i.val hp 1 = j := by
    apply Fin.ext
    simpa [ComplexBlock.pos] using hij.symm
  rw [signedChart_eq ComplexBlock.hj_two, signedChart_eq hij, map_mul,
    ComplexBlock.block_diagonalUnits, ComplexBlock.block_chart]
  congr 1
  · congr 1
    funext l
    simp [ComplexBlock.blockDiag, adjacentDiagonal, h₀, h₁]
  · apply Units.ext
    simp only [ComplexSwapJacquet.chart_val, h₀, h₁]

private theorem adjacentIntegral_eq (hij : j.val = i.val + 1)
    {t : Fin n → ℂ} {μ : AdditiveHaarMeasure ℂ}
    {A : InducedMap π t (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) t)}
    (hA : IsIntertwiningIntegral μ (adjacentPerm i j) π t A)
    (f : inducedKFinite π t) (g : Langlands.GeneralLinear n ℂ) :
    (A.val f).val g = ∫ z, f.val (adjacentSignedChart ℂ i j (by omega) z * g) ∂μ.measure := by
  let := adjacentSwapCoordinatesUnique hij
  let coord := MeasurableEquiv.funUnique
    (InversionCoordinates (singletons n) (Equiv.swap i j)) ℂ
  have hcoord : MeasurePreserving coord (Measure.pi fun _ => μ.measure) μ.measure :=
    measurePreserving_adjacentSwapCoordinate ℂ hij μ.measure
  calc
    _ = ∫ x, adjacentSwapIntegrand ℂ i j f.val g x ∂(Measure.pi fun _ => μ.measure) := (hA f g).2.symm
    _ = _ := by
      have hchart : adjacentSwapIntegrand ℂ i j f.val g =
          (fun z => f.val (adjacentSignedChart ℂ i j (by omega) z * g)) ∘ coord := by
        funext x
        simp only [adjacentSwapIntegrand, inv_weyl_mul_inversionRadical_adjacent ℂ hij, Function.comp_apply]
        rfl
      rw [hchart]
      exact hcoord.integral_comp' (fun z : ℂ => f.val (adjacentSignedChart ℂ i j (by omega) z * g))

private theorem regularized_chart_of_normalization {τ : Equiv.Perm (Fin (singletons n).length)}
    (P U : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (t : Fin n → ℂ) (c e : ℂ)
    (hPU : (c * U.den t) • P.num t = (P.den t * e) • U.num t)
    (hUt : U.den t ≠ 0) (f : inducedKFinite π t) (k : unitaryCompact ℂ n) :
    c * P.chartNumerator t (compactRestriction f) k 1 =
      P.den t * (e * ((U.value t).val f).val k.val) := by
  have h := congrArg (fun A : InducedMap π t (permutedBlocks τ π) (permutedParameter τ t) =>
    (A.val f).val k.val) hPU
  change (c * U.den t) * ((P.num t).val f).val k.val =
    (P.den t * e) * ((U.num t).val f).val k.val at h
  have hUnum : ((U.num t).val f).val k.val = U.den t * ((U.value t).val f).val k.val := by
    change _ = U.den t * ((U.den t)⁻¹ * ((U.num t).val f).val k.val)
    rw [← mul_assoc, mul_inv_cancel₀ hUt, one_mul]
  have hp := congrFun (congrFun (P.chart t f) k) 1
  change compactRestriction ((P.num t).val f) k 1 = _ at hp
  rw [compactRestriction_eval] at hp
  apply mul_left_cancel₀ hUt
  calc
    _ = U.den t * (c * ((P.num t).val f).val k.val) := congrArg (fun z => U.den t * (c * z)) hp.symm
    _ = (c * U.den t) * ((P.num t).val f).val k.val := by ring
    _ = _ := by rw [h, hUnum]; ring

private theorem value_eval {τ : Equiv.Perm (Fin (singletons n).length)}
    (P : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (t : Fin n → ℂ) (f : inducedKFinite π t) (k : unitaryCompact ℂ n) :
    ((P.value t).val f).val k.val = P.chartNumerator t (compactRestriction f) k 1 / P.den t := by
  have h := congrFun (congrFun (P.compactRestriction_value t f) k) 1
  change compactRestriction ((P.value t).val f) k 1 = (P.den t)⁻¹ *
    P.chartNumerator t (compactRestriction f) k 1 at h
  rw [compactRestriction_eval] at h
  simpa only [div_eq_mul_inv, mul_comm] using h

local notation "σ₂" => adjacentPerm (0 : Fin 2) 1
local notation "σ" => adjacentPerm i j

set_option maxHeartbeats 1300000 in
private theorem normalized_eval_eq_pairSlice (hij : j.val = i.val + 1)
    (a : ℂˣ) (d : Fin n → ComplexCharacterData)
    (hχ : ∀ l (v : (π l).KFinite) g, v.val g = (complexSingletonChar d l g : ℂ) * v.val 1)
    (hχmem : ∀ l, (fun g => (complexSingletonChar d l g : ℂ)) ∈ (π l).space)
    (hπ : ∀ l, (π l).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π l))
    (s : Fin n → ℂ)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    {A₂ : InducedMap (pairBlocks π i j) (pairParameter i j s)
      (permutedBlocks σ₂ (pairBlocks π i j)) (permutedParameter σ₂ (pairParameter i j s))}
    (hA : IsNormalizedValue complexParameterSystem a σ π s A)
    (hA₂ : IsNormalizedValue complexParameterSystem a σ₂ (pairBlocks π i j) (pairParameter i j s) A₂)
    (f : inducedKFinite π s) (k : unitaryCompact ℂ n) :
    (A.val f).val k.val = (A₂.val (pairSlice hij d hχ hχmem s k f)).val 1 := by
  obtain ⟨P, ⟨es, U, hes, hU, hPU⟩, hPs, rfl⟩ := hA
  obtain ⟨Q, ⟨es₂, U₂, hes₂, hU₂, hQU₂⟩, hQs, rfl⟩ := hA₂
  let q := pairParameter i j
  let ds (l : Fin n) : List complexParameterSystem.Param := [d l]
  let ds₂ (l : Fin 2) : List complexParameterSystem.Param := [(![d i, d j] : Fin 2 → ComplexCharacterData) l]
  have hds : IsBlockParameters complexParameterSystem π ds :=
    fun l => isComplexLanglandsParameter_singleton_of_mem _ _ (hχmem l)
  have hds₂ : IsBlockParameters complexParameterSystem (pairBlocks π i j) ds₂ :=
    fun l => isComplexLanglandsParameter_singleton_of_mem _ _ (pair_character_mem d hχmem l)
  have hirr₂ (l : Fin 2) : (pairBlocks π i j l).IsIrreducibleAdmissible := by
    fin_cases l
    · exact (hπ i).1
    · exact (hπ j).1
  obtain ⟨hC, hE⟩ := complex_normalizingFactors_eq (fun l => (hπ l).1) σ a ds es hds hes
  obtain ⟨hC₂, hE₂⟩ := complex_normalizingFactors_eq hirr₂ σ₂ a ds₂ es₂ hds₂ hes₂
  rw [← hC, ← hE] at hPU
  rw [← hC₂, ← hE₂] at hQU₂
  let C := normalizingNumerator complexParameterSystem σ ds
  let E := normalizingDenominator complexParameterSystem σ ds a
  have hinv : permutationInversions n σ = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  have hinv₂ : permutationInversions 2 σ₂ = {(0, 1)} :=
    permutationInversions_adjacentSwap ComplexBlock.hj_two.symm
  have hnum (t : Fin n → ℂ) : normalizingNumerator complexParameterSystem σ₂ ds₂ (q t) = C t := by
    simp only [C, normalizingNumerator, hinv₂, hinv, Finset.prod_singleton, add_sub_assoc,
      q, pairParameter_sub]
    rfl
  have hden (t : Fin n → ℂ) : normalizingDenominator complexParameterSystem σ₂ ds₂ a (q t) = E t := by
    simp only [E, normalizingDenominator, hinv₂, hinv, Finset.prod_singleton, q, pairParameter_sub]
    rfl
  obtain ⟨b, hb⟩ := id hU
  obtain ⟨b₂, hb₂⟩ := id hU₂
  let c := max b (max b₂ 0)
  let V : Set (Fin n → ℂ) := {t | c < (t i - t j).re}
  have hV : IsOpen V := isOpen_lt continuous_const
    (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  have hVne : V.Nonempty := by
    have hji : j ≠ i := by omega
    refine ⟨fun l => if l = i then ((c + 1 : ℝ) : ℂ) else 0, ?_⟩
    change c < (((if i = i then ((c + 1 : ℝ) : ℂ) else 0 : ℂ) -
      (if j = i then ((c + 1 : ℝ) : ℂ) else 0)).re)
    simp [hji]
  let F (t : Fin n → ℂ) := changeExponents (singletons n) π s t f
  let G (t : Fin n → ℂ) := pairSlice hij d hχ hχmem t k (F t)
  let g := pairSlice hij d hχ hχmem s k f
  let L (t : Fin n → ℂ) := P.chartNumerator t (compactRestriction f) k 1 * Q.den (q t)
  let R (t : Fin n → ℂ) := Q.chartNumerator (q t) (compactRestriction g) 1 1 * P.den t
  have hq := pairParameter_differentiable i j
  have hL : Differentiable ℂ L := (P.chartNumerator_differentiable _ _ _).mul (Q.den_differentiable.comp hq)
  have hR : Differentiable ℂ R :=
    ((Q.chartNumerator_differentiable _ _ _).comp hq).mul P.den_differentiable
  have hLR : L = R := Langlands.Analysis.eq_of_differentiable_eqOn_open hL hR hV hVne (by
    intro t ht
    have ht₀ : 0 < (t i - t j).re := ((le_max_right b₂ 0).trans (le_max_right b _)).trans_lt ht
    have htemp := (complexBlockParameters_tempered (fun l => (hπ l).1) (fun l => (hπ l).2) hds).2
    have hCt : C t ≠ 0 := (complexNormalizingFactors_ne_zero_of_tempered σ ds t htemp).1 (by
      rw [hinv]
      intro ij h
      obtain rfl := Finset.mem_singleton.mp h
      exact ht₀.le)
    obtain ⟨htU, htI⟩ := hb t (by
      rw [hinv]
      intro ij h
      obtain rfl := Finset.mem_singleton.mp h
      exact (le_max_left b _).trans_lt ht)
    obtain ⟨htU₂, htI₂⟩ := hb₂ (q t) (by
      rw [hinv₂]
      intro ij h
      obtain rfl := Finset.mem_singleton.mp h
      change b₂ < (pairParameter i j t 0 - pairParameter i j t 1).re
      rw [pairParameter_sub]
      exact ((le_max_left b₂ 0).trans (le_max_right b _)).trans_lt ht)
    have hI : ((U.value t).val (F t)).val k.val = ((U₂.value (q t)).val (G t)).val 1 := by
      calc
        _ = ∫ z, (F t).val (adjacentSignedChart ℂ i j (by omega) z * k.val)
            ∂(complexParameterSystem.selfDualMeasure a).measure :=
          adjacentIntegral_eq hij htI (F t) k.val
        _ = ∫ z, (G t).val (adjacentSignedChart ℂ (0 : Fin 2) 1 (by decide) z * 1)
            ∂(complexParameterSystem.selfDualMeasure a).measure := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          change (F t).val (adjacentSignedChart ℂ i j (by omega) z * k.val) =
            (F t).val (ComplexBlock.block i.val (by omega)
              (adjacentSignedChart ℂ (0 : Fin 2) 1 (by decide) z * 1) * k.val)
          rw [mul_one, block_signedChart hij]
        _ = _ := (adjacentIntegral_eq ComplexBlock.hj_two htI₂ (G t) 1).symm
    have h₁ := regularized_chart_of_normalization P U t (C t) (E t) (hPU t) htU (F t) k
    have h₂ := regularized_chart_of_normalization Q U₂ (q t) _ _ (hQU₂ (q t)) htU₂ (G t) 1
    rw [hnum t, hden t] at h₂
    have hflat : compactRestriction (G t) = compactRestriction g :=
      pairSlice_compact_flat hij d hχ hχmem s t k f
    rw [compactRestriction_changeExponents] at h₁
    rw [hflat] at h₂
    change C t * Q.chartNumerator (q t) (compactRestriction g) 1 1 =
      Q.den (q t) * (E t * ((U₂.value (q t)).val (G t)).val 1) at h₂
    apply mul_left_cancel₀ hCt
    dsimp only [L, R]
    calc
      _ = (C t * P.chartNumerator t (compactRestriction f) k 1) * Q.den (q t) := by ring
      _ = (C t * Q.chartNumerator (q t) (compactRestriction g) 1 1) * P.den t := by
        rw [h₁, h₂, hI]
        ring
      _ = _ := by ring)
  calc
    _ = P.chartNumerator s (compactRestriction f) k 1 / P.den s := value_eval P s f k
    _ = Q.chartNumerator (q s) (compactRestriction g) 1 1 / Q.den (q s) :=
      (div_eq_div_iff hPs hQs).mpr (congrFun hLR s)
    _ = _ := (value_eval Q (q s) g 1).symm

end ComplexSingletonSlice

open ComplexSingletonSlice

/-- Every regular complex singleton value for an adjacent exchange of irreducible
admissible tempered blocks is injective when the two exchanged real exponents agree. -/
def ComplexSingletonAdjacentBoundaryInjectivity : Prop :=
  ∀ (a : ℂˣ) (n : ℕ) (π : Blocks ℂ (singletons n)),
    (∀ l, (π l).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π l)) →
    ∀ (i j : Fin n), j.val = i.val + 1 →
      ∀ (s : Fin n → ℂ), (s i - s j).re = 0 →
        ∀ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) s),
          IsNormalizedValue complexParameterSystem a (adjacentPerm i j) π s A → Function.Injective A.val

set_option maxHeartbeats 950000 in
/-- The rank-two comparison after all compact right translations lifts injectivity from
the induction of the exchanged pair. -/
theorem complexSingletonAdjacentBoundaryInjectivity : ComplexSingletonAdjacentBoundaryInjectivity := by
  intro a n π hπ i j hij s hs A hA
  let σ₂ := adjacentPerm (0 : Fin 2) 1
  let ρ := pairBlocks π i j
  let q := pairParameter i j s
  have hρ (l : Fin 2) : (ρ l).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (ρ l) := by
    fin_cases l
    · exact hπ i
    · exact hπ j
  have hq : (q 0 - q 1).re = 0 := by rw [show q 0 - q 1 = s i - s j from pairParameter_sub s, hs]
  obtain ⟨Q, hQ, hQs⟩ :=
    complexSingletonAdjacentHolomorphy a 2 ρ hρ 0 1 ComplexBlock.hj_two q hq.ge
  let A₂ := Q.value q
  have hA₂ : IsNormalizedValue complexParameterSystem a σ₂ ρ q A₂ := ⟨Q, hQ, hQs, rfl⟩
  have hq₀₁ : (q 0).re = (q 1).re := sub_eq_zero.mp (by simpa only [Complex.sub_re] using hq)
  have hqall (l m : Fin 2) : (q l).re = (q m).re := by
    fin_cases l <;> fin_cases m
    · rfl
    · exact hq₀₁
    · exact hq₀₁.symm
    · rfl
  have hinj := complexSingletonAdjacentInjectivityAtEqualExponents a 2 ρ hρ 0 1
    ComplexBlock.hj_two q hqall A₂ hA₂
  choose d hmem hχ using fun l => exists_complexCharacterData_of_block (π l) (hπ l).1
  intro f g hfg
  apply kRestriction_injective (complexSingletonChar d) hχ s
  funext k
  let S := pairSlice hij d hχ hmem s
  have hK := (HarishChandraPair.mem_coefficientIntertwiners.mp A₂.property).1
  have hpair : A₂.val (S k f) = A₂.val (S k g) := by
    apply kRestriction_injective (fun l => complexSingletonChar ![d i, d j] (σ₂⁻¹ l))
      (fun l => pair_character d hχ (σ₂⁻¹ l)) _
    funext u
    let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨u.val.val, u.property⟩
    have hU : Unitary.toUnits U = u.val := Units.ext rfl
    let hp : i.val + 2 ≤ n := by omega
    let k' : unitaryCompact ℂ n :=
      ⟨ComplexBlock.block i.val hp u.val, ComplexBlock.block_mem_unitaryCompact _ _ u.property⟩ * k
    have htranslate (w : inducedKFinite π s) :
        inducedRep ρ q U (S k w) = S k' w := by
      apply Subtype.ext
      funext v
      change w.val (ComplexBlock.block i.val hp (v * Unitary.toUnits U) * k.val) =
        w.val (ComplexBlock.block i.val hp v * (ComplexBlock.block i.val hp u.val * k.val))
      rw [hU, map_mul, mul_assoc]
    have heval (w : inducedKFinite π s) :
        (A₂.val (S k' w)).val 1 = (A₂.val (S k w)).val u.val := by
      rw [← htranslate w]
      calc
        _ = (A₂.val (S k w)).val (1 * Unitary.toUnits U) :=
          congrArg (fun v => v.val 1) (hK U (S k w))
        _ = _ := by rw [one_mul, hU]
    change (A₂.val (S k f)).val u.val = (A₂.val (S k g)).val u.val
    rw [← heval f, ← heval g]
    calc
      _ = (A.val f).val k'.val := (normalized_eval_eq_pairSlice hij a d hχ hmem hπ s hA hA₂ f k').symm
      _ = (A.val g).val k'.val := congrArg (fun v => v.val k'.val) hfg
      _ = _ := normalized_eval_eq_pairSlice hij a d hχ hmem hπ s hA hA₂ g k'
  have heq := congrArg (fun w : inducedKFinite ρ q => w.val 1) (hinj hpair)
  change f.val (ComplexBlock.block i.val (by omega) 1 * k.val) =
    g.val (ComplexBlock.block i.val (by omega) 1 * k.val) at heq
  change f.val k.val = g.val k.val
  simpa only [map_one, one_mul] using heq

end Langlands.NormalizedIntertwining.Archimedean
