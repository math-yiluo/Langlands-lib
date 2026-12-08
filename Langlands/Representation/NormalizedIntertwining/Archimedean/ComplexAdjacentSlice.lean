import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonStrictIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactWeights
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding

/-! # Restriction to an adjacent pair in complex singleton induction -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean BlockShape
open Langlands.Archimedean.ComplexExponentDeformation (shiftCharacter)
open MeasureTheory

namespace ComplexAdjacent

private theorem adjacentSwap_integral_eq_chart {m : ℕ} {i j : Fin m}
    (hij : (j : ℕ) = (i : ℕ) + 1) (μ : Measure ℂ)
    (f : Langlands.GeneralLinear m ℂ → ℂ) (g : Langlands.GeneralLinear m ℂ) :
    (∫ x, adjacentSwapIntegrand ℂ i j f g x ∂(Measure.pi fun _ => μ)) =
      ∫ z, f (adjacentSignedChart ℂ i j (by omega) z * g) ∂μ := by
  let := adjacentSwapCoordinatesUnique hij
  let e := MeasurableEquiv.funUnique (InversionCoordinates (singletons m) (Equiv.swap i j)) ℂ
  have he : MeasurePreserving e (Measure.pi fun _ => μ) μ :=
    measurePreserving_adjacentSwapCoordinate ℂ hij μ
  have hfun : adjacentSwapIntegrand ℂ i j f g =
      (fun z => f (adjacentSignedChart ℂ i j (by omega) z * g)) ∘ e := by
    funext x
    simp only [adjacentSwapIntegrand, Function.comp_apply,
      inv_weyl_mul_inversionRadical_adjacent ℂ hij]
    rfl
  rw [hfun]
  exact he.integral_comp' (fun z : ℂ => f (adjacentSignedChart ℂ i j (by omega) z * g))

variable {n : ℕ} (p : ℕ) (hp : p + 2 ≤ n)

local notation "pos₂" => ComplexBlock.pos p hp
local notation "E" => ComplexBlock.block p hp

/-- The two inducing blocks in positions `p` and `p + 1`. -/
abbrev pairBlocks (π : Blocks ℂ (singletons n)) : Blocks ℂ (singletons 2) :=
  fun i => π (pos₂ i)

/-- The two spectral parameters with the common shift of the modulus character. -/
def pairParameter (s : Fin n → ℂ) : Fin 2 → ℂ :=
  fun i => s (pos₂ i) + ComplexBlock.shift n p

private theorem list_ofFn_adjacent {A : Type*} (x : Fin n → A) :
    List.ofFn x = (List.ofFn x).take p ++ x (pos₂ 0) :: x (pos₂ 1) :: (List.ofFn x).drop (p + 2) := by
  have h₀ : p < (List.ofFn x).length := by simpa using (show p < n by omega)
  have h₁ : p + 1 < (List.ofFn x).length := by simpa using (show p + 1 < n by omega)
  calc
    List.ofFn x = (List.ofFn x).take p ++ (List.ofFn x).drop p :=
      (List.take_append_drop p (List.ofFn x)).symm
    _ = _ := by
      rw [List.drop_eq_getElem_cons h₀, List.drop_eq_getElem_cons h₁]
      simp [ComplexBlock.pos]

private theorem standardParameters_pair (d : Fin n → ComplexCharacterData) (s : Fin n → ℂ) :
    complexSingletonStandardParameters (d ∘ pos₂) (pairParameter p hp s) =
      [ComplexBlock.twist (ComplexBlock.shift n p) (shiftCharacter (d (pos₂ 0)) (s (pos₂ 0))),
        ComplexBlock.twist (ComplexBlock.shift n p) (shiftCharacter (d (pos₂ 1)) (s (pos₂ 1)))] := by
  simp [complexSingletonStandardParameters, List.ofFn_succ, pairParameter, shiftCharacter,
    ComplexBlock.twist, characterOfParams_weight, characterOfParams_exponent, add_assoc]

variable {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
  (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
  (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)

set_option maxHeartbeats 2400000 in
/-- Restriction of the right translate of a singleton section to the embedded `GL₂`. -/
def pairSlice (s : Fin n → ℂ) (k : unitaryCompact ℂ n) (f : inducedKFinite π s) :
    inducedKFinite (pairBlocks p hp π) (pairParameter p hp s) := by
  refine ⟨fun u => f.val (E u * k.val), ?_⟩
  rw [inducedKFinite_complexSingletons_eq_standard (d ∘ pos₂) (fun i => hχ (pos₂ i))
    (fun i => hmem (pos₂ i)), standardParameters_pair]
  let ds := complexSingletonStandardParameters d s
  have hf : f.val ∈ ComplexBlock.KFs n ds := by
    change f.val ∈ kFiniteFunctions (complexStandardModule n
      (complexSingletonStandardParameters d s)) (unitaryCompact ℂ n)
    rw [← inducedKFinite_complexSingletons_eq_standard d hχ hmem s]
    exact f.property
  have hfr := rightTranslation_mem_kFiniteFunctions_complexStandardModule n ds hf k.2
  have hds := list_ofFn_adjacent p hp (fun i => shiftCharacter (d i) (s i))
  change ds = ds.take p ++ shiftCharacter (d (pos₂ 0)) (s (pos₂ 0)) ::
    shiftCharacter (d (pos₂ 1)) (s (pos₂ 1)) :: ds.drop (p + 2) at hds
  have hpre : (ds.take p).length = p := by
    have hlen : ds.length = n := by simp [ds, complexSingletonStandardParameters]
    rw [List.length_take, hlen, min_eq_left (by omega)]
  rw [hds] at hfr
  exact (ComplexBlock.res p hp (ds.take p) (ds.drop (p + 2)) _ _ hpre ⟨_, hfr⟩).property

theorem pairSlice_apply (s : Fin n → ℂ) (k : unitaryCompact ℂ n) (f : inducedKFinite π s)
    (u : Langlands.GeneralLinear 2 ℂ) :
    (pairSlice p hp d hχ hmem s k f).val u = f.val (E u * k.val) :=
  rfl

private theorem changeExponents_apply_compact {m : ℕ} (D : BlockShape m) (π : Blocks ℂ D)
    (s t : Fin D.length → ℂ) (f : inducedKFinite π s) (k : unitaryCompact ℂ m) :
    (changeExponents D π s t f).val k.val = f.val k.val := by
  rw [apply_eq_compactRestriction_one (changeExponents D π s t f) k,
    apply_eq_compactRestriction_one f k, compactRestriction_changeExponents]

omit hχ hmem in
private theorem eq_of_standard_compact {m : ℕ} {ds : List ComplexCharacterData}
    {f g : Langlands.GeneralLinear m ℂ → ℂ}
    (hf : f ∈ ComplexBlock.KFs m ds) (hg : g ∈ ComplexBlock.KFs m ds)
    (h : ∀ k : unitaryCompact ℂ m, f k.val = g k.val) : f = g := by
  funext u
  obtain ⟨a, v, k, hk, rfl⟩ := PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact u
  rw [hf.1.2 a v k, hg.1.2 a v k, h ⟨k, hk⟩]

set_option maxHeartbeats 2400000 in
/-- The pair slice commutes with the compact-coordinate identification of spectral parameters. -/
theorem pairSlice_changeExponents (s t : Fin n → ℂ) (k : unitaryCompact ℂ n)
    (f : inducedKFinite π s) :
    pairSlice p hp d hχ hmem t k (changeExponents (singletons n) π s t f) =
      changeExponents (singletons 2) (pairBlocks p hp π) (pairParameter p hp s)
        (pairParameter p hp t) (pairSlice p hp d hχ hmem s k f) := by
  let H := pairSlice p hp d hχ hmem t k (changeExponents (singletons n) π s t f)
  let G := changeExponents (singletons 2) (pairBlocks p hp π) (pairParameter p hp s)
    (pairParameter p hp t) (pairSlice p hp d hχ hmem s k f)
  have hV := inducedKFinite_complexSingletons_eq_standard (π := pairBlocks p hp π)
    (d ∘ pos₂) (fun i => hχ (pos₂ i)) (fun i => hmem (pos₂ i)) (pairParameter p hp t)
  have hK (v : inducedKFinite (pairBlocks p hp π) (pairParameter p hp t)) :
      v.val ∈ ComplexBlock.KFs 2 (complexSingletonStandardParameters (d ∘ pos₂)
        (pairParameter p hp t)) := by
    change v.val ∈ kFiniteFunctions (complexStandardModule 2
      (complexSingletonStandardParameters (d ∘ pos₂) (pairParameter p hp t))) (unitaryCompact ℂ 2)
    rw [← hV]
    exact v.property
  apply Subtype.ext (eq_of_standard_compact (hK H) (hK G) fun u => ?_)
  let q : unitaryCompact ℂ n := ⟨E u.val * k.val,
    mul_mem (ComplexBlock.block_mem_unitaryCompact p hp u.property) k.property⟩
  change H.val u.val = G.val u.val
  calc
    H.val u.val = f.val q.val := changeExponents_apply_compact (singletons n) π s t f q
    _ = G.val u.val := (changeExponents_apply_compact (singletons 2) (pairBlocks p hp π)
      (pairParameter p hp s) (pairParameter p hp t) (pairSlice p hp d hχ hmem s k f) u).symm

/-- The signed chart of `GL₂` embeds as the signed chart in rows `p` and `p + 1`. -/
theorem block_adjacentSignedChart (z : ℂ) :
    E (adjacentSignedChart ℂ (0 : Fin 2) 1 (by decide) z) =
      adjacentSignedChart ℂ (pos₂ 0) (pos₂ 1)
        (fun h => (by decide : (0 : Fin 2) ≠ 1) (ComplexBlock.pos_injective p hp h)) z := by
  apply Units.ext
  rw [ComplexBlock.block_val]
  ext a b
  rcases ComplexBlock.mem_range_or p hp a with ⟨i, rfl⟩ | ha
  · rcases ComplexBlock.mem_range_or p hp b with ⟨j, rfl⟩ | hb
    · rw [ComplexBlock.blockMat_apply_pos, adjacentSignedChart_apply, adjacentSignedChart_apply]
      fin_cases i <;> fin_cases j <;> simp [ComplexBlock.pos_eq_pos_iff]
    · rw [ComplexBlock.blockMat_apply_right p hp _ _ hb, adjacentSignedChart_apply]
      rcases ComplexBlock.fin_two_cases i with rfl | rfl
      · simp [hb 1, Matrix.one_apply_ne (hb 0).symm]
      · have hne : pos₂ 1 ≠ pos₂ 0 := fun h =>
          (by decide : (1 : Fin 2) ≠ 0) (ComplexBlock.pos_injective p hp h)
        simp [hne, hb 0, hb 1, Matrix.one_apply_ne (hb 1).symm]
  · rw [ComplexBlock.blockMat_apply_left p hp _ ha, adjacentSignedChart_apply]
    simp [ha 0, ha 1]

/-- Evaluation of the adjacent inversion integral on a right translate agrees
with evaluation of the rank-one integral on its pair slice. -/
theorem pairSlice_adjacentSwap_integral (μ : Measure ℂ) (s : Fin n → ℂ)
    (k : unitaryCompact ℂ n) (f : inducedKFinite π s) (u : Langlands.GeneralLinear 2 ℂ) :
    (∫ x, adjacentSwapIntegrand ℂ (pos₂ 0) (pos₂ 1) f.val (E u * k.val) x
      ∂(Measure.pi fun _ => μ)) =
      ∫ x, adjacentSwapIntegrand ℂ (0 : Fin 2) 1
        (pairSlice p hp d hχ hmem s k f).val u x ∂(Measure.pi fun _ => μ) := by
  rw [adjacentSwap_integral_eq_chart (hij := ComplexBlock.hj_pos p hp),
    adjacentSwap_integral_eq_chart (hij := ComplexBlock.hj_two)]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [pairSlice_apply, map_mul, block_adjacentSignedChart, mul_assoc]

/-- The unnormalized adjacent inversion integral on singleton induction is
the rank-one inversion integral on the corresponding pair slice. -/
def ComplexAdjacentSliceIntegralStatement : Prop :=
  ∀ {n : ℕ} (p : ℕ) (hp : p + 2 ≤ n) (π : Blocks ℂ (singletons n))
    (d : Fin n → ComplexCharacterData)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)
    (μ : Measure ℂ) (s : Fin n → ℂ) (k : unitaryCompact ℂ n)
    (f : inducedKFinite π s) (u : Langlands.GeneralLinear 2 ℂ),
    (∫ x, adjacentSwapIntegrand ℂ (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1)
      f.val (ComplexBlock.block p hp u * k.val) x ∂(Measure.pi fun _ => μ)) =
      ∫ x, adjacentSwapIntegrand ℂ (0 : Fin 2) 1
        (pairSlice p hp d hχ hmem s k f).val u x ∂(Measure.pi fun _ => μ)

theorem complexAdjacentSliceIntegral : ComplexAdjacentSliceIntegralStatement := by
  intro n p hp π d hχ hmem μ s k f u
  exact pairSlice_adjacentSwap_integral p hp d hχ hmem μ s k f u

end ComplexAdjacent
end Langlands.NormalizedIntertwining.Archimedean
