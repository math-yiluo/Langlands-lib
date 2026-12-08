import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentNormalization
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneInverse

/-! # Inversion of adjacent normalized swaps on complex discrete series -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.Analysis.SeveralComplex BlockShape

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

local notation "PS" => complexParameterSystem
local notation "τ" => Equiv.swap (0 : Fin 2) 1

private theorem complex_singleton_eq_of_compact {m : ℕ} {π : Blocks ℂ (singletons m)}
    (d : Fin m → ComplexCharacterData)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)
    {s : Fin m → ℂ} {f g : inducedKFinite π s}
    (h : ∀ k : unitaryCompact ℂ m, f.val k.val = g.val k.val) : f = g := by
  have hK (v : inducedKFinite π s) : v.val ∈ ComplexBlock.KFs m (complexSingletonStandardParameters d s) := by
    change v.val ∈ kFiniteFunctions (complexStandardModule m
      (complexSingletonStandardParameters d s)) (unitaryCompact ℂ m)
    rw [← inducedKFinite_complexSingletons_eq_standard d hχ hmem s]
    exact v.property
  exact Subtype.ext (PrincipalSeries.eq_of_eqOn_unitaryCompact_of_mem_principalSeries
    (hK f).1 (hK g).1 fun k hk => h ⟨k, hk⟩)

private theorem openDense_inter {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U ∧ Dense U) (hV : IsOpen V ∧ Dense V) : IsOpen (U ∩ V) ∧ Dense (U ∩ V) :=
  ⟨hU.1.inter hV.1, hU.2.inter_of_isOpen_left hV.2 hU.1⟩

private theorem openDense_nonzero {m n : ℕ} {θ : (Fin m → ℂ) → Fin n → ℂ}
    (hθ : Differentiable ℂ θ) (hθs : Function.Surjective θ)
    {d : (Fin n → ℂ) → ℂ} (hd : Differentiable ℂ d) (hne : ∃ t, d t ≠ 0) :
    IsOpen {s | d (θ s) ≠ 0} ∧ Dense {s | d (θ s) ≠ 0} := by
  obtain ⟨t, ht⟩ := hne
  obtain ⟨s, rfl⟩ := hθs t
  exact ⟨isOpen_ne_fun (hd.comp hθ).continuous continuous_const,
    dense_ne_zero_of_differentiable (hd.comp hθ) ⟨s, ht⟩⟩

private theorem permutedParameter_differentiable_surjective {m : ℕ} (a : Equiv.Perm (Fin m)) :
    Differentiable ℂ (permutedParameter (B := singletons m) a) ∧
      Function.Surjective (permutedParameter (B := singletons m) a) := by
  refine ⟨differentiable_pi.2 fun i => differentiable_apply (a⁻¹ i), ?_⟩
  intro t
  exact ⟨fun i => t (a i), funext fun j => congrArg t (a.apply_symm_apply j)⟩

private theorem normalizedValue_identity_apply {m : ℕ} {π : Blocks ℂ (singletons m)}
    {v : Equiv.Perm (Fin m)} (hv : v = 1) (a : ℂˣ)
    (R : MeromorphicFamily π (permutedBlocks v π) id (permutedParameter v))
    (hR : IsNormalizedPresentation PS a v π R)
    {s : Fin m → ℂ} (hRs : R.IsRegularAt s) (f : inducedKFinite π s) :
    ((R.value s).val f).val = f.val := by
  subst v
  have hval : IsNormalizedValue PS a 1 π s (R.value s) := ⟨R, hR, hRs, rfl⟩
  rw [normalizedValue_one PS a hval]
  rfl

variable {n : ℕ} (p : ℕ) (hp : p + 2 ≤ n)

local notation "pos₂" => ComplexBlock.pos p hp
local notation "E" => ComplexBlock.block p hp
local notation "sw" => Equiv.swap (pos₂ 0) (pos₂ 1)
local notation "S₂" => pairParameter p hp

private theorem swap_pos (i : Fin 2) : sw (pos₂ i) = pos₂ (τ i) := by
  rcases ComplexBlock.fin_two_cases i with rfl | rfl <;>
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The pair blocks after the ambient swap are the swapped pair blocks. -/
theorem pairBlocks_permuted (π : Blocks ℂ (singletons n)) :
    pairBlocks p hp (permutedBlocks (B := singletons n) sw π) =
      permutedBlocks (B := singletons 2) τ (pairBlocks p hp π) := by
  funext i
  change π ((sw).symm (pos₂ i)) = π (pos₂ ((τ).symm i))
  rw [Equiv.symm_swap, Equiv.symm_swap, swap_pos]

/-- The shifted pair parameter commutes with the adjacent swap. -/
theorem pairParameter_permuted (s : Fin n → ℂ) :
    S₂ (permutedParameter (B := singletons n) sw s) =
      permutedParameter (B := singletons 2) τ (S₂ s) := by
  funext i
  change s ((sw).symm (pos₂ i)) + ComplexBlock.shift n p =
    s (pos₂ ((τ).symm i)) + ComplexBlock.shift n p
  rw [Equiv.symm_swap, Equiv.symm_swap, swap_pos]

set_option maxHeartbeats 1500000 in
private theorem pairSlice_normalized_value_reindex {π : Blocks ℂ (singletons n)}
    (d : Fin n → ComplexCharacterData)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (a : ℂˣ)
    (P : SingletonSwapPresentation (pos₂ 0) (pos₂ 1) π) {ρ : Blocks ℂ (singletons 2)}
    (hρ : pairBlocks p hp π = ρ) (Q : SingletonSwapPresentation (0 : Fin 2) 1 ρ)
    (hP : IsNormalizedPresentation PS a sw π P) (hQ : IsNormalizedPresentation PS a τ ρ Q)
    {s : Fin n → ℂ} {t : Fin 2 → ℂ} (ht : S₂ s = t) (hPs : P.IsRegularAt s) (hQt : Q.IsRegularAt t)
    (f : inducedKFinite π s) (k : unitaryCompact ℂ n) (v : inducedKFinite ρ t)
    (hv : ∀ u : unitaryCompact ℂ 2, f.val (E u.val * k.val) = v.val u.val)
    (u : unitaryCompact ℂ 2) :
    ((P.value s).val f).val (E u.val * k.val) = ((Q.value t).val v).val u.val := by
  subst ρ
  subst t
  have h : pairSlice p hp (π := π) d hχ hmem s k f = v :=
    complex_singleton_eq_of_compact (d ∘ pos₂) (fun i => hχ (pos₂ i)) (fun i => hmem (pos₂ i)) hv
  rw [← h]
  exact pairSlice_normalized_value p hp d hχ hmem P Q a hπ hP hQ s hPs hQt f k u

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem complexAdjacentInverse_singletons (a : ℂˣ) (π : Blocks ℂ (singletons n))
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock PS (π i) x) :
    NormalizedCocycleAt PS a sw sw π := by
  intro P Q R hP hQ hR
  choose d hmem₀ hχ₀ using fun i => exists_complexCharacterData_of_block (π i) (hπ i).1
  have hmem (i : Fin n) : (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space := hmem₀ i
  have hχ (i : Fin n) (v : (π i).KFinite) (g : Langlands.GeneralLinear ((singletons n).size i) ℂ) :
      v.val g = (complexSingletonChar d i g : ℂ) * v.val 1 := hχ₀ i v g
  let π' : Blocks ℂ (singletons n) := permutedBlocks (B := singletons n) sw π
  let ρ := pairBlocks p hp π
  let ρ' : Blocks ℂ (singletons 2) := permutedBlocks (B := singletons 2) τ ρ
  have hπ' (i : Fin n) : (π' i).IsIrreducibleAdmissible := (hπ (sw⁻¹ i)).1
  have hρ (i : Fin 2) : (ρ i).IsIrreducibleAdmissible ∧
      ∃ x : ℝ, IsDiscreteSeriesBlock PS (ρ i) x := hπ (pos₂ i)
  have hρ' (i : Fin 2) : (ρ' i).IsIrreducibleAdmissible ∧
      ∃ x : ℝ, IsDiscreteSeriesBlock PS (ρ' i) x := hρ (τ⁻¹ i)
  obtain ⟨P₂, hP₂⟩ := discreteSeriesNormalizedPresentationExistence_complex a 2 (singletons 2) ρ hρ τ
  obtain ⟨Q₂, hQ₂⟩ := discreteSeriesNormalizedPresentationExistence_complex a 2 (singletons 2) ρ' hρ' τ
  obtain ⟨R₂, hR₂⟩ := discreteSeriesNormalizedPresentationExistence_complex a 2 (singletons 2) ρ hρ (τ * τ)
  have hcomp₂ := complexRankOneInverse a ρ (fun i => (hρ i).1) P₂ Q₂ R₂ hP₂ hQ₂ hR₂
  let θ : (Fin n → ℂ) → Fin n → ℂ := permutedParameter (B := singletons n) sw
  let η : (Fin 2 → ℂ) → Fin 2 → ℂ := permutedParameter (B := singletons 2) τ
  have hθ := permutedParameter_differentiable_surjective sw
  have hη := permutedParameter_differentiable_surjective τ
  have hSd := pairParameter_differentiable p hp
  have hSs := pairParameter_surjective p hp
  have hAmbient := openDense_inter
    (openDense_inter
      (openDense_nonzero differentiable_id Function.surjective_id P.den_differentiable P.den_ne_zero)
      (openDense_nonzero hθ.1 hθ.2 Q.den_differentiable Q.den_ne_zero))
    (openDense_nonzero differentiable_id Function.surjective_id R.den_differentiable R.den_ne_zero)
  have hPair := openDense_inter
    (openDense_inter
      (openDense_nonzero hSd hSs P₂.den_differentiable P₂.den_ne_zero)
      (openDense_nonzero (hη.1.comp hSd) (hη.2.comp hSs) Q₂.den_differentiable Q₂.den_ne_zero))
    (openDense_nonzero hSd hSs R₂.den_differentiable R₂.den_ne_zero)
  have hOpen := openDense_inter hAmbient hPair
  obtain ⟨t₀, ht₀⟩ := hOpen.2.nonempty
  let hadm := fun i => (hπ' i).2
  let T := P.compPermuted Q hadm ht₀.1.1.1 ht₀.1.1.2
  have heq : ∀ t, R.den t • T.num t = T.den t • R.num t := by
    refine T.weighted_num_eq_of_nonempty_open R R.den_differentiable T.den_differentiable
      hOpen.1 ⟨t₀, ht₀⟩ ?_
    rintro t ⟨⟨⟨hPt, hQt⟩, hRt⟩, ⟨⟨hPt₂, hQt₂⟩, hRt₂⟩⟩
    have hval₂ : (Q₂.value (η (S₂ t))).val.comp (P₂.value (S₂ t)).val =
        (R₂.value (S₂ t)).val := by
      change ((Q₂.den (η (S₂ t)))⁻¹ • (Q₂.num (η (S₂ t))).val).comp
        ((P₂.den (S₂ t))⁻¹ • (P₂.num (S₂ t)).val) =
        (R₂.den (S₂ t))⁻¹ • (R₂.num (S₂ t)).val
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
      exact smul_eq_of_cocycle hRt₂ hPt₂ hQt₂ (hcomp₂ (S₂ t))
    have hinv : sw * sw = 1 := by simp
    have hinv₂ : τ * τ = 1 := by simp
    have hval : T.value t = R.value t := by
      apply Subtype.ext
      apply LinearMap.ext
      intro f
      apply complex_singleton_eq_of_compact (π := permutedBlocks (B := singletons n) (sw * sw) π)
        (fun i => d ((sw * sw).symm i)) (fun i => hχ ((sw * sw).symm i))
        (fun i => hmem ((sw * sw).symm i))
      intro k
      let f₂ := pairSlice p hp (π := π) d hχ hmem t k f
      let v₂ := (P₂.value (S₂ t)).val f₂
      have hslice (u : unitaryCompact ℂ 2) :
          ((P.value t).val f).val (E u.val * k.val) = v₂.val u.val :=
        pairSlice_normalized_value p hp d hχ hmem P P₂ a (fun i => (hπ i).1)
          hP hP₂ t hPt hPt₂ f k u
      have hreverse := pairSlice_normalized_value_reindex p hp (π := π')
        (fun i => d ((sw).symm i)) (fun i => hχ ((sw).symm i)) (fun i => hmem ((sw).symm i)) hπ' a Q
        (pairBlocks_permuted p hp π) Q₂ hQ hQ₂ (pairParameter_permuted p hp t)
        hQt hQt₂ ((P.value t).val f) k v₂ hslice 1
      calc
        _ = ((Q.value (θ t)).val ((P.value t).val f)).val k.val := by
          rw [P.compPermuted_value Q hadm ht₀.1.1.1 ht₀.1.1.2 t]
          rfl
        _ = ((Q₂.value (η (S₂ t))).val v₂).val 1 := by
          simpa only [θ, η, OneMemClass.coe_one, map_one, one_mul] using hreverse
        _ = ((R₂.value (S₂ t)).val f₂).val 1 :=
          congrArg (fun A => (A f₂).val (1 : Langlands.GeneralLinear 2 ℂ)) hval₂
        _ = f.val k.val := by
          rw [normalizedValue_identity_apply hinv₂ a R₂ hR₂ hRt₂ f₂]
          calc
            _ = f.val (E 1 * k.val) := pairSlice_apply p hp (π := π) d hχ hmem t k f 1
            _ = f.val k.val := by rw [map_one, one_mul]
        _ = _ := (congrFun (normalizedValue_identity_apply hinv a R hR hRt f) k.val).symm
    have hTt : T.IsRegularAt t := mul_ne_zero hPt hQt
    have hTnum : T.den t • T.value t = T.num t := smul_inv_smul₀ hTt _
    have hRnum : R.den t • R.value t = R.num t := smul_inv_smul₀ hRt _
    rw [← hTnum, ← hRnum, hval, smul_smul, smul_smul, mul_comm]
  exact fun t => congrArg Subtype.val (heq t)

/-- Two successive adjacent normalized swaps on complex discrete series
compose meromorphically to the identity. -/
def ComplexDiscreteSeriesAdjacentInverseStatement : Prop :=
  DiscreteSeriesAdjacentInverseFor ℂ PS

theorem discreteSeriesAdjacentInverse_complex : ComplexDiscreteSeriesAdjacentInverseStatement := by
  intro a N B π hπ
  choose r x hx hzero hr using fun i => (hπ i).2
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
  simpa only [hi, hj] using complexAdjacentInverse_singletons i.val hp a π hπ

/-- The cleared normalized cocycle on complex discrete series. -/
theorem discreteSeriesNormalizedCocycle_complex : DiscreteSeriesNormalizedCocycleFor ℂ PS :=
  discreteSeriesNormalizedCocycleReduction.2 discreteSeriesAdjacentInverse_complex

end Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent
