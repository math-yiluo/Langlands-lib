import Langlands.Representation.Archimedean.ComplexGLTwoUnlinkedIrreducibleProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneNormalization
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNormalizedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointCocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.LanglandsQuotientImageReductionProof

/-! # The inverse relation for the normalized swap on `GL₂(ℂ)` -/

noncomputable section

open scoped TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean BlockShape
open Langlands.Archimedean.ComplexExponentDeformation (shiftCharacter)
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal (complexSelfDualMeasure)

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "τ" => (Equiv.swap (0 : Fin 2) (1 : Fin 2))
local notation "U₂" => Matrix.unitaryGroup (Fin 2) ℂ

private theorem exists_row_weights (d : Fin 2 → ComplexCharacterData) :
    ∃ (w : ℤ) (m : ℕ) (r : Fin 2), ∀ i, (d i).weight = w + if i = r then (m : ℤ) else 0 := by
  by_cases h : (d 0).weight ≤ (d 1).weight
  · refine ⟨(d 0).weight, ((d 1).weight - (d 0).weight).toNat, 1, ?_⟩
    have hc := Int.toNat_of_nonneg (sub_nonneg.mpr h)
    intro i
    fin_cases i
    · change (d 0).weight = (d 0).weight + 0
      rw [add_zero]
    · change (d 1).weight = (d 0).weight + (((d 1).weight - (d 0).weight).toNat : ℤ)
      rw [hc]
      ring
  · refine ⟨(d 1).weight, ((d 0).weight - (d 1).weight).toNat, 0, ?_⟩
    have hc := Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))
    intro i
    fin_cases i
    · change (d 0).weight = (d 1).weight + (((d 0).weight - (d 1).weight).toNat : ℤ)
      rw [hc]
      ring
    · change (d 1).weight = (d 1).weight + 0
      rw [add_zero]

private theorem row_weights_swap {d : Fin 2 → ComplexCharacterData} {w : ℤ} {m : ℕ} {r : Fin 2}
    (hw : ∀ i, (d i).weight = w + if i = r then (m : ℤ) else 0) :
    ∀ i, ((d ∘ τ) i).weight = w + if i = τ r then (m : ℤ) else 0 := by
  intro i
  have h : τ i = r ↔ i = τ r := by
    simpa only [Equiv.symm_swap] using (Equiv.eq_symm_apply τ (x := r) (y := i)).symm
  simp only [Function.comp_apply, hw, h]

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem complexRankOne_slice_eq {π : Blocks ℂ (singletons 2)}
    {d : Fin 2 → ComplexCharacterData}
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    {s : Fin 2 → ℂ} (f : inducedKFinite π s) (k : unitaryCompact ℂ 2)
    (m : (singletons 2).Levi ℂ) :
    slice (singletons 2) s f.val k.val m =
      f.val k.val * ∏ i, (complexSingletonChar d i (m i) : ℂ) := by
  let χ (i : Fin 2) (x : Langlands.GeneralLinear 1 ℂ) := (complexSingletonChar d i x : ℂ)
  have hχ1 : ∀ i, χ i 1 = 1 := fun i => by simp [χ]
  have hχ' : ∀ i, ∀ φ ∈ (π i).KFinite, ∃ c : ℂ, φ = c • χ i := by
    intro i φ hφ
    refine ⟨φ 1, funext fun x => ?_⟩
    exact (hχ i ⟨φ, hφ⟩ x).trans (mul_comm _ _)
  exact PrincipalSeries.slice_eq_prod (B := singletons 2) (π := π) χ hχ1 hχ'
    f.property k.property m

set_option maxHeartbeats 3400000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
private theorem complexRankOne_eq_of_compact {π : Blocks ℂ (singletons 2)}
    {d : Fin 2 → ComplexCharacterData}
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    {s : Fin 2 → ℂ} {f g : inducedKFinite π s}
    (h : ∀ k : U₂, f.val (Unitary.toUnits k) = g.val (Unitary.toUnits k)) : f = g := by
  apply compactRestriction_injective (π := π) s
  funext k m
  let u : U₂ := ⟨k.val.val, k.property⟩
  have hu : Unitary.toUnits u = k.val := Units.ext rfl
  have hk : f.val k.val = g.val k.val := by simpa only [hu] using h u
  change slice (singletons 2) s f.val k.val m = slice (singletons 2) s g.val k.val m
  rw [complexRankOne_slice_eq hχ f k m, complexRankOne_slice_eq hχ g k m, hk]

set_option maxHeartbeats 2200000 in
private theorem complexRankOne_irreducible {π : Blocks ℂ (singletons 2)}
    (d : Fin 2 → ComplexCharacterData)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)
    {s : Fin 2 → ℂ} (hs : (complexRankOneDifference d s).im ≠ 0) :
    IsIrreducibleGKModule (inducedRep π s) (inducedLie π s) := by
  let x := shiftCharacter (d 0) (s 0)
  let y := shiftCharacter (d 1) (s 1)
  have hxy : ¬ IsComplexLinked x y := by
    rintro ⟨p, _, _, hp, _⟩
    have hi := congrArg Complex.im hp
    simp only [x, y, shiftCharacter, ComplexBlock.twist, characterOfParams_exponent,
      Complex.add_im, Complex.sub_im, Complex.div_ofNat_im, Complex.intCast_im, zero_div,
      add_zero] at hi
    apply hs
    simp only [complexRankOneDifference, Complex.add_im, Complex.sub_im]
    linarith
  let V := kFiniteFunctions (complexStandardModule 2 [x, y]) (unitaryCompact ℂ 2)
  have hd : complexSingletonStandardParameters d s = [x, y] := by
    simp [complexSingletonStandardParameters, List.ofFn_succ, x, y]
  have hV : inducedKFinite π s = V := (inducedKFinite_complexSingletons_eq_standard d hχ hmem s).trans
    (congrArg (fun ds => kFiniteFunctions (complexStandardModule 2 ds) (unitaryCompact ℂ 2)) hd)
  let E : V ≃ₗ[ℂ] inducedKFinite π s := LinearEquiv.ofEq _ _ hV.symm
  have hE (f : V) : (E f).val = f.val := rfl
  have hEK (k : U₂) (f : V) : E (complexStandardRep 2 [x, y] k f) = inducedRep π s k (E f) := by
    apply Subtype.ext
    rfl
  have hEL (X : ℂ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (f : V) :
      E (complexStandardLie 2 [x, y] X f) = inducedLie π s X (E f) := by
    induction X using TensorProduct.inductionOn with
    | tmul c Y =>
      apply Subtype.ext
      simp only [hE, inducedLie, complexStandardLie, principalSeriesLie, kFiniteLie_tmul,
        LinearMap.smul_apply, SetLike.val_smul, kFiniteDerivative_apply_coe]
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  have hI := complexGLTwoUnlinkedIrreducible x y hxy
  let _ : Nontrivial V := hI.1
  refine ⟨E.injective.nontrivial, fun W hWK hWL => ?_⟩
  let U := W.comap E.toLinearMap
  have hUK (k : U₂) (f : V) (hf : f ∈ U) : complexStandardRep 2 [x, y] k f ∈ U := by
    change E (complexStandardRep 2 [x, y] k f) ∈ W
    rw [hEK]
    exact hWK k (E f) hf
  have hUL (X : ℂ ⊗[ℝ] Matrix (Fin 2) (Fin 2) ℂ) (f : V) (hf : f ∈ U) :
      complexStandardLie 2 [x, y] X f ∈ U := by
    change E (complexStandardLie 2 [x, y] X f) ∈ W
    rw [hEL]
    exact hWL X (E f) hf
  rcases hI.2 U hUK hUL with h | h
  · left
    rw [eq_bot_iff]
    intro w hw
    obtain ⟨f, rfl⟩ := E.surjective w
    have hf : f ∈ U := hw
    rw [h, Submodule.mem_bot] at hf
    simp [hf]
  · right
    rw [eq_top_iff]
    intro w _
    obtain ⟨f, rfl⟩ := E.surjective w
    change f ∈ U
    rw [h]
    exact Submodule.mem_top

set_option maxHeartbeats 1600000 in
private theorem normalizedValue_row {π : Blocks ℂ (singletons 2)} (a : ℂˣ)
    (d : Fin 2 → ComplexCharacterData)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    (P U : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (hU : IsUnnormalizedPresentation (complexSelfDualMeasure a) τ π U)
    (hPU : ∀ (t : Fin 2 → ℂ) (v : inducedKFinite π t) (k : U₂),
      (normalizingNumerator complexParameterSystem τ (fun i => [d i]) t * U.den t) *
          ((P.num t).val v).val (Unitary.toUnits k) =
        (P.den t * normalizingDenominator complexParameterSystem τ (fun i => [d i]) a t) *
          ((U.num t).val v).val (Unitary.toUnits k))
    {w : ℤ} {m : ℕ} {r : Fin 2}
    (hw : ∀ i, (d i).weight = w + if i = r then (m : ℤ) else 0)
    {s : Fin 2 → ℂ} (hPs : P.IsRegularAt s) (hUs : U.IsRegularAt s)
    (hs : (complexRankOneDifference d s).im ≠ 0) (f : inducedKFinite π s)
    (hf : ∀ k : U₂, f.val (Unitary.toUnits k) = complexRankOneRowPower w m r k) (k : U₂) :
    ((P.value s).val f).val (Unitary.toUnits k) =
      complexRankOneNormalizedRowScalar a d s m r * complexRankOneRowPower w m (τ r) k := by
  have hN := complexRankOneNormalization a π d hχ P U hU hPU w m r hw s hUs hs f hf k
  change (P.den s)⁻¹ * ((P.num s).val f).val (Unitary.toUnits k) = _
  rw [hN, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hPs, one_mul]

set_option maxHeartbeats 2200000 in
private theorem complexRankOne_normalized_witness {π : Blocks ℂ (singletons 2)} (a : ℂˣ)
    (d : Fin 2 → ComplexCharacterData)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)
    (P : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (hP : IsNormalizedPresentation complexParameterSystem a τ π P) :
    ∃ U : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ),
      IsUnnormalizedPresentation (complexSelfDualMeasure a) τ π U ∧
      ∀ (t : Fin 2 → ℂ) (v : inducedKFinite π t) (k : U₂),
        (normalizingNumerator complexParameterSystem τ (fun i => [d i]) t * U.den t) *
            ((P.num t).val v).val (Unitary.toUnits k) =
          (P.den t * normalizingDenominator complexParameterSystem τ (fun i => [d i]) a t) *
            ((U.num t).val v).val (Unitary.toUnits k) := by
  obtain ⟨ds, U, hds, hU, hPU⟩ := hP
  have he : ds = fun i => [d i] := by
    funext i
    exact List.perm_singleton.mp (complexLanglandsParameter_perm (hπ i) (hds i)
      (isComplexLanglandsParameter_singleton_of_mem (π i) (d i) (hmem i)))
  subst ds
  refine ⟨U, hU, fun t v k => ?_⟩
  exact congrArg (fun A : InducedMap π t (permutedBlocks τ π) (permutedParameter τ t) =>
    (A.val v).val (Unitary.toUnits k)) (hPU t)

private theorem normalizedValue_one_apply {π : Blocks ℂ (singletons 2)} (a : ℂˣ)
    {σ : Equiv.Perm (Fin 2)} (hσ : σ = 1)
    (R : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (hR : IsNormalizedPresentation complexParameterSystem a σ π R)
    {s : Fin 2 → ℂ} (hs : R.IsRegularAt s) (f : inducedKFinite π s) :
    ((R.value s).val f).val = f.val := by
  subst σ
  have hA : IsNormalizedValue complexParameterSystem a 1 π s (R.value s) :=
    ⟨R, hR, hs, rfl⟩
  have h := normalizedValue_one complexParameterSystem a hA
  rw [h]
  rfl

private theorem openDense_inter {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U ∧ Dense U) (hV : IsOpen V ∧ Dense V) : IsOpen (U ∩ V) ∧ Dense (U ∩ V) :=
  ⟨hU.1.inter hV.1, hU.2.inter_of_isOpen_left hV.2 hU.1⟩

private theorem openDense_nonzero {g : (Fin 2 → ℂ) → ℂ}
    (hg : Differentiable ℂ g) (hne : ∃ t, g t ≠ 0) :
    IsOpen {t | g t ≠ 0} ∧ Dense {t | g t ≠ 0} :=
  ⟨isOpen_ne_fun hg.continuous continuous_const, dense_ne_zero_of_differentiable hg hne⟩

private theorem openDense_nonzero_swap {g : (Fin 2 → ℂ) → ℂ}
    (hg : Differentiable ℂ g) (hne : ∃ t, g t ≠ 0) :
    IsOpen {t | g (permutedParameter (B := singletons 2) τ t) ≠ 0} ∧
      Dense {t | g (permutedParameter (B := singletons 2) τ t) ≠ 0} := by
  have hθ : Differentiable ℂ (permutedParameter (B := singletons 2) τ) :=
    differentiable_pi.2 fun i => differentiable_apply ((Equiv.symm τ) i)
  obtain ⟨t, ht⟩ := hne
  have ht' : permutedParameter (B := singletons 2) τ (fun i => t (τ i)) = t :=
    funext fun j => congrArg t (Equiv.apply_symm_apply τ j)
  exact openDense_nonzero (hg.comp hθ) ⟨_, ht'.symm ▸ ht⟩

private theorem complexRankOne_nonreal (d : Fin 2 → ComplexCharacterData) :
    IsOpen {s | (complexRankOneDifference d s).im ≠ 0} ∧
      ({s | (complexRankOneDifference d s).im ≠ 0} : Set (Fin 2 → ℂ)).Nonempty := by
  have hc : Continuous fun t : Fin 2 → ℂ => (complexRankOneDifference d t).im :=
    Complex.continuous_im.comp
      ((((continuous_apply 0).sub (continuous_apply 1)).add continuous_const).sub continuous_const)
  refine ⟨isOpen_ne_fun hc continuous_const, ?_⟩
  let t : Fin 2 → ℂ := fun i => (if i = 0 then Complex.I else 0) - (d i).exponent
  have ht : complexRankOneDifference d t = Complex.I := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [complexRankOneDifference, t, h10]
    ring
  refine ⟨t, ?_⟩
  change (complexRankOneDifference d t).im ≠ 0
  rw [ht, Complex.I_im]
  exact one_ne_zero

/-- In `GL₂(ℂ)`, two successive normalized swaps of irreducible singleton blocks
compose to the identity meromorphically. -/
def ComplexRankOneInverseStatement : Prop :=
  ∀ (a : ℂˣ) (π : Blocks ℂ (singletons 2)),
    (∀ i, (π i).IsIrreducibleAdmissible) → NormalizedCocycleAt complexParameterSystem a τ τ π

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
theorem complexRankOneInverse : ComplexRankOneInverseStatement := by
  intro a π hπ P Q R hP hQ hR
  choose d hmem hχ using fun i => exists_complexCharacterData_of_block (π i) (hπ i)
  let π' : Blocks ℂ (singletons 2) := permutedBlocks (B := singletons 2) τ π
  have hπ' : ∀ i, (π' i).IsIrreducibleAdmissible := fun i => hπ (τ i)
  have hmem' : ∀ i, (fun g => (complexSingletonChar (d ∘ τ) i g : ℂ)) ∈ (π' i).space :=
    fun i => hmem (τ i)
  have hχ' : ∀ i (v : (π' i).KFinite) g,
      v.val g = (complexSingletonChar (d ∘ τ) i g : ℂ) * v.val 1 :=
    fun i => hχ (τ i)
  obtain ⟨U, hU, hPU⟩ := complexRankOne_normalized_witness a d hπ hmem P hP
  obtain ⟨V, hV, hQV⟩ := complexRankOne_normalized_witness a (d ∘ τ) hπ' hmem' Q hQ
  obtain ⟨w, m, r, hw⟩ := exists_row_weights d
  have hδ := complexRankOne_nonreal d
  have hD := openDense_inter
    (openDense_inter (openDense_nonzero P.den_differentiable P.den_ne_zero)
      (openDense_nonzero_swap Q.den_differentiable Q.den_ne_zero))
    (openDense_inter (openDense_nonzero R.den_differentiable R.den_ne_zero)
      (openDense_inter (openDense_nonzero U.den_differentiable U.den_ne_zero)
        (openDense_nonzero_swap V.den_differentiable V.den_ne_zero)))
  have hopen := hδ.1.inter hD.1
  have hne := hD.2.inter_open_nonempty _ hδ.1 hδ.2
  obtain ⟨s₀, hs₀⟩ := hne
  have hP₀ := hs₀.2.1.1
  have hQ₀ := hs₀.2.1.2
  let T := P.compPermuted Q (fun i => (hπ' i).2) hP₀ hQ₀
  have heq : ∀ s, R.den s • T.num s = T.den s • R.num s := by
    refine T.weighted_num_eq_of_nonempty_open R R.den_differentiable T.den_differentiable
      hopen ⟨s₀, hs₀⟩ ?_
    rintro s ⟨hδs, ⟨hPs, hQs⟩, hRs, hUs, hVs⟩
    have hδs' : (complexRankOneDifference (d ∘ τ) (permutedParameter τ s)).im ≠ 0 := by
      rw [complexRankOneDifference_swap, Complex.neg_im]
      exact neg_ne_zero.mpr hδs
    obtain ⟨f, hf⟩ := exists_complexRankOneRowVector π d hχ hmem w m r hw s
    obtain ⟨g, hg⟩ := exists_complexRankOneRowVector π' (d ∘ τ) hχ' hmem'
      w m (τ r) (row_weights_swap hw) (permutedParameter τ s)
    let c := complexRankOneNormalizedRowScalar a d s m r
    have hfg : (P.value s).val f = c • g := by
      apply complexRankOne_eq_of_compact hχ'
      intro k
      change ((P.value s).val f).val (Unitary.toUnits k) = c * g.val (Unitary.toUnits k)
      rw [normalizedValue_row a d hχ P U hU hPU hw hPs hUs hδs f hf k, hg]
    have hRval := normalizedValue_one_apply a (show τ * τ = 1 by simp) R hR hRs f
    have hrow : (Q.value (permutedParameter τ s)).val ((P.value s).val f) =
        (R.value s).val f := by
      apply complexRankOne_eq_of_compact (d := (d ∘ τ) ∘ τ) (fun i => hχ (τ (τ i)))
      intro k
      rw [hfg]
      let q := (Q.value (permutedParameter (B := singletons 2) τ s)).val
      change (q (c • g)).val (Unitary.toUnits k) = _
      calc
        _ = c * (q g).val (Unitary.toUnits k) :=
          congrArg (fun v => v.val (Unitary.toUnits k)) (q.map_smul c g)
        _ = c * (complexRankOneNormalizedRowScalar a (d ∘ τ) (permutedParameter τ s) m (τ r) *
            complexRankOneRowPower w m (τ (τ r)) k) :=
          congrArg (fun z => c * z) (normalizedValue_row (π := π') a (d ∘ τ) hχ' Q V hV hQV
            (row_weights_swap hw) hQs hVs hδs' g hg k)
        _ = _ := by
          rw [← mul_assoc, complexRankOneNormalizedRowScalar_swap a d s w m r hw,
            one_mul, show τ (τ r) = r from Equiv.apply_symm_apply τ r, hRval, hf]
    have hfne : f ≠ 0 := by
      obtain ⟨k, hk⟩ := complexRankOneRowPower_nonzero w m r
      intro hf0
      apply hk
      rw [← hf k, hf0]
      rfl
    let π'' := permutedBlocks (B := singletons 2) (τ * τ) π
    let s'' := permutedParameter (B := singletons 2) (τ * τ) s
    let W := HarishChandraPair.coefficientIntertwiners (inducedRep π s) (inducedLie π s)
      (inducedRep π'' s'') (inducedLie π'' s'')
    have hTW : (T.value s).val ∈ W := (T.value s).property
    have hRW : (R.value s).val ∈ W := (R.value s).property
    have hLW : (T.value s).val - (R.value s).val ∈ W :=
      W.sub_mem (x := (T.value s).val) (y := (R.value s).val) hTW hRW
    let L : InducedMap π s π'' s'' := ⟨_, hLW⟩
    have hker := isGKSubmodule_ker (π := π) (π' := π'') L
    have hK := complexRankOne_irreducible (π := π) d hχ hmem hδs
    have hmemK : f ∈ LinearMap.ker L.val := by
      rw [LinearMap.mem_ker]
      change ((P.compPermuted Q (fun i => (hπ' i).2) hP₀ hQ₀).value s).val f -
        (R.value s).val f = 0
      rw [P.compPermuted_value Q (fun i => (hπ' i).2) hP₀ hQ₀ s]
      exact sub_eq_zero.mpr hrow
    have htop : LinearMap.ker L.val = ⊤ := by
      rcases hK.2 _ hker.1 hker.2 with hbot | htop
      · rw [hbot, Submodule.mem_bot] at hmemK
        exact (hfne hmemK).elim
      · exact htop
    have hval : T.value s = R.value s := by
      apply Subtype.ext
      exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp htop)
    have hTs : T.IsRegularAt s := mul_ne_zero hPs hQs
    have hTnum : T.den s • T.value s = T.num s := by
      rw [MeromorphicFamily.value, smul_smul, mul_inv_cancel₀ hTs, one_smul]
    have hRnum : R.den s • R.value s = R.num s := by
      rw [MeromorphicFamily.value, smul_smul, mul_inv_cancel₀ hRs, one_smul]
    rw [← hTnum, ← hRnum, hval, smul_smul, smul_smul, mul_comm]
  exact fun s => congrArg Subtype.val (heq s)

end Langlands.NormalizedIntertwining.Archimedean
