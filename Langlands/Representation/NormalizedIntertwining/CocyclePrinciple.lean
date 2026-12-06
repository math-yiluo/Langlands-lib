import Langlands.Representation.NormalizedIntertwining.CocycleAnalytic
import Langlands.Representation.NormalizedIntertwining.CompactExtension

/-!
# Continuation of cocycle identities among rational families

A cleared identity `den₃(s) · Q(σs) ∘ P₁(s) = den₁(s) den_Q(σs) · P₃(s)` among the numerators
of rational families that holds for `s` in a nonempty open set holds for all `s`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Set

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}

private theorem compactRestriction_injective {B : BlockShape N} {π : Blocks.{uF, uV} T B}
    {s : Fin B.length → ℂ} :
    Function.Injective (compactRestriction (T := T) (B := B) (π := π) (s := s)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨q, hq, k, hk, rfl⟩ := exists_parabolic_mul_maximalCompact T B g
  have hzero : inducedEval f k = 0 := congrFun hf ⟨k, hk⟩
  change inducedEval f (((⟨q, hq⟩ : B.parabolic F.Carrier) : GeneralLinear N F.Carrier) * k) = 0
  rw [inducedEval_parabolic_mul, hzero, map_zero]

theorem IsEntireFamily.comp_clm {ι κ : Type} [Fintype ι] [Fintype κ] {W : Type*}
    [AddCommGroup W] [Module ℂ W] {E : (ι → ℂ) → W} (hE : IsEntireFamily E)
    (L : (κ → ℂ) →L[ℂ] (ι → ℂ)) : IsEntireFamily (fun t => E (L t)) := by
  obtain ⟨n, c, w, hc, h⟩ := hE
  exact ⟨n, fun l t => c l (L t), w, fun l => (hc l).comp_clm L, fun t => h (L t)⟩

namespace RationalFamily

variable {ι : Type} [Fintype ι] {B B' : BlockShape N} {π : Blocks.{uF, uV} T B}
  {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- The chart numerator of a rational family, applied to a fixed chart vector, is an entire
family of the parameter. -/
theorem isEntireFamily_chartNumerator (P : RationalFamily π π' θ θ') (v : CompactChart T B π) :
    IsEntireFamily (fun t => P.chartNumerator (parameterPoint T t) v) := by
  let := T.topology
  obtain ⟨n, b, w, h⟩ := P.chartNumerator_polynomial v
  exact ⟨n, fun l => regularEval T (b l), w, fun l => isEntire_regularEval T (b l),
    fun t => h ⟨parameterPoint T t, mem_univ _⟩⟩

/-- A chart numerator evaluated along a linear change of parameter, applied to an entire
family of chart vectors, is an entire family. -/
theorem isEntireFamily_chartNumerator_comp {κ : Type} [Fintype κ] {B'' : BlockShape N}
    {π'' : Blocks.{uF, uV} T B''} {θ₂ : (κ → ℂ) → Fin B'.length → ℂ}
    {θ₂' : (κ → ℂ) → Fin B''.length → ℂ} (Q : RationalFamily π' π'' θ₂ θ₂')
    (L : (ι → ℂ) →L[ℂ] (κ → ℂ)) {E : (ι → ℂ) → CompactChart T B' π'}
    (hE : IsEntireFamily E) :
    IsEntireFamily (fun t => Q.chartNumerator (parameterPoint T (L t)) (E t)) := by
  obtain ⟨n, c, w, hc, h⟩ := hE
  have heq : (fun t => Q.chartNumerator (parameterPoint T (L t)) (E t)) =
      fun t => ∑ l ∈ Finset.univ, c l t • Q.chartNumerator (parameterPoint T (L t)) (w l) := by
    funext t
    rw [h t, map_sum]
    simp only [map_smul]
  rw [heq]
  exact IsEntireFamily.sum _ fun l _ =>
    ((Q.isEntireFamily_chartNumerator (w l)).comp_clm L).smul (hc l)

end RationalFamily

variable {B : BlockShape N}

/-- The permuted parameter `s ↦ σs` as a continuous linear map. -/
def permutedParameterCLM (σ : Equiv.Perm (Fin B.length)) :
    (Fin B.length → ℂ) →L[ℂ] (Fin (permutedShape B σ).length → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (σ⁻¹ i)

theorem permutedParameterCLM_apply (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) :
    permutedParameterCLM σ s = permutedParameter σ s :=
  rfl

/-- **Continuation of composition identities.** Let `L : ℂ^m → ℂ^{m₂}` be linear, and let
`P₁` present a family `I(π, s) → I(π₂, L s)`, `Q` a family `I(π₂, s') → I(π₃, θ₃ s')` and
`P₃` a family `I(π, s) → I(π₃, θ₃ (L s))`. If the cleared identity
`den₃(s) · Q(L s) ∘ P₁(s) = den₁(s) den_Q(L s) · P₃(s)` among the numerators holds on a
nonempty open set of `s`, it holds for every `s`. -/
theorem comp_eq_of_eqOn_open {B₂ B₃ : BlockShape N} {π : Blocks.{uF, uV} T B}
    {π₂ : Blocks.{uF, uV} T B₂} {π₃ : Blocks.{uF, uV} T B₃}
    (L : (Fin B.length → ℂ) → Fin B₂.length → ℂ)
    (Lc : (Fin B.length → ℂ) →L[ℂ] (Fin B₂.length → ℂ)) (hL : ∀ s, Lc s = L s)
    {θ₃ : (Fin B₂.length → ℂ) → Fin B₃.length → ℂ}
    (P₁ : RationalFamily π π₂ id L) (Q : RationalFamily π₂ π₃ id θ₃)
    (P₃ : RationalFamily π π₃ id (fun s => θ₃ (L s)))
    {U : Set (Fin B.length → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hid : ∀ s ∈ U, P₃.denAt s • (Q.num (L s)).comp (P₁.num s) =
      (P₁.denAt s * Q.denAt (L s)) • P₃.num s)
    (s : Fin B.length → ℂ) :
    P₃.denAt s • (Q.num (L s)).comp (P₁.num s) = (P₁.denAt s * Q.denAt (L s)) • P₃.num s := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective
  let φ := compactRestriction f
  let E : (Fin B.length → ℂ) → CompactChart T B₃ π₃ := fun t =>
    P₃.denAt t • Q.chartNumerator (parameterPoint T (L t))
        (P₁.chartNumerator (parameterPoint T t) φ) -
      (P₁.denAt t * Q.denAt (L t)) • P₃.chartNumerator (parameterPoint T t) φ
  have hE : IsEntireFamily E := by
    have hX := Q.isEntireFamily_chartNumerator_comp Lc (P₁.isEntireFamily_chartNumerator φ)
    have ha : IsEntire (fun t => P₃.denAt t) := isEntire_regularEval T P₃.den
    have hb : IsEntire (fun t => P₁.denAt t * Q.denAt (Lc t)) :=
      (isEntire_regularEval T P₁.den).mul ((isEntire_regularEval T Q.den).comp_clm Lc)
    have := (hX.smul ha).sub ((P₃.isEntireFamily_chartNumerator φ).smul hb)
    simp only [hL] at this
    exact this
  have key : ∀ (t : Fin B.length → ℂ) (g : induced T B π t), compactRestriction g = φ →
      E t = compactRestriction ((P₃.denAt t • (Q.num (L t)).comp (P₁.num t)) g) -
        compactRestriction (((P₁.denAt t * Q.denAt (L t)) • P₃.num t) g) := by
    intro t g hg
    have h1 : compactRestriction (P₁.num t g) = P₁.chartNumerator (parameterPoint T t) φ := by
      rw [P₁.chart, hg]
    have h2 : compactRestriction (Q.num (L t) (P₁.num t g)) =
        Q.chartNumerator (parameterPoint T (L t)) (P₁.chartNumerator (parameterPoint T t) φ) := by
      rw [Q.chart, h1]
    have h3 : compactRestriction (P₃.num t g) = P₃.chartNumerator (parameterPoint T t) φ := by
      rw [P₃.chart, hg]
    rw [Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.smul_apply,
      Representation.IntertwiningMap.comp_apply, map_smul, map_smul, h2, h3]
  have hzero : ∀ t ∈ U, E t = 0 := by
    intro t ht
    rw [key t (extendParameter f t) (compactRestriction_extendParameter f t), hid t ht, sub_self]
  have h := hE.eq_zero_of_eqOn_open hU hne hzero s
  rw [key s f rfl, sub_eq_zero] at h
  exact h

set_option maxHeartbeats 4000000 in
/-- **Continuation of the cocycle identity.** For rational families `P₁` of
`I(π, s) → I(σπ, σs)`, `Q` of `I(σπ, s') → I(σ'σπ, σ's')` and `P₃` of
`I(π, s) → I(σ'σπ, σ'σs)`, the cleared cocycle identity among the numerators holds at every
`s` once it holds on a nonempty open set of `s`. -/
theorem cocycle_of_eqOn_open {π : Blocks.{uF, uV} T B} (σ σ' : Equiv.Perm (Fin B.length))
    (P₁ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) σ' (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) σ'))
    (P₃ : RationalFamily π (permutedBlocks (σ' * σ) π) id (permutedParameter (σ' * σ)))
    {U : Set (Fin B.length → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hid : ∀ s ∈ U, P₃.denAt s • (Q.num (permutedParameter σ s)).comp (P₁.num s) =
      (P₁.denAt s * Q.denAt (permutedParameter σ s)) • P₃.num s)
    (s : Fin B.length → ℂ) :
    P₃.denAt s • (Q.num (permutedParameter σ s)).comp (P₁.num s) =
      (P₁.denAt s * Q.denAt (permutedParameter σ s)) • P₃.num s :=
  comp_eq_of_eqOn_open (permutedParameter σ) (permutedParameterCLM σ) (fun _ => rfl)
    P₁ Q P₃ hU hne hid s

/-! ### Values at regular points and composition chains -/

section Chains

variable {B₁ B₂ B₃ B₄ : BlockShape N} {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂}
  {π₃ : Blocks.{uF, uV} T B₃} {π₄ : Blocks.{uF, uV} T B₄}

/-- At points where all three presentations are regular, a cleared composition identity is an
identity of values. -/
theorem value_comp_of_cleared {L : (Fin B₁.length → ℂ) → Fin B₂.length → ℂ}
    {θ : (Fin B₂.length → ℂ) → Fin B₃.length → ℂ} {P₁ : RationalFamily π₁ π₂ id L}
    {Q : RationalFamily π₂ π₃ id θ} {P₃ : RationalFamily π₁ π₃ id (fun s => θ (L s))}
    {s : Fin B₁.length → ℂ} (h1 : P₁.IsRegularAt s) (h2 : Q.IsRegularAt (L s))
    (h3 : P₃.IsRegularAt s)
    (h : P₃.denAt s • (Q.num (L s)).comp (P₁.num s) = (P₁.denAt s * Q.denAt (L s)) • P₃.num s) :
    (Q.value (L s)).comp (P₁.value s) = P₃.value s := by
  have h1' : P₁.denAt s ≠ 0 := h1
  have h2' : Q.denAt (L s) ≠ 0 := h2
  have h3' : P₃.denAt s ≠ 0 := h3
  unfold RationalFamily.value
  rw [Representation.IntertwiningMap.smul_comp, Representation.IntertwiningMap.comp_smul,
    smul_smul]
  have h' : (Q.num (L s)).comp (P₁.num s) =
      (P₃.denAt s)⁻¹ • ((P₁.denAt s * Q.denAt (L s)) • P₃.num s) := by
    rw [← h, smul_smul, inv_mul_cancel₀ h3', one_smul]
  rw [h', smul_smul, smul_smul]
  congr 1
  field_simp

/-- At points where all three presentations are regular, an identity of values gives the
cleared composition identity. -/
theorem cleared_of_value_comp {L : (Fin B₁.length → ℂ) → Fin B₂.length → ℂ}
    {θ : (Fin B₂.length → ℂ) → Fin B₃.length → ℂ} {P₁ : RationalFamily π₁ π₂ id L}
    {Q : RationalFamily π₂ π₃ id θ} {P₃ : RationalFamily π₁ π₃ id (fun s => θ (L s))}
    {s : Fin B₁.length → ℂ} (h1 : P₁.IsRegularAt s) (h2 : Q.IsRegularAt (L s))
    (h3 : P₃.IsRegularAt s) (h : (Q.value (L s)).comp (P₁.value s) = P₃.value s) :
    P₃.denAt s • (Q.num (L s)).comp (P₁.num s) = (P₁.denAt s * Q.denAt (L s)) • P₃.num s := by
  have h1' : P₁.denAt s ≠ 0 := h1
  have h2' : Q.denAt (L s) ≠ 0 := h2
  have h3' : P₃.denAt s ≠ 0 := h3
  unfold RationalFamily.value at h
  rw [Representation.IntertwiningMap.smul_comp, Representation.IntertwiningMap.comp_smul,
    smul_smul] at h
  have key : (Q.num (L s)).comp (P₁.num s) =
      ((Q.denAt (L s) * P₁.denAt s) * (P₃.denAt s)⁻¹) • P₃.num s := by
    have h'' := congrArg (fun A => (Q.denAt (L s) * P₁.denAt s) • A) h
    simp only [smul_smul] at h''
    rw [show Q.denAt (L s) * P₁.denAt s * ((Q.denAt (L s))⁻¹ * (P₁.denAt s)⁻¹) = 1 by
      field_simp, one_smul] at h''
    exact h''
  rw [key, smul_smul]
  congr 1
  field_simp

/-- The parameters where a presentation, precomposed with a surjective linear map of
parameters, is regular form a dense open set. -/
theorem isOpen_dense_regular {ι κ : Type} [Fintype ι] [Fintype κ] {B B' : BlockShape N}
    {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
    {θ' : (ι → ℂ) → Fin B'.length → ℂ} (P : RationalFamily π π' θ θ')
    (L : (κ → ℂ) → ι → ℂ) (Lc : (κ → ℂ) →L[ℂ] (ι → ℂ)) (hL : ∀ s, Lc s = L s)
    (hs : Function.Surjective L) :
    IsOpen {s | P.IsRegularAt (L s)} ∧ Dense {s | P.IsRegularAt (L s)} := by
  have hset : {s | P.IsRegularAt (L s)} = {s | regularEval T P.den (Lc s) ≠ 0} := by
    ext s
    simp only [mem_ofPred_eq, hL]
    rfl
  have he : IsEntire (fun s => regularEval T P.den (Lc s)) :=
    (isEntire_regularEval T P.den).comp_clm Lc
  rw [hset]
  refine ⟨he.isOpen_ne_zero, he.dense_ne_zero ?_⟩
  obtain ⟨t, ht⟩ := P.den_ne_zero
  obtain ⟨s, rfl⟩ := hs t
  exact ⟨s, by rw [hL]; exact ht⟩

theorem isOpen_dense_inter {X : Type*} [TopologicalSpace X] {s t : Set X}
    (hs : IsOpen s ∧ Dense s) (ht : IsOpen t ∧ Dense t) : IsOpen (s ∩ t) ∧ Dense (s ∩ t) :=
  ⟨hs.1.inter ht.1, hs.2.inter_of_isOpen_left ht.2 hs.1⟩

/-- The six presentations of a chain `π₁ → π₂ → π₃ → π₄` of families along linear
surjective parameter maps `L₁`, `L₂` (and any `L₃`), with `D ~ B ∘ A`, `E ~ C ∘ B`, and
`G ~ C ∘ B ∘ A`, are regular simultaneously on a dense open set. -/
theorem isOpen_dense_chainRegular (L₁ : (Fin B₁.length → ℂ) → Fin B₂.length → ℂ)
    (L₁c : (Fin B₁.length → ℂ) →L[ℂ] (Fin B₂.length → ℂ)) (hL₁ : ∀ s, L₁c s = L₁ s)
    (hs₁ : Function.Surjective L₁) (L₂ : (Fin B₂.length → ℂ) → Fin B₃.length → ℂ)
    (L₂c : (Fin B₂.length → ℂ) →L[ℂ] (Fin B₃.length → ℂ)) (hL₂ : ∀ s, L₂c s = L₂ s)
    (hs₂ : Function.Surjective L₂) {L₃ : (Fin B₃.length → ℂ) → Fin B₄.length → ℂ}
    (A : RationalFamily π₁ π₂ id L₁) (Bf : RationalFamily π₂ π₃ id L₂)
    (C : RationalFamily π₃ π₄ id L₃) (D : RationalFamily π₁ π₃ id (fun s => L₂ (L₁ s)))
    (E : RationalFamily π₂ π₄ id (fun s => L₃ (L₂ s)))
    (G : RationalFamily π₁ π₄ id (fun s => L₃ (L₂ (L₁ s)))) :
    IsOpen {s | A.IsRegularAt s ∧ Bf.IsRegularAt (L₁ s) ∧ C.IsRegularAt (L₂ (L₁ s)) ∧
        D.IsRegularAt s ∧ E.IsRegularAt (L₁ s) ∧ G.IsRegularAt s} ∧
      Dense {s | A.IsRegularAt s ∧ Bf.IsRegularAt (L₁ s) ∧ C.IsRegularAt (L₂ (L₁ s)) ∧
        D.IsRegularAt s ∧ E.IsRegularAt (L₁ s) ∧ G.IsRegularAt s} := by
  have h12 : ∀ s, (L₂c.comp L₁c) s = L₂ (L₁ s) := fun s => by
    rw [ContinuousLinearMap.comp_apply, hL₁, hL₂]
  have hA := isOpen_dense_regular A id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hB := isOpen_dense_regular Bf L₁ L₁c hL₁ hs₁
  have hC := isOpen_dense_regular C (fun s => L₂ (L₁ s)) (L₂c.comp L₁c) h12 (hs₂.comp hs₁)
  have hD := isOpen_dense_regular D id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hE := isOpen_dense_regular E L₁ L₁c hL₁ hs₁
  have hG := isOpen_dense_regular G id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have h := isOpen_dense_inter hA (isOpen_dense_inter hB (isOpen_dense_inter hC
    (isOpen_dense_inter hD (isOpen_dense_inter hE hG))))
  exact h

/-- **Associativity of chains, first form.** If `D ~ B ∘ A`, `E ~ C ∘ B` and `G ~ E ∘ A` as
cleared identities, then `G ~ C ∘ D`. -/
theorem chain_comp_of_right (L₁ : (Fin B₁.length → ℂ) → Fin B₂.length → ℂ)
    (L₁c : (Fin B₁.length → ℂ) →L[ℂ] (Fin B₂.length → ℂ)) (hL₁ : ∀ s, L₁c s = L₁ s)
    (hs₁ : Function.Surjective L₁) (L₂ : (Fin B₂.length → ℂ) → Fin B₃.length → ℂ)
    (L₂c : (Fin B₂.length → ℂ) →L[ℂ] (Fin B₃.length → ℂ)) (hL₂ : ∀ s, L₂c s = L₂ s)
    (hs₂ : Function.Surjective L₂) {L₃ : (Fin B₃.length → ℂ) → Fin B₄.length → ℂ}
    (A : RationalFamily π₁ π₂ id L₁) (Bf : RationalFamily π₂ π₃ id L₂)
    (C : RationalFamily π₃ π₄ id L₃) (D : RationalFamily π₁ π₃ id (fun s => L₂ (L₁ s)))
    (E : RationalFamily π₂ π₄ id (fun s => L₃ (L₂ s)))
    (G : RationalFamily π₁ π₄ id (fun s => L₃ (L₂ (L₁ s))))
    (hABD : ∀ s, D.denAt s • (Bf.num (L₁ s)).comp (A.num s) =
      (A.denAt s * Bf.denAt (L₁ s)) • D.num s)
    (hBCE : ∀ s, E.denAt s • (C.num (L₂ s)).comp (Bf.num s) =
      (Bf.denAt s * C.denAt (L₂ s)) • E.num s)
    (hAEG : ∀ s, G.denAt s • (E.num (L₁ s)).comp (A.num s) =
      (A.denAt s * E.denAt (L₁ s)) • G.num s)
    (s : Fin B₁.length → ℂ) :
    G.denAt s • (C.num (L₂ (L₁ s))).comp (D.num s) =
      (D.denAt s * C.denAt (L₂ (L₁ s))) • G.num s := by
  obtain ⟨hWo, hWd⟩ := isOpen_dense_chainRegular L₁ L₁c hL₁ hs₁ L₂ L₂c hL₂ hs₂ A Bf C D E G
  have h12 : ∀ s, (L₂c.comp L₁c) s = L₂ (L₁ s) := fun s => by
    rw [ContinuousLinearMap.comp_apply, hL₁, hL₂]
  refine comp_eq_of_eqOn_open (fun s => L₂ (L₁ s)) (L₂c.comp L₁c) h12 D C G hWo hWd.nonempty
    ?_ s
  rintro t ⟨hA, hB, hC, hD, hE, hG⟩
  apply cleared_of_value_comp hD hC hG
  have vABD := value_comp_of_cleared (P₁ := A) (Q := Bf) (P₃ := D) hA hB hD (hABD t)
  have vBCE := value_comp_of_cleared (P₁ := Bf) (Q := C) (P₃ := E) hB hC hE (hBCE (L₁ t))
  have vAEG := value_comp_of_cleared (P₁ := A) (Q := E) (P₃ := G) hA hE hG (hAEG t)
  rw [← vABD, ← vAEG, ← vBCE]
  rfl

/-- **Associativity of chains, second form.** If `D ~ B ∘ A`, `E ~ C ∘ B` and `G ~ C ∘ D` as
cleared identities, then `G ~ E ∘ A`. -/
theorem chain_comp_of_left (L₁ : (Fin B₁.length → ℂ) → Fin B₂.length → ℂ)
    (L₁c : (Fin B₁.length → ℂ) →L[ℂ] (Fin B₂.length → ℂ)) (hL₁ : ∀ s, L₁c s = L₁ s)
    (hs₁ : Function.Surjective L₁) (L₂ : (Fin B₂.length → ℂ) → Fin B₃.length → ℂ)
    (L₂c : (Fin B₂.length → ℂ) →L[ℂ] (Fin B₃.length → ℂ)) (hL₂ : ∀ s, L₂c s = L₂ s)
    (hs₂ : Function.Surjective L₂) {L₃ : (Fin B₃.length → ℂ) → Fin B₄.length → ℂ}
    (A : RationalFamily π₁ π₂ id L₁) (Bf : RationalFamily π₂ π₃ id L₂)
    (C : RationalFamily π₃ π₄ id L₃) (D : RationalFamily π₁ π₃ id (fun s => L₂ (L₁ s)))
    (E : RationalFamily π₂ π₄ id (fun s => L₃ (L₂ s)))
    (G : RationalFamily π₁ π₄ id (fun s => L₃ (L₂ (L₁ s))))
    (hABD : ∀ s, D.denAt s • (Bf.num (L₁ s)).comp (A.num s) =
      (A.denAt s * Bf.denAt (L₁ s)) • D.num s)
    (hBCE : ∀ s, E.denAt s • (C.num (L₂ s)).comp (Bf.num s) =
      (Bf.denAt s * C.denAt (L₂ s)) • E.num s)
    (hDCG : ∀ s, G.denAt s • (C.num (L₂ (L₁ s))).comp (D.num s) =
      (D.denAt s * C.denAt (L₂ (L₁ s))) • G.num s)
    (s : Fin B₁.length → ℂ) :
    G.denAt s • (E.num (L₁ s)).comp (A.num s) = (A.denAt s * E.denAt (L₁ s)) • G.num s := by
  obtain ⟨hWo, hWd⟩ := isOpen_dense_chainRegular L₁ L₁c hL₁ hs₁ L₂ L₂c hL₂ hs₂ A Bf C D E G
  refine comp_eq_of_eqOn_open (θ₃ := fun s => L₃ (L₂ s)) L₁ L₁c hL₁ A E G hWo hWd.nonempty
    ?_ s
  rintro t ⟨hA, hB, hC, hD, hE, hG⟩
  apply cleared_of_value_comp hA hE hG
  have vABD := value_comp_of_cleared (P₁ := A) (Q := Bf) (P₃ := D) hA hB hD (hABD t)
  have vBCE := value_comp_of_cleared (P₁ := Bf) (Q := C) (P₃ := E) hB hC hE (hBCE (L₁ t))
  have vDCG := value_comp_of_cleared (P₁ := D) (Q := C) (P₃ := G) hD hC hG (hDCG t)
  rw [← vDCG, ← vABD, ← vBCE]
  rfl

end Chains

end Langlands.NormalizedIntertwining
