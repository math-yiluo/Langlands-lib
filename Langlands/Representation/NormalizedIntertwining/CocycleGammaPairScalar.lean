import Langlands.Representation.NormalizedIntertwining.CocycleGammaTelescope
import Langlands.Representation.NormalizedIntertwining.CocycleGammaComposition

/-! # The gamma composition of a block pair on a dense open set -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Set Polynomial RankinSelberg

universe uF uV

section GammaNonzero

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance (n : ℕ) : IsTopologicalGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup n

/-- A block-pair gamma factor is a nonzero rational function. -/
theorem isBlockPairGammaFactor_ne_zero
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ} {n t : ℕ}
    {A : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {D : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)} {G : RationalFunctions}
    (h : IsBlockPairGammaFactor.{uF, uV} F ψ ν A D G) : G ≠ 0 := by
  cases n with
  | zero => exact False.elim h
  | succ n =>
    cases t with
    | zero => exact False.elim h
    | succ t => exact IsLanglandsPairGammaFactor.ne_zero h

end GammaNonzero

section Algebra

variable {G : Type*} [Monoid G] {V₀ V₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀]
  [AddCommGroup V₁] [Module ℂ V₁] {ρ₀ : Representation ℂ G V₀} {ρ₁ : Representation ℂ G V₁}

/-- If `c · X = ι` and `c a = b ≠ 0`, then `X = (a / b) · ι`. -/
theorem intertwining_eq_div_smul_of_smul_eq {X ι R : ρ₀.IntertwiningMap ρ₁} {a b c : ℂ}
    (hc : c * a = b) (hb : b ≠ 0) (hX : c • X = ι) (hR : R = (a / b) • ι) : X = R := by
  subst hR hX
  rw [smul_smul, show a / b * c = 1 by
    rw [← hc, div_mul_eq_mul_div, mul_comm a c, div_self (hc ▸ hb)], one_smul]

/-- If `X = (a / b) · ι` with `c a = b` and `b ≠ 0`, then `c · X = ι`. -/
theorem intertwining_smul_eq_of_eq_div_smul {X ι : ρ₀.IntertwiningMap ρ₁} {a b c : ℂ}
    (hc : c * a = b) (hb : b ≠ 0) (hX : X = (a / b) • ι) : c • X = ι := by
  subst hX
  rw [smul_smul, show c * (a / b) = 1 by rw [mul_div_assoc', hc, div_self hb], one_smul]

end Algebra

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N}

/-- For a nonzero polynomial `P` and distinct indices `i, j`, the value
`P(q^{-(s_i - s_j)})` is nonzero on a dense open set of parameters. -/
theorem isOpen_dense_eval_pair_ne_zero (T : F.TopologicalData) {m : ℕ} {i j : Fin m}
    (hij : i ≠ j) {P : ℂ[X]} (hP : P ≠ 0) :
    IsOpen {s : Fin m → ℂ | P.eval (spectralPoint T.residueCardinality (s i - s j)) ≠ 0} ∧
      Dense {s : Fin m → ℂ | P.eval (spectralPoint T.residueCardinality (s i - s j)) ≠ 0} := by
  have he : ∀ s : Fin m → ℂ, regularEval T (aeval (pairRegular T i j 1) P) s =
      P.eval (spectralPoint T.residueCardinality (s i - s j)) := fun s => by
    rw [regularEval_aeval, regularEval_pairRegular, zpow_one]
  have hset : {s : Fin m → ℂ | P.eval (spectralPoint T.residueCardinality (s i - s j)) ≠ 0} =
      {s | regularEval T (aeval (pairRegular T i j 1) P) s ≠ 0} := by
    ext s
    change _ ≠ 0 ↔ _ ≠ 0
    rw [he]
  rw [hset]
  refine ⟨(isEntire_regularEval T _).isOpen_ne_zero,
    (isEntire_regularEval T _).dense_ne_zero ?_⟩
  obtain ⟨x, hx⟩ := exists_eval_spectralPoint_ne_zero T hP
  refine ⟨Pi.single i (x : ℂ), ?_⟩
  rw [he, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, sub_zero]
  exact hx

set_option maxHeartbeats 8000000 in
/-- **Continuation of the gamma composition.** The gamma composition relation for the
exchange of two distinct blocks, which holds on some nonempty open set of parameters, holds
on a dense open set: there the composite of the two opposite self-dual unnormalized
intertwiners is the identity after multiplication by the product of the two gamma values. -/
theorem inverseScalarOn_of_gammaComposition
    (hM : UnnormalizedPresentationExistence.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {i j : Fin B.length} (hij : i ≠ j)
    (hG : GammaCompositionFor.{uF, uV} F ψ ν π i j) {G₁ G₂ : RationalFunctions}
    (hG₁ : letI := F.canonicalTopologicalData.topology
      IsBlockPairGammaFactor.{uF, uV} F ψ ν (π i) (contragredientBlock π j) G₁)
    (hG₂ : letI := F.canonicalTopologicalData.topology
      IsBlockPairGammaFactor.{uF, uV} F ψ ν (π j) (contragredientBlock π i) G₂) :
    InverseScalarOn (ν := ν) (Equiv.swap i j) (Equiv.swap i j) (Equiv.swap_mul_self i j) π
      (fun s => RatFunc.eval (RingHom.id ℂ)
          (spectralPoint F.canonicalTopologicalData.residueCardinality (s j - s i)) G₂ *
        RatFunc.eval (RingHom.id ℂ)
          (spectralPoint F.canonicalTopologicalData.residueCardinality (s i - s j)) G₁) := by
  intro M₁ M₂ hM₁ hM₂
  obtain ⟨U, hUo, hUne, hU⟩ := hG M₁ M₂ hM₁ hM₂ G₁ G₂ hG₁ hG₂
  obtain ⟨E, hE⟩ := hM p F ψ ν N B π hπ (Equiv.swap i j * Equiv.swap i j)
  have hσσ : Equiv.swap i j * Equiv.swap i j = 1 := Equiv.swap_mul_self i j
  have hEall := unnormalized_value_of_eq_one (ν := ν) hσσ E hE
  let T := F.canonicalTopologicalData
  let a : RegularFunction T (Fin B.length) :=
    aeval (pairRegular T j i 1) G₂.denom * aeval (pairRegular T i j 1) G₁.denom
  let b : RegularFunction T (Fin B.length) :=
    aeval (pairRegular T j i 1) G₂.num * aeval (pairRegular T i j 1) G₁.num
  have ha : ∀ s, regularEval T a s =
      G₂.denom.eval (spectralPoint T.residueCardinality (s j - s i)) *
        G₁.denom.eval (spectralPoint T.residueCardinality (s i - s j)) := fun s => by
    simp only [a, regularEval_mul, regularEval_aeval, regularEval_pairRegular, zpow_one]
  have hb : ∀ s, regularEval T b s =
      G₂.num.eval (spectralPoint T.residueCardinality (s j - s i)) *
        G₁.num.eval (spectralPoint T.residueCardinality (s i - s j)) := fun s => by
    simp only [b, regularEval_mul, regularEval_aeval, regularEval_pairRegular, zpow_one]
  have hc : ∀ s, regularEval T a s ≠ 0 →
      (RatFunc.eval (RingHom.id ℂ) (spectralPoint T.residueCardinality (s j - s i)) G₂ *
        RatFunc.eval (RingHom.id ℂ) (spectralPoint T.residueCardinality (s i - s j)) G₁) *
          regularEval T a s = regularEval T b s := fun s hs => by
    rw [ha] at hs ⊢
    rw [hb]
    change (G₂.num.eval _ / G₂.denom.eval _ * (G₁.num.eval _ / G₁.denom.eval _)) * _ = _
    rw [div_mul_div_comm, div_mul_cancel₀ _ hs]
  have hA := isOpen_dense_inter (isOpen_dense_eval_pair_ne_zero T hij.symm
    (RatFunc.denom_ne_zero G₂)) (isOpen_dense_eval_pair_ne_zero T hij (RatFunc.denom_ne_zero G₁))
  have hBn := isOpen_dense_inter
    (isOpen_dense_eval_pair_ne_zero T hij.symm
      (RatFunc.num_ne_zero (isBlockPairGammaFactor_ne_zero F hG₂)))
    (isOpen_dense_eval_pair_ne_zero T hij
      (RatFunc.num_ne_zero (isBlockPairGammaFactor_ne_zero F hG₁)))
  have hAs : ∀ s, G₂.denom.eval (spectralPoint T.residueCardinality (s j - s i)) ≠ 0 ∧
      G₁.denom.eval (spectralPoint T.residueCardinality (s i - s j)) ≠ 0 →
        regularEval T a s ≠ 0 := fun s hs => by
    rw [ha]
    exact mul_ne_zero hs.1 hs.2
  have hBs : ∀ s, G₂.num.eval (spectralPoint T.residueCardinality (s j - s i)) ≠ 0 ∧
      G₁.num.eval (spectralPoint T.residueCardinality (s i - s j)) ≠ 0 →
        regularEval T b s ≠ 0 := fun s hs => by
    rw [hb]
    exact mul_ne_zero hs.1 hs.2
  have hR : ∃ t, regularEval T (b * E.den) t ≠ 0 := by
    obtain ⟨t, ht⟩ := hBn.2.nonempty
    exact ⟨t, by rw [regularEval_mul]; exact mul_ne_zero (hBs t ht) (hEall t).1⟩
  let R := E.rescale b a hR
  have hRv : ∀ s, regularEval T b s ≠ 0 →
      R.IsRegularAt s ∧ R.value s = (regularEval T a s / regularEval T b s) • E.value s :=
    fun s hs => by
    have hEs : E.denAt s ≠ 0 := (hEall s).1
    refine ⟨?_, ?_⟩
    · change R.denAt s ≠ 0
      rw [RationalFamily.rescale_denAt]
      exact mul_ne_zero hs hEs
    · unfold RationalFamily.value
      rw [RationalFamily.rescale_denAt, RationalFamily.rescale_num, smul_smul, smul_smul]
      congr 1
      field_simp
      exact mul_div_cancel_right₀ _ hs
  have hreg₁ := isOpen_dense_regular M₁ id (ContinuousLinearMap.id ℂ _) (fun _ => rfl)
    Function.surjective_id
  have hreg₂ := isOpen_dense_regular M₂ (permutedParameter (Equiv.swap i j))
    (permutedParameterCLM (Equiv.swap i j)) (fun _ => rfl)
    (permutedParameter_surjective (Equiv.swap i j))
  have hd := isOpen_dense_inter (isOpen_dense_inter hreg₁ hreg₂) (isOpen_dense_inter hA hBn)
  have hne := hd.2.inter_open_nonempty U hUo hUne
  have hcl : ∀ s, R.denAt s • (M₂.num (permutedParameter (Equiv.swap i j) s)).comp (M₁.num s) =
      (M₁.denAt s * M₂.denAt (permutedParameter (Equiv.swap i j) s)) • R.num s := by
    refine comp_eq_of_eqOn_open (permutedParameter (Equiv.swap i j))
      (permutedParameterCLM (Equiv.swap i j)) (fun _ => rfl) M₁ M₂ R (hd.1.inter hUo) ?_ ?_
    · obtain ⟨s, hs₁, hs₂⟩ := hne
      exact ⟨s, hs₂, hs₁⟩
    · rintro s ⟨⟨⟨hs₁, hs₂⟩, hsa, hsb⟩, hsU⟩
      obtain ⟨hRs, hRsv⟩ := hRv s (hBs s hsb)
      refine cleared_of_value_comp hs₁ hs₂ hRs ?_
      exact intertwining_eq_div_smul_of_smul_eq (hc s (hAs s hsa)) (hBs s hsb)
        (hU s hsU hs₁ hs₂) (hRsv.trans (congrArg _ (hEall s).2))
  refine ⟨_, hd.1, hd.2, ?_⟩
  rintro s ⟨⟨hs₁, hs₂⟩, hsa, hsb⟩
  obtain ⟨hRs, hRsv⟩ := hRv s (hBs s hsb)
  refine ⟨hs₁, hs₂, ?_⟩
  have hV := value_comp_of_cleared hs₁ hs₂ hRs (hcl s)
  exact intertwining_smul_eq_of_eq_div_smul (hc s (hAs s hsa)) (hBs s hsb)
    (hV.trans (hRsv.trans (congrArg _ (hEall s).2)))

set_option maxHeartbeats 8000000 in
/-- **The inverse relation at every regular parameter.** Let `ρσ = 1`, and let `a` and `b` be
regular functions, neither identically zero, with `c(s) a(s) = b(s)` wherever `a(s) ≠ 0`.
If `c(s) · M(ρ, σπ, σs) ∘ M(σ, π, s)` is the identity on a dense open set (`InverseScalarOn`),
then `b(s) · M(ρ, σπ, σs) ∘ M(σ, π, s) = a(s) · id` at every `s` where both self-dual
presentations are regular. -/
theorem smul_comp_eq_of_inverseScalarOn
    (hM : UnnormalizedPresentationExistence.{uF, uV})
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ ρ : Equiv.Perm (Fin B.length)} (h : ρ * σ = 1) {c : (Fin B.length → ℂ) → ℂ}
    (H : InverseScalarOn (ν := ν) σ ρ h π c)
    (a b : RegularFunction F.canonicalTopologicalData (Fin B.length))
    (ha : ∃ t, regularEval F.canonicalTopologicalData a t ≠ 0)
    (hb : ∃ t, regularEval F.canonicalTopologicalData b t ≠ 0)
    (hc : ∀ s, regularEval F.canonicalTopologicalData a s ≠ 0 →
      c s * regularEval F.canonicalTopologicalData a s = regularEval F.canonicalTopologicalData b s)
    (P : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (Q : RationalFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) ρ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) ρ))
    (hP : IsSelfDualUnnormalizedPresentation F ψ ν σ π P)
    (hQ : IsSelfDualUnnormalizedPresentation F ψ ν (B := permutedShape B σ) ρ
      (permutedBlocks σ π) Q)
    (s : Fin B.length → ℂ) (hs₁ : P.IsRegularAt s)
    (hs₂ : Q.IsRegularAt (permutedParameter σ s)) :
    regularEval F.canonicalTopologicalData b s •
        (Q.value (permutedParameter σ s)).comp (P.value s) =
      regularEval F.canonicalTopologicalData a s • inducedIdentity π s h := by
  let T := F.canonicalTopologicalData
  obtain ⟨E, hE⟩ := hM p F ψ ν N B π hπ (ρ * σ)
  have hEall := unnormalized_value_of_eq_one (ν := ν) h E hE
  have hR : ∃ t, regularEval T (b * E.den) t ≠ 0 := by
    obtain ⟨t, ht⟩ := hb
    exact ⟨t, by rw [regularEval_mul]; exact mul_ne_zero ht (hEall t).1⟩
  let R := E.rescale b a hR
  have hRreg : ∀ t, regularEval T b t ≠ 0 → R.IsRegularAt t := fun t ht => by
    change R.denAt t ≠ 0
    rw [RationalFamily.rescale_denAt]
    exact mul_ne_zero ht (hEall t).1
  have hRv : ∀ t, regularEval T b t ≠ 0 →
      R.value t = (regularEval T a t / regularEval T b t) • E.value t := fun t ht => by
    have hEt : E.denAt t ≠ 0 := (hEall t).1
    unfold RationalFamily.value
    rw [RationalFamily.rescale_denAt, RationalFamily.rescale_num, smul_smul, smul_smul]
    congr 1
    field_simp
    exact mul_div_cancel_right₀ _ ht
  obtain ⟨W, hWo, hWd, hW⟩ := H P Q hP hQ
  have hA : IsOpen {t | regularEval T a t ≠ 0} ∧ Dense {t | regularEval T a t ≠ 0} :=
    ⟨(isEntire_regularEval T a).isOpen_ne_zero, (isEntire_regularEval T a).dense_ne_zero ha⟩
  have hB : IsOpen {t | regularEval T b t ≠ 0} ∧ Dense {t | regularEval T b t ≠ 0} :=
    ⟨(isEntire_regularEval T b).isOpen_ne_zero, (isEntire_regularEval T b).dense_ne_zero hb⟩
  have hd := isOpen_dense_inter ⟨hWo, hWd⟩ (isOpen_dense_inter hA hB)
  have hcl : ∀ t, R.denAt t • (Q.num (permutedParameter σ t)).comp (P.num t) =
      (P.denAt t * Q.denAt (permutedParameter σ t)) • R.num t := by
    refine comp_eq_of_eqOn_open (permutedParameter σ) (permutedParameterCLM σ) (fun _ => rfl)
      P Q R hd.1 hd.2.nonempty ?_
    rintro t ⟨htW, hta, htb⟩
    obtain ⟨ht₁, ht₂, ht₃⟩ := hW t htW
    refine cleared_of_value_comp ht₁ ht₂ (hRreg t htb) ?_
    exact intertwining_eq_div_smul_of_smul_eq (hc t hta) htb ht₃
      ((hRv t htb).trans (congrArg _ (hEall t).2))
  -- Divide the cleared identity at `s` by the nonzero denominators.
  have hPs : P.denAt s ≠ 0 := hs₁
  have hQs : Q.denAt (permutedParameter σ s) ≠ 0 := hs₂
  have hEs : E.denAt s ≠ 0 := (hEall s).1
  have hcls := hcl s
  rw [RationalFamily.rescale_denAt, RationalFamily.rescale_num, smul_smul] at hcls
  have hEnum : E.num s = E.denAt s • inducedIdentity π s h := by
    have h2 := (hEall s).2
    unfold RationalFamily.value at h2
    rw [← h2, smul_smul, mul_inv_cancel₀ hEs, one_smul]
  rw [hEnum, smul_smul] at hcls
  have key := congrArg (fun X => (P.denAt s * Q.denAt (permutedParameter σ s) *
    E.denAt s)⁻¹ • X) hcls
  simp only [smul_smul] at key
  refine Eq.trans ?_ (key.trans ?_)
  · unfold RationalFamily.value
    rw [Representation.IntertwiningMap.smul_comp, Representation.IntertwiningMap.comp_smul,
      smul_smul, smul_smul]
    congr 1
    field_simp
  · refine (smul_smul _ _ _).trans ?_
    congr 1
    field_simp

end Langlands.NormalizedIntertwining
