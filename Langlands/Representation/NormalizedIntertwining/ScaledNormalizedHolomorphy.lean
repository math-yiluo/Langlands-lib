import Langlands.Representation.NormalizedIntertwining.ThreeBlockSplitDescent

/-!
# Normalized operators made holomorphic by a scalar factor

`IsScaledHolomorphicAt F ψ ν σ π g s` says that the product `g · N(σ, π, ·)` of the normalized
operator with an entire scalar function `g` has a presentation regular at `s`: there are a
normalized presentation `P₀` and a rational family `Q` regular at `s` with
`P₀.den · Q.num = Q.den · g · P₀.num`. For `g = 1 - q^(s₀ - ℓ(s'))` with a linear form `ℓ` this is
the statement that `N(σ, π, ·)` has at most a simple pole along `ℓ = s₀` near `s`, the form of
the conclusions of `DiscretePairPoleStatement` and `SpehDiscretePairSimplePoleStatement`.

This module carries the holomorphy calculus of block-diagonal permutations, of products of
length-additive permutations and of the descent from a refinement of the blocks over to such
scaled presentations. It follows the computation of Mœglin–Waldspurger (1989), §I.6.3, printed
p. 623, and its use in the proof of §I.6.2 (i), printed pp. 619–620.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Shahidi Parabolic

universe uF uV

section Analytic

/-- Precomposing an entire function of `m` parameters with the affine map
`w ↦ (w_{k i} + v_i)_i` gives an entire function. -/
theorem analyticOnNhd_comp_affine {m n : ℕ} {g : (Fin m → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g Set.univ) (k : Fin m → Fin n) (v : Fin m → ℂ) :
    AnalyticOnNhd ℂ (fun w : Fin n → ℂ => g (fun i => w (k i) + v i)) Set.univ := by
  let L : (Fin n → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (k i)
  intro w _
  have h1 : AnalyticAt ℂ (fun w : Fin n → ℂ => fun i => w (k i) + v i) w :=
    (L.analyticAt w).add (analyticAt_const (v := v))
  exact (hg _ (Set.mem_univ _)).comp h1

/-- Precomposing an entire function of two parameters with `w ↦ (w_{i₀}, w_{i₁})` gives an
entire function. -/
theorem analyticOnNhd_comp_pair {n : ℕ} {g : (Fin 2 → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g Set.univ) (i₀ i₁ : Fin n) :
    AnalyticOnNhd ℂ (fun w : Fin n → ℂ => g ![w i₀, w i₁]) Set.univ := by
  have h := analyticOnNhd_comp_affine hg ![i₀, i₁] 0
  have he : (fun w : Fin n → ℂ => g ![w i₀, w i₁]) =
      fun w => g (fun i => w (![i₀, i₁] i) + (0 : Fin 2 → ℂ) i) := by
    funext w
    congr 1
    funext i
    fin_cases i <;> simp
  rw [he]
  exact h

end Analytic

section Definition

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {N : ℕ} {B : BlockShape N}

/-- `g · N(σ, π, ·)` has a presentation regular at `s`: there are a normalized presentation
`P₀` of `N(σ, π, ·)` and a rational family `Q` regular at `s` with
`P₀.den(s') · Q.num(s') = Q.den(s') · g(s') · P₀.num(s')` for every `s'`, so that `Q` presents
`s' ↦ g(s') N(σ, π, s')`. -/
def IsScaledHolomorphicAt (σ : Equiv.Perm (Fin B.length))
    (π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (g : (Fin B.length → ℂ) → ℂ)
    (s : Fin B.length → ℂ) : Prop :=
  ∃ P₀ Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ),
    IsNormalizedPresentation F ψ ν σ π P₀ ∧ Q.IsRegularAt s ∧
      ∀ s' : Fin B.length → ℂ, P₀.denAt s' • Q.num s' = (Q.denAt s' * g s') • P₀.num s'

end Definition

section Basic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

/-- Scaled holomorphy is unchanged under heterogeneous equalities of the rank, the shape, the
blocks, the scalar factor, the parameter and the permutation. -/
theorem isScaledHolomorphicAt_congr {N N' : ℕ} (hN : N = N') {B : BlockShape N}
    {B' : BlockShape N'} (hB : HEq B B')
    {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {π' : Blocks.{uF, max uF uV} F.canonicalTopologicalData B'} (hπ : HEq π π')
    {g : (Fin B.length → ℂ) → ℂ} {g' : (Fin B'.length → ℂ) → ℂ} (hg : HEq g g')
    {s : Fin B.length → ℂ} {s' : Fin B'.length → ℂ} (hs : HEq s s')
    {σ : Equiv.Perm (Fin B.length)} {σ' : Equiv.Perm (Fin B'.length)} (hσ : HEq σ σ') :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν σ π g s ↔
      IsScaledHolomorphicAt.{uF, uV} F ψ ν σ' π' g' s' := by
  subst hN
  obtain rfl := eq_of_heq hB
  obtain rfl := eq_of_heq hπ
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hσ
  exact Iff.rfl

/-- Scaled holomorphy depends on the scalar factor only through its values. -/
theorem IsScaledHolomorphicAt.congr_fun {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {g g' : (Fin B.length → ℂ) → ℂ} {s : Fin B.length → ℂ}
    (h : IsScaledHolomorphicAt.{uF, uV} F ψ ν σ π g s) (hg : ∀ t, g t = g' t) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν σ π g' s := by
  obtain rfl : g = g' := funext hg
  exact h

/-- Scalar functions on `ℂ^n` and `ℂ^{n'}` with `n = n'` that agree after the cast are
heterogeneously equal. -/
theorem heq_scalar_of_eq {n n' : ℕ} (hn : n = n') (g : (Fin n → ℂ) → ℂ)
    (g' : (Fin n' → ℂ) → ℂ) (h : ∀ w, g' (fun i => w (Fin.cast hn.symm i)) = g w) :
    HEq g g' := by
  subst hn
  exact heq_of_eq (funext fun w => by simpa using (h w).symm)

/-- Holomorphy is scaled holomorphy for the constant factor `1`. -/
theorem IsNormalizedHolomorphicAt.isScaledHolomorphicAt_one {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {s : Fin B.length → ℂ} (h : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν σ π (fun _ => 1) s := by
  obtain ⟨P, hP, hs⟩ := h
  exact ⟨P, P, hP, hs, fun s' => by rw [mul_one]⟩

/-- Holomorphy gives scaled holomorphy for every regular factor. -/
theorem IsNormalizedHolomorphicAt.isScaledHolomorphicAt_regular {N : ℕ} {B : BlockShape N}
    {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
    {s : Fin B.length → ℂ} (h : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s)
    (r : RegularFunction F.canonicalTopologicalData (Fin B.length)) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν σ π
      (fun t => regularEval F.canonicalTopologicalData r t) s := by
  obtain ⟨P, hP, hs⟩ := h
  have hb : ∃ t, regularEval F.canonicalTopologicalData 1 t * P.denAt t ≠ 0 := by
    obtain ⟨t, ht⟩ := P.den_ne_zero
    exact ⟨t, by rw [regularEval_one, one_mul]; exact ht⟩
  refine ⟨P, P.scale r 1 hb, hP, ?_, fun s' => ?_⟩
  · change (P.scale r 1 hb).denAt s ≠ 0
    rw [RationalFamily.scale_denAt, regularEval_one, one_mul]
    exact hs
  · rw [RationalFamily.scale_denAt, RationalFamily.scale_num, regularEval_one, one_mul,
      smul_smul]

end Basic

section Relations

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {B B' : BlockShape N} {ι : Type} [Fintype ι] {π : Blocks.{uF, uV} T B}
  {π' : Blocks.{uF, uV} T B'} {θ : (ι → ℂ) → Fin B.length → ℂ}
  {θ' : (ι → ℂ) → Fin B'.length → ℂ}

/-- If `P` presents `(Bf / A) · R₀` and `Q` presents `g · P`, then `Q` presents
`(Bf g / A) · R₀`, with all denominators cleared, when `A`, `Bf` and `g` are entire. -/
theorem RationalFamily.smul_num_eq_of_scaled (P Q R₀ : RationalFamily π π' θ θ')
    {A Bf g : (ι → ℂ) → ℂ} (hA : AnalyticOnNhd ℂ A Set.univ)
    (hBf : AnalyticOnNhd ℂ Bf Set.univ) (hg : AnalyticOnNhd ℂ g Set.univ)
    (hP : ∀ w, (A w * R₀.denAt w) • P.num w = (P.denAt w * Bf w) • R₀.num w)
    (hQ : ∀ w, P.denAt w • Q.num w = (Q.denAt w * g w) • P.num w) (w : ι → ℂ) :
    (A w * R₀.denAt w) • Q.num w = (Q.denAt w * (Bf w * g w)) • R₀.num w := by
  refine Q.smul_num_eq_of_isOpen R₀ (fun w => A w * R₀.denAt w)
    (fun w => Q.denAt w * (Bf w * g w)) (hA.mul (analyticOnNhd_regularEval _ _))
    ((analyticOnNhd_regularEval _ _).mul (hBf.mul hg)) (U := {w | P.denAt w ≠ 0}) ?_
    P.den_ne_zero ?_ w
  · exact isOpen_ne_fun (analyticOnNhd_regularEval _ _).continuous continuous_const
  · intro w hw
    apply smul_right_injective _ (show P.denAt w ≠ 0 from hw)
    dsimp only
    calc P.denAt w • (A w * R₀.denAt w) • Q.num w
        = (A w * R₀.denAt w) • (P.denAt w • Q.num w) := smul_comm _ _ _
      _ = (A w * R₀.denAt w) • ((Q.denAt w * g w) • P.num w) := by rw [hQ]
      _ = (Q.denAt w * g w) • ((A w * R₀.denAt w) • P.num w) := smul_comm _ _ _
      _ = (Q.denAt w * g w) • ((P.denAt w * Bf w) • R₀.num w) := by rw [hP]
      _ = P.denAt w • (Q.denAt w * (Bf w * g w)) • R₀.num w := by
        rw [smul_smul, smul_smul]
        congr 1
        ring

/-- Conversely, if `P` presents `(Bf / A) · R₀` and `Q` presents `(Bf g / A) · R₀`, then `Q`
presents `g · P`, when `A · R₀.den` does not vanish identically. -/
theorem RationalFamily.scaled_of_smul_num_eq (P Q R₀ : RationalFamily π π' θ θ')
    {A Bf g : (ι → ℂ) → ℂ} (hA : AnalyticOnNhd ℂ A Set.univ)
    (hg : AnalyticOnNhd ℂ g Set.univ)
    (hP : ∀ w, (A w * R₀.denAt w) • P.num w = (P.denAt w * Bf w) • R₀.num w)
    (hQ : ∀ w, (A w * R₀.denAt w) • Q.num w = (Q.denAt w * (Bf w * g w)) • R₀.num w)
    (hne : ∃ w, A w * R₀.denAt w ≠ 0) (w : ι → ℂ) :
    P.denAt w • Q.num w = (Q.denAt w * g w) • P.num w := by
  refine Q.smul_num_eq_of_isOpen P (fun w => P.denAt w) (fun w => Q.denAt w * g w)
    (analyticOnNhd_regularEval _ _) ((analyticOnNhd_regularEval _ _).mul hg)
    (U := {w | A w * R₀.denAt w ≠ 0}) ?_ hne ?_ w
  · exact isOpen_ne_fun (hA.mul (analyticOnNhd_regularEval _ _)).continuous continuous_const
  · intro w hw
    apply smul_right_injective _ (show A w * R₀.denAt w ≠ 0 from hw)
    dsimp only
    calc (A w * R₀.denAt w) • P.denAt w • Q.num w
        = P.denAt w • ((A w * R₀.denAt w) • Q.num w) := smul_comm _ _ _
      _ = P.denAt w • ((Q.denAt w * (Bf w * g w)) • R₀.num w) := by rw [hQ]
      _ = (Q.denAt w * g w) • ((P.denAt w * Bf w) • R₀.num w) := by
        rw [smul_smul, smul_smul]
        congr 1
        ring
      _ = (Q.denAt w * g w) • ((A w * R₀.denAt w) • P.num w) := by rw [hP]
      _ = (A w * R₀.denAt w) • (Q.denAt w * g w) • P.num w := smul_comm _ _ _

end Relations

section Composition

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}

set_option maxHeartbeats 4000000 in
/-- If the lengths of `σ` and `τ` add, holomorphy of `N(σ, π, ·)` at `s` and scaled holomorphy
of `N(τ, σπ, ·)` at `σs` for an entire factor `g` give scaled holomorphy of `N(τσ, π, ·)` at `s`
for the factor `t ↦ g(σt)`. -/
theorem isScaledHolomorphicAt_mul_of_length_additive
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    {σ τ : Equiv.Perm (Fin B.length)}
    (hlen : permutationInversionCount B.length (τ * σ) =
      permutationInversionCount B.length τ + permutationInversionCount B.length σ)
    {g : (Fin (permutedShape B σ).length → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    {s : Fin B.length → ℂ} (h₁ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν σ π s)
    (h₂ : IsScaledHolomorphicAt.{uF, uV} F ψ ν (B := permutedShape B σ) τ
      (permutedBlocks σ π) g (permutedParameter σ s)) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν (τ * σ) π (fun t => g (permutedParameter σ t)) s := by
  obtain ⟨P₁, hP₁, hs₁⟩ := h₁
  obtain ⟨Q₀, Q, hQ₀, hQs, hrel⟩ := h₂
  have hcoc := cocycleAt_of_length_additive (ν := ν) integralCocycle hπ hlen
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence p F ψ ν N B π hπ (τ * σ)
  obtain ⟨R₀, hR₀⟩ := unnormalizedPresentationExistence_proof p F ψ ν N B π hπ (τ * σ)
  have hb := exists_normalizingNumerator_mul_denAt_ne_zero hL hR₀
  have hP₃ := isNormalizedPresentation_normalizedScale hL hR₀ hb
  have hX : ∃ t, P₁.denAt t * Q.denAt (permutedParameter σ t) ≠ 0 :=
    ⟨s, mul_ne_zero hs₁ hQs⟩
  refine ⟨normalizedScale L e R₀ hb, P₁.compose Q hX, hP₃, ?_, fun t => ?_⟩
  · exact ne_of_eq_of_ne (RationalFamily.compose_denAt P₁ Q hX s) (mul_ne_zero hs₁ hQs)
  have hU := isOpen_dense_regular Q₀ (permutedParameter σ) (permutedParameterCLM σ)
    (fun _ => rfl) (permutedParameter_surjective σ)
  have hgσ : AnalyticOnNhd ℂ (fun t => g (permutedParameter σ t)) Set.univ :=
    hg.comp ((permutedParameterCLM σ).analyticOnNhd _) (Set.mapsTo_univ _ _)
  refine (P₁.compose Q hX).smul_num_eq_of_isOpen (normalizedScale L e R₀ hb)
    (fun t => (normalizedScale L e R₀ hb).denAt t)
    (fun t => (P₁.compose Q hX).denAt t * g (permutedParameter σ t))
    (analyticOnNhd_regularEval _ _) ((analyticOnNhd_regularEval _ _).mul hgσ) hU.1
    hU.2.nonempty ?_ t
  intro t ht
  have ht' : Q₀.denAt (permutedParameter σ t) ≠ 0 := ht
  have hc := hcoc P₁ Q₀ (normalizedScale L e R₀ hb) hP₁ hQ₀ hP₃ t
  apply smul_right_injective _ ht'
  dsimp only
  have key : Q₀.denAt (permutedParameter σ t) • (normalizedScale L e R₀ hb).denAt t •
        (Q.num (permutedParameter σ t)).comp (P₁.num t) =
      (Q.denAt (permutedParameter σ t) * g (permutedParameter σ t)) •
        ((normalizedScale L e R₀ hb).denAt t •
          (Q₀.num (permutedParameter σ t)).comp (P₁.num t)) := by
    calc Q₀.denAt (permutedParameter σ t) • (normalizedScale L e R₀ hb).denAt t •
          (Q.num (permutedParameter σ t)).comp (P₁.num t)
        = (normalizedScale L e R₀ hb).denAt t •
            (Q₀.denAt (permutedParameter σ t) • Q.num (permutedParameter σ t)).comp
              (P₁.num t) := by
          rw [smul_comm, Representation.IntertwiningMap.smul_comp]
      _ = (normalizedScale L e R₀ hb).denAt t •
            ((Q.denAt (permutedParameter σ t) * g (permutedParameter σ t)) •
              Q₀.num (permutedParameter σ t)).comp (P₁.num t) := by rw [hrel]
      _ = (Q.denAt (permutedParameter σ t) * g (permutedParameter σ t)) •
            ((normalizedScale L e R₀ hb).denAt t •
              (Q₀.num (permutedParameter σ t)).comp (P₁.num t)) := by
          rw [Representation.IntertwiningMap.smul_comp, smul_comm]
  refine key.trans ((congrArg (_ • ·) hc).trans ?_)
  rw [smul_smul, smul_smul, RationalFamily.compose_denAt]
  congr 1
  ring

end Composition

section BlockDiagonal

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, uV} T (S g)) (σ : ∀ g, Equiv.Perm (Fin (S g).length))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 4000000 in
/-- If the inner numerators of two families satisfy `c_g · Q_g.num = d_g · Q'_g.num`, the
numerators in stages satisfy `(∏ c_g) · num = (∏ d_g) · num'`. -/
theorem stagesNumerator_smul_eq
    (Q Q' : ∀ g, RationalFamily (δ g) (permutedBlocks (σ g) (δ g)) id
      (permutedParameter (σ g)))
    (t : Fin (B.flatten S).length → ℂ) (c d : Fin B.length → ℂ)
    (h : ∀ g, c g • (Q g).num (unflatParameter B S t g) =
      d g • (Q' g).num (unflatParameter B S t g)) :
    (∏ g, c g) • stagesNumerator T B S δ σ Q t =
      (∏ g, d g) • stagesNumerator T B S δ σ Q' t := by
  let := T.topology
  let v := unflatParameter B S t
  let CS := coarseStagesEquiv T B S δ v
  let CS' := coarseStagesEquiv T B (blockDiagonalRefinement B S σ)
    (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g))
  let TC := blockDiagonalTargetCast T B S δ σ v
  have hInd : (∏ g, c g) • inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q g).num (v g)) 0 =
      (∏ g, d g) • inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q' g).num (v g)) 0 := by
    rw [← inducedBlockMap_smul, ← inducedBlockMap_smul]
    exact congrArg (fun a => inducedBlockMap a 0) (funext h)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change (∏ g, c g) • familyCastOut T B S δ σ t (TC (CS' (inducedBlockMap (B := B)
      (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q g).num (v g)) 0 (CS.symm (familyCastIn T B S δ t f))))) =
    (∏ g, d g) • familyCastOut T B S δ σ t (TC (CS' (inducedBlockMap (B := B)
      (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q' g).num (v g)) 0 (CS.symm (familyCastIn T B S δ t f)))))
  let x := CS.symm (familyCastIn T B S δ t f)
  have hx := LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hInd) x
  change (∏ g, c g) • (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q g).num (v g)) 0 x) =
    (∏ g, d g) • (inducedBlockMap (B := B) (π := innerBlocks T B S δ v)
      (π' := innerBlocks T B (blockDiagonalRefinement B S σ)
        (fun g => permutedBlocks (σ g) (δ g)) (fun g => permutedParameter (σ g) (v g)))
      (fun g => (Q' g).num (v g)) 0 x) at hx
  rw [← map_smul, ← map_smul, ← map_smul, hx, map_smul, map_smul, map_smul]

end BlockDiagonal

section BlockDiagonalScaled

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {N : ℕ} (B : BlockShape N) (S : BlockRefinement B)
  (δ : ∀ g, Blocks.{uF, max uF uV} F.canonicalTopologicalData (S g))
  (σ : ∀ g, Equiv.Perm (Fin (S g).length))

/-- Scaled holomorphy of block-diagonal operators: if every inner operator `g_k N(σ_k, δ_k, ·)`
has a presentation regular at `u_k`, the operator of the block-diagonal permutation, scaled by
the product of the `g_k` at the inner parameters, has a presentation regular at the flattened
parameter. -/
theorem isScaledHolomorphicAt_blockDiagonal
    (hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible)
    (u : ∀ g, Fin (S g).length → ℂ) (gs : ∀ g, (Fin (S g).length → ℂ) → ℂ)
    (hu : ∀ g, IsScaledHolomorphicAt.{uF, uV} F ψ ν (σ g) (δ g) (gs g) (u g)) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν (blockDiagonalPermutation B S σ)
      (Parabolic.flattenedSmoothFamily F F.canonicalTopologicalData B S δ)
      (fun t => ∏ g, gs g (unflatParameter B S t g)) (flatParameter B S u) := by
  choose P₀ Q hP₀ hQ hrel using hu
  refine ⟨stagesFamily F.canonicalTopologicalData B S δ σ P₀,
    stagesFamily F.canonicalTopologicalData B S δ σ Q,
    isNormalizedPresentation_stagesFamily ψ ν B S δ σ hδ P₀ hP₀,
    stagesFamily_isRegularAt F.canonicalTopologicalData B S δ σ Q u hQ, fun t => ?_⟩
  dsimp only
  rw [stagesFamily_denAt, stagesFamily_denAt, ← Finset.prod_mul_distrib]
  exact stagesNumerator_smul_eq F.canonicalTopologicalData B S δ σ Q P₀ t _ _
    (fun g => hrel g (unflatParameter B S t g))

end BlockDiagonalScaled

section Fine

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {a b c : ℕ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c} {N : ℕ} {h : a + (b + c) = N}

local notation "T" => F.canonicalTopologicalData

/-- Exchanging the first two of three blocks: if `g · N((0 1), (ρ₀, ρ₁), ·)` has a presentation
regular at `(w₀, w₁)`, then `w' ↦ g(w'₀, w'₁) N((0 1), ρ, w')` has one regular at `w`. -/
theorem isScaledHolomorphicAt_swapFirstPair
    (ρ : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (J : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb)) (hJ0 : J 0 = ρ 0) (hJ1 : J 1 = ρ 1)
    (w : Fin 3 → ℂ) {g : (Fin 2 → ℂ) → ℂ}
    (hJ : IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J g ![w 0, w 1]) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) ρ
      (fun w' : Fin 3 → ℂ => g ![w' 0, w' 1]) w := by
  let R := rightRefinement a b c ha hb hc
  let δ : ∀ g, Blocks.{uF, max uF uV} T (R g) :=
    Fin.cases (motive := fun g => Blocks.{uF, max uF uV} T (R g)) J
      (Fin.cases (motive := fun g : Fin 1 => Blocks.{uF, max uF uV} T (R g.succ))
        (fun _ => ρ 2) finZeroElim)
  let u : ∀ g, Fin (R g).length → ℂ :=
    Fin.cases (motive := fun g => Fin (R g).length → ℂ) ![w 0, w 1]
      (Fin.cases (motive := fun g : Fin 1 => Fin (R g.succ).length → ℂ) (fun _ => w 2)
        finZeroElim)
  let gs : ∀ i, (Fin (R i).length → ℂ) → ℂ :=
    Fin.cases (motive := fun i => (Fin (R i).length → ℂ) → ℂ) g
      (Fin.cases (motive := fun i : Fin 1 => (Fin (R i.succ).length → ℂ) → ℂ) (fun _ => 1)
        finZeroElim)
  have hδ : ∀ g j, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (δ g j).representation ∧ (δ g j).IsAdmissible := by
    intro g j
    fin_cases g <;> fin_cases j
    · have := hρ 0
      rw [← hJ0] at this
      exact this
    · have := hρ 1
      rw [← hJ1] at this
      exact this
    · exact hρ 2
  have hg : ∀ i, IsScaledHolomorphicAt.{uF, uV} F ψ ν
      (firstPairSwapFamily a b c ha hb hc i) (δ i) (gs i) (u i) := by
    intro i
    fin_cases i
    · exact hJ
    · exact (isNormalizedHolomorphicAt_of_eq_one (fun j => hδ 1 j) rfl _).isScaledHolomorphicAt_one
  have hbd := isScaledHolomorphicAt_blockDiagonal (ψ := ψ) (ν := ν) _ R δ _ hδ u gs hg
  have hN : a + b + c = N := (Nat.add_assoc a b c).trans h
  refine (isScaledHolomorphicAt_congr hN ?_ ?_ ?_ ?_ ?_).mp hbd
  · exact blockShape_heq_of_size hN rfl (fun i => by fin_cases i <;> rfl)
  · refine blocks_heq_of_shape_heq T hN
      (blockShape_heq_of_size hN rfl (fun i => by fin_cases i <;> rfl)) rfl _ _ ?_
    intro i
    fin_cases i
    · exact heq_of_eq hJ0
    · exact heq_of_eq hJ1
    · exact HEq.rfl
  · refine heq_scalar_of_eq rfl _ _ (fun w' => ?_)
    rw [Fin.prod_univ_two]
    change g _ = g _ * 1
    rw [mul_one]
    congr 1
    funext j
    fin_cases j <;> rfl
  · exact heq_parameter_of_eq rfl _ _ (fun i => by fin_cases i <;> rfl)
  · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)

/-- Moving the last of three blocks to the front: if `g · N((0 1), (ρ₀, ρ₂), ·)` has a
presentation regular at `(w₀, w₂)` and `N((0 1), (ρ₁, ρ₂), ·)` is holomorphic at `(w₁, w₂)`,
then `w' ↦ g(w'₀, w'₂) N((0 1)(1 2), ρ, w')` has a presentation regular at `w`. -/
theorem isScaledHolomorphicAt_moveLastToFront
    (ρ : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₁0 : J₁ 0 = ρ 0)
    (hJ₁1 : J₁ 1 = ρ 2)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (hJ₂0 : J₂ 0 = ρ 1)
    (hJ₂1 : J₂ 1 = ρ 2) (w : Fin 3 → ℂ) {g : (Fin 2 → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g Set.univ)
    (h₁ : IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ g ![w 0, w 2])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![w 1, w 2]) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1 * Equiv.swap 1 2) ρ
      (fun w' : Fin 3 → ℂ => g ![w' 0, w' 2]) w := by
  have hstep₁ := isNormalizedHolomorphicAt_swapLastPair ρ hρ J₂ hJ₂0 hJ₂1 w h₂
  have h' : a + (c + b) = N := by omega
  let ρ' : Blocks.{uF, max uF uV} T (threeBlocksOf a c b ha hc hb h') :=
    Fin.cases (motive := fun i => letI := F.canonicalTopologicalData.topology
        SmoothRep.{0, uF, max uF uV} ℂ
          (GeneralLinear ((threeBlocksOf a c b ha hc hb h').size i) F.Carrier))
      (ρ 0) (Fin.cases (ρ 2) (Fin.cases (ρ 1) finZeroElim))
  have hρ' : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ' i).representation ∧ (ρ' i).IsAdmissible := by
    intro i
    fin_cases i
    · exact hρ 0
    · exact hρ 2
    · exact hρ 1
  have hstep₂ := isScaledHolomorphicAt_swapFirstPair (ψ := ψ) (ν := ν) ρ' hρ' J₁ hJ₁0 hJ₁1
    ![w 0, w 2, w 1] h₁
  have hstep₂' : IsScaledHolomorphicAt.{uF, uV} F ψ ν
      (B := permutedShape (threeBlocksOf a b c ha hb hc h) (Equiv.swap 1 2))
      (Equiv.swap (0 : Fin 3) (1 : Fin 3))
      (permutedBlocks (Equiv.swap 1 2) ρ) (fun w' : Fin 3 → ℂ => g ![w' 0, w' 1])
      (permutedParameter (Equiv.swap 1 2) w) := by
    have hB : HEq (threeBlocksOf a c b ha hc hb h')
        (permutedShape (threeBlocksOf a b c ha hb hc h) (Equiv.swap 1 2)) :=
      blockShape_heq_of_size rfl rfl (fun i => by fin_cases i <;> rfl)
    refine (isScaledHolomorphicAt_congr rfl hB ?_ HEq.rfl ?_ ?_).mp hstep₂
    · refine blocks_heq_of_shape_heq T rfl hB rfl _ _ ?_
      intro i
      fin_cases i <;> exact HEq.rfl
    · exact heq_parameter_of_eq rfl _ _ (fun i => by fin_cases i <;> rfl)
    · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)
  have hlen : permutationInversionCount 3 (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) =
      permutationInversionCount 3 (Equiv.swap (0 : Fin 3) 1) +
        permutationInversionCount 3 (Equiv.swap (1 : Fin 3) 2) := by decide
  have hg' : AnalyticOnNhd ℂ (fun w' : Fin 3 → ℂ => g ![w' 0, w' 1]) Set.univ :=
    analyticOnNhd_comp_pair hg 0 1
  refine (isScaledHolomorphicAt_mul_of_length_additive hρ hlen hg' hstep₁ hstep₂').congr_fun
    fun t => ?_
  congr 1

end Fine

section LeftSplit

open _root_.Polynomial

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {a b c : ℕ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c}

local notation "T" => F.canonicalTopologicalData
local notation "D₁" => twoBlocks (a + b) c (Nat.add_pos_left ha b) hc
local notation "R₁" => rightRefinement a b c ha hb hc

variable (a b c ha hb hc) in
set_option maxHeartbeats 1000000 in
/-- Scaled holomorphy of the refined operator for the bracketing `(ab)c`: if
`g · N((0 1), (ρ₀, π₁), ·)` has a presentation regular at `(s₀ + x₀, s₁)` and
`N((0 1), (ρ₁, π₁), ·)` is holomorphic at `(s₀ + x₁, s₁)`, then
`w ↦ g(w₀, w₂) N((0 1)(1 2), (ρ₀, ρ₁, π₁), w)` has a presentation regular at
`(s₀ + x₀, s₀ + x₁, s₁)`. -/
theorem firstSplit_refinedScaledHolomorphy (π : Blocks.{uF, max uF uV} T D₁)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (x : Fin 2 → ℂ)
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₁0 : J₁ 0 = ρ 0)
    (hJ₁1 : J₁ 1 = π 1)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (hJ₂0 : J₂ 0 = ρ 1)
    (hJ₂1 : J₂ 1 = π 1) (s : Fin 2 → ℂ) {g : (Fin 2 → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g Set.univ)
    (h₁ : IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ g ![s 0 + x 0, s 1])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![s 0 + x 1, s 1]) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν
      (refinedPermutation D₁ R₁ (Equiv.swap (0 : Fin 2) 1))
      (flattenedSmoothFamily F T D₁ R₁ (firstSplitBlocks a b c ha hb hc π ρ))
      (fun w : Fin 3 → ℂ => g ![w 0, w 2])
      (affineExponents (flattenOuter R₁)
        (flattenedParameter R₁ (firstSplitParameter a b c ha hb hc x)) s) := by
  have h3 : a + (b + c) = a + b + c := (Nat.add_assoc a b c).symm
  let ρ3 : Blocks.{uF, max uF uV} T (threeBlocksOf a b c ha hb hc h3) :=
    Fin.cases (motive := fun i => letI := F.canonicalTopologicalData.topology
        SmoothRep.{0, uF, max uF uV} ℂ
          (GeneralLinear ((threeBlocksOf a b c ha hb hc h3).size i) F.Carrier))
      (ρ 0) (Fin.cases (ρ 1) (Fin.cases (π 1) finZeroElim))
  have hρ3 : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ3 i).representation ∧ (ρ3 i).IsAdmissible := by
    intro i
    fin_cases i
    · exact hρ 0
    · exact hρ 1
    · exact hπ 1
  have hmove := isScaledHolomorphicAt_moveLastToFront (ψ := ψ) (ν := ν) ρ3 hρ3
    J₁ hJ₁0 hJ₁1 J₂ hJ₂0 hJ₂1 ![s 0 + x 0, s 0 + x 1, s 1] hg h₁ h₂
  have hB : HEq (threeBlocksOf a b c ha hb hc h3) ((D₁).flatten R₁) :=
    blockShape_heq_of_size rfl rfl (fun i => by fin_cases i <;> rfl)
  refine (isScaledHolomorphicAt_congr rfl hB ?_ HEq.rfl ?_ ?_).mp hmove
  · refine blocks_heq_of_shape_heq T rfl hB rfl ρ3
      (flattenedSmoothFamily F T D₁ R₁ (firstSplitBlocks a b c ha hb hc π ρ)) ?_
    intro i
    fin_cases i <;> exact HEq.rfl
  · refine heq_parameter_of_eq rfl _ _ (fun i => ?_)
    fin_cases i
    · rfl
    · rfl
    · exact add_zero _
  · exact heq_perm_of_val rfl _ _ (fun i => by fin_cases i <;> rfl)

end LeftSplit

section GeneralDescent

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}

local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 1000000 in
/-- A chamber comparison with scalar weights gives a regular presentation. Let `Q` present a
family `I(π, t) → I(ρ, η t)`, let `E t : I(σπ, σt) → I(ρ, η t)` be injective and given by a fixed
map on the compact charts, and suppose that on a nonempty open set `U`, where `P₀` is regular
and the entire function `a` does not vanish, `a · Q = b · E ∘ P₀` for an entire function `b`.
If `Q` is regular at `s`, there is a presentation `R` of a family `I(π, t) → I(σπ, σt)`,
regular at `s`, with `(a · P₀.den) · R.num = (R.den · b) · P₀.num`. -/
theorem exists_relation_of_chamberComparison
    {B C : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
    {π : Blocks.{uF, max uF uV} T B} {ρ : Blocks.{uF, max uF uV} T C}
    {η : (Fin B.length → ℂ) → Fin C.length → ℂ}
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    {a b : (Fin B.length → ℂ) → ℂ} (ha : AnalyticOnNhd ℂ a Set.univ)
    (hb : AnalyticOnNhd ℂ b Set.univ)
    (Q : RationalFamily π ρ id η)
    (E : ∀ t, InducedMap T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ t) ρ
      (η t))
    (Echart : CompactChart T (permutedShape B σ) (permutedBlocks σ π) →ₗ[ℂ] CompactChart T C ρ)
    (hE : ∀ t, Function.Injective (E t))
    (hEchart : ∀ t (v : induced T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ t)), compactRestriction (E t v) = Echart (compactRestriction v))
    {U : Set (Fin B.length → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hU₀ : ∀ t ∈ U, P₀.IsRegularAt t ∧ a t ≠ 0)
    (hcomp : ∀ t ∈ U, Q.IsRegularAt t → a t • Q.value t = b t • (E t).comp (P₀.value t))
    {s : Fin B.length → ℂ} (hs : Q.IsRegularAt s) :
    ∃ R : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ), R.IsRegularAt s ∧
      ∀ t, (a t * P₀.denAt t) • R.num t = (R.denAt t * b t) • P₀.num t := by
  let V := U ∩ {t | Q.IsRegularAt t}
  have hQanalytic : AnalyticOnNhd ℂ Q.denAt Set.univ := analyticOnNhd_regularEval _ _
  have hV : IsOpen V := hU.inter
    (isOpen_ne_fun hQanalytic.continuous continuous_const)
  have hVne : V.Nonempty := by
    by_contra hn
    obtain ⟨t₀, ht₀⟩ := hne
    have hzero : Q.denAt = fun _ => 0 :=
      hQanalytic.eq_of_eventuallyEq analyticOnNhd_const
        (Filter.eventually_of_mem (hU.mem_nhds ht₀) (fun u hu => by
          by_contra hQu
          exact hn ⟨u, hu, hQu⟩))
    exact hs (congrFun hzero s)
  have hcomp_num (t : Fin B.length → ℂ) (ht : t ∈ V) :
      (a t * P₀.denAt t) • Q.num t =
        (Q.denAt t * b t) • (E t).comp (P₀.num t) := by
    have hQt : Q.denAt t ≠ 0 := ht.2
    have hP₀t : P₀.denAt t ≠ 0 := (hU₀ t ht.1).1
    have h := congrArg (fun A => (Q.denAt t * P₀.denAt t) • A) (hcomp t ht.1 ht.2)
    have hleft : Q.denAt t * P₀.denAt t * (a t * (Q.denAt t)⁻¹) = a t * P₀.denAt t := by
      calc
        _ = a t * P₀.denAt t * (Q.denAt t * (Q.denAt t)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hQt, mul_one]
    have hright : Q.denAt t * P₀.denAt t * (b t * (P₀.denAt t)⁻¹) = Q.denAt t * b t := by
      calc
        _ = Q.denAt t * b t * (P₀.denAt t * (P₀.denAt t)⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hP₀t, mul_one]
    change (Q.denAt t * P₀.denAt t) • (a t • Q.value t) =
      (Q.denAt t * P₀.denAt t) • (b t • (E t).comp (P₀.value t)) at h
    simpa only [RationalFamily.value, Representation.IntertwiningMap.comp_smul,
      smul_smul, hleft, hright] using h
  have hrange := Q.range_num_le_of_isOpen E Echart hEchart hV hVne (fun t ht => by
    intro v hv
    obtain ⟨f, rfl⟩ := hv
    let c := a t * P₀.denAt t
    let d := Q.denAt t * b t
    have hc : c ≠ 0 := mul_ne_zero (hU₀ t ht.1).2 (hU₀ t ht.1).1
    have h := congrArg (fun A => A f) (hcomp_num t ht)
    change c • Q.num t f = d • E t (P₀.num t f) at h
    refine ⟨c⁻¹ • (d • P₀.num t f), ?_⟩
    change E t (c⁻¹ • (d • P₀.num t f)) = Q.num t f
    rw [map_smul, map_smul, ← h, smul_smul, inv_mul_cancel₀ hc, one_smul])
  obtain ⟨R, hden, hnum, _⟩ := Q.exists_imageDescent E Echart hE hEchart hrange
  have hd (t : Fin B.length → ℂ) : R.denAt t = Q.denAt t := by
    rw [RationalFamily.denAt, hden]; rfl
  refine ⟨R, ?_, ?_⟩
  · change R.denAt s ≠ 0
    rw [hd]
    exact hs
  apply R.smul_num_eq_of_isOpen P₀ (fun t => a t * P₀.denAt t) (fun t => R.denAt t * b t)
    (ha.mul (analyticOnNhd_regularEval _ _)) ((analyticOnNhd_regularEval _ _).mul hb) hV hVne
  intro t ht
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply hE t
  have h := congrArg (fun A => A f) (hcomp_num t ht)
  have hnum_f : E t (R.num t f) = Q.num t f := congrArg (fun A => A f) (hnum t)
  change E t ((a t * P₀.denAt t) • R.num t f) =
    E t ((R.denAt t * b t) • P₀.num t f)
  rw [map_smul, map_smul, hnum_f, hd]
  exact h

set_option maxHeartbeats 2000000 in
/-- A pullback comparison with scalar weights gives a regular presentation. Let
`u(t)_j = t_{f j} + v_j`, let `E t : I(π, t) → I(ρ, u t)` and the injective
`D t : I(σπ, σt) → I(τρ, τ u(t))` be given by fixed maps on the compact charts, let `R` present
`(Bf / A) · R₀`, and suppose that on a nonempty open set `W` the unnormalized integrals satisfy
`D t ∘ P₀(t) = R₀(u t) ∘ E t`, `A ∘ u = a` with `a ≠ 0` and `Bf ∘ u = b`, for entire `a`, `b`. If
`R` is regular at `u s`, there is a presentation `R'` of a family `I(π, t) → I(σπ, σt)`, regular
at `s`, with `(a · P₀.den) · R'.num = (R'.den · b) · P₀.num`. -/
theorem exists_relation_of_pullbackComparison
    {B C : BlockShape N} {σ : Equiv.Perm (Fin B.length)} {τ : Equiv.Perm (Fin C.length)}
    {π : Blocks.{uF, max uF uV} T B} {ρ : Blocks.{uF, max uF uV} T C}
    (f : Fin C.length → Fin B.length) (v : Fin C.length → ℂ)
    (P₀ : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ))
    {a b : (Fin B.length → ℂ) → ℂ} (ha : AnalyticOnNhd ℂ a Set.univ)
    (hb : AnalyticOnNhd ℂ b Set.univ)
    {R R₀ : RationalFamily ρ (permutedBlocks τ ρ) id (permutedParameter τ)}
    {A Bf : (Fin C.length → ℂ) → ℂ}
    (hR : ∀ w, (A w * R₀.denAt w) • R.num w = (R.denAt w * Bf w) • R₀.num w)
    (E : ∀ t, InducedMap T B π t ρ (affineExponents f v t))
    (Echart : CompactChart T B π →ₗ[ℂ] CompactChart T C ρ)
    (hEchart : ∀ t (x : induced T B π t),
      compactRestriction (E t x) = Echart (compactRestriction x))
    (D : ∀ t, InducedMap T (permutedShape B σ) (permutedBlocks σ π) (permutedParameter σ t)
      (permutedBlocks τ ρ) (permutedParameter τ (affineExponents f v t)))
    (Dchart : CompactChart T (permutedShape B σ) (permutedBlocks σ π) →ₗ[ℂ]
      CompactChart T (permutedShape C τ) (permutedBlocks τ ρ))
    (hD : ∀ t, Function.Injective (D t))
    (hDchart : ∀ t (x : induced T (permutedShape B σ) (permutedBlocks σ π)
      (permutedParameter σ t)), compactRestriction (D t x) = Dchart (compactRestriction x))
    {W : Set (Fin B.length → ℂ)} (hW : IsOpen W) (hWne : W.Nonempty)
    (hWcomp : ∀ t ∈ W, P₀.IsRegularAt t ∧ R₀.IsRegularAt (affineExponents f v t) ∧
      a t ≠ 0 ∧ A (affineExponents f v t) = a t ∧ Bf (affineExponents f v t) = b t ∧
      (D t).comp (P₀.value t) = (R₀.value (affineExponents f v t)).comp (E t))
    {s : Fin B.length → ℂ} (hs : R.IsRegularAt (affineExponents f v s)) :
    ∃ R' : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ), R'.IsRegularAt s ∧
      ∀ t, (a t * P₀.denAt t) • R'.num t = (R'.denAt t * b t) • P₀.num t := by
  let u := affineExponents f v
  let Q := RationalFamily.affinePullback f R v (θ' := permutedParameter τ)
    (η := id) (η' := fun t => permutedParameter τ (u t)) E
    (fun t => Representation.IntertwiningMap.id _) Echart LinearMap.id hEchart
    (fun _ _ => rfl) ⟨s, hs⟩
  have hQden (t : Fin B.length → ℂ) : Q.denAt t = R.denAt (u t) :=
    RationalFamily.affinePullback_denAt f R v _ _ _ _ _ _ _ t
  have hQvalue (t : Fin B.length → ℂ) : Q.value t = (R.value (u t)).comp (E t) :=
    RationalFamily.affinePullback_value f R v _ _ _ _ _ _ _ t
  refine exists_relation_of_chamberComparison P₀ ha hb Q D Dchart hD hDchart hW hWne
    (fun t ht => ⟨(hWcomp t ht).1, (hWcomp t ht).2.2.1⟩) ?_ ?_
  · intro t ht hQt
    obtain ⟨_, hR₀t, _, ha', hb', hM⟩ := hWcomp t ht
    have hRt : R.denAt (u t) ≠ 0 := by rw [← hQden]; exact hQt
    have hR₀t' : R₀.denAt (u t) ≠ 0 := hR₀t
    have hRv : A (u t) • R.value (u t) = Bf (u t) • R₀.value (u t) := by
      apply smul_right_injective _ (mul_ne_zero hRt hR₀t')
      have hleft : R.denAt (u t) * R₀.denAt (u t) * (A (u t) * (R.denAt (u t))⁻¹) =
          A (u t) * R₀.denAt (u t) := by
        calc
          _ = (R.denAt (u t) * (R.denAt (u t))⁻¹) * (A (u t) * R₀.denAt (u t)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hRt, one_mul]
      have hright : R.denAt (u t) * R₀.denAt (u t) * (Bf (u t) * (R₀.denAt (u t))⁻¹) =
          R.denAt (u t) * Bf (u t) := by
        calc
          _ = (R₀.denAt (u t) * (R₀.denAt (u t))⁻¹) * (R.denAt (u t) * Bf (u t)) := by ring
          _ = _ := by rw [mul_inv_cancel₀ hR₀t', one_mul]
      simpa only [RationalFamily.value, smul_smul, hleft, hright] using hR (u t)
    rw [hQvalue, ← ha', ← Representation.IntertwiningMap.smul_comp, hRv,
      Representation.IntertwiningMap.smul_comp, hb', ← hM]
  · change Q.denAt s ≠ 0
    rw [hQden]
    exact hs

end GeneralDescent

section RefinementDescent

open _root_.Polynomial

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {B : BlockShape N} (S : BlockRefinement B) {σ : Equiv.Perm (Fin B.length)}
  {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {ξ : Blocks.{uF, max uF uV} F.canonicalTopologicalData (B.flatten S)}

local notation "T" => F.canonicalTopologicalData

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Scaled holomorphy descends along fixed embeddings of the blocks into inner inductions. With
the data and hypotheses of `normalizedHolomorphicAt_of_fixedRefinementStageMaps`, if
`g · N(τ, ξ, ·)` has a presentation regular at `u s` for an entire function `g`, then
`(g ∘ u) · N(σ, π, ·)` has a presentation regular at `s`. -/
theorem isScaledHolomorphicAt_of_fixedRefinementStageMaps
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (v : Fin (B.flatten S).length → ℂ)
    (f : FixedRefinementStageMaps T (B.flatten S) B S (B.flattenBlockEquiv S)
      (flatten_size_symm S) (J := π) (ξ := ξ) (v := v))
    (hf : ∀ i, Function.Injective (f i))
    (hchamber : ∀ b : ℝ, ∃ c : ℝ, ∀ t ∈ convergenceChamber σ c,
      affineExponents (flattenOuter S) v t ∈ convergenceChamber (refinedPermutation B S σ) b)
    (hfac : ∀ L e Lf ef, IsInversionPairFactors F ψ ν σ π L e →
      IsInversionPairFactors F ψ ν (refinedPermutation B S σ) ξ Lf ef →
      ∃ c : ℝ, ∀ t ∈ convergenceChamber σ c, normalizingNumerator T σ L t ≠ 0 ∧
        normalizingNumerator T (refinedPermutation B S σ) Lf
            (affineExponents (flattenOuter S) v t) = normalizingNumerator T σ L t ∧
        normalizingDenominator T (refinedPermutation B S σ) Lf ef
            (affineExponents (flattenOuter S) v t) = normalizingDenominator T σ L e t)
    {g : (Fin (B.flatten S).length → ℂ) → ℂ} (hg : AnalyticOnNhd ℂ g Set.univ)
    {s : Fin B.length → ℂ}
    (hs : IsScaledHolomorphicAt.{uF, uV} F ψ ν (refinedPermutation B S σ) ξ g
      (affineExponents (flattenOuter S) v s)) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν σ π
      (fun t => g (affineExponents (flattenOuter S) v t)) s := by
  let := F.canonicalTopologicalData.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  let C := B.flatten S
  let fe := B.flattenBlockEquiv S
  let τ := refinedPermutation B S σ
  have hc : ∀ i j x, B.index i ((S i).index j x) =
      C.index (fe ⟨i, j⟩) (Fin.cast (flatten_size_symm S ⟨i, j⟩) x) :=
    fun i j x => B.index_index_eq_flatten S ⟨i, j⟩ x
  have hperm : B.blockPermutation σ⁻¹ = C.blockPermutation τ⁻¹ :=
    (blockPermutation_refinedPermutation (B := B) (σ := σ) S).symm
  have hq : ∀ t : Fin B.length → ℂ,
      affineExponents (flattenOuter S) v t = fun j => v j + t (fe.symm j).1 :=
    fun t => funext fun j => add_comm _ _
  choose G hG hGL using fun t =>
    exists_shiftedRefinementStageMaps T C B S fe (flatten_size_symm S) (s := t) f (hq t) hf
  obtain ⟨-, hD, hEc, hDc, hsq⟩ := orderedRefinementInducedIntegralSquare T C B S fe
    (flatten_size_symm S) hc σ τ hperm (u := affineExponents (flattenOuter S) v) G hG
    (fixedRefinementCoefficientMap T C B S fe (flatten_size_symm S) f) hGL ν.val
  obtain ⟨L, e, hL⟩ := inversionPairFactorsExistence p F ψ ν N B π hπ σ
  obtain ⟨P₀, hP₀⟩ := unnormalizedPresentationExistence_proof p F ψ ν N B π hπ σ
  obtain ⟨R₁, R, ⟨Lf, ef, R₀, hLf, hR₀, hR₁⟩, hRs, hrel⟩ := hs
  have hR := RationalFamily.smul_num_eq_of_scaled R₁ R R₀
    (analyticOnNhd_normalizingNumerator τ Lf) (analyticOnNhd_normalizingDenominator τ Lf ef) hg
    hR₁ hrel
  have hcoarse : ∃ a : ℝ, ∀ t ∈ convergenceChamber σ a,
      P₀.IsRegularAt t ∧ IsIntertwiningIntegral («T» := T) (B := B) ν.val.measure σ π t
        (P₀.value t) := hP₀
  have hfine : ∃ b : ℝ, ∀ w ∈ convergenceChamber τ b,
      R₀.IsRegularAt w ∧ IsIntertwiningIntegral («T» := T) (B := C) ν.val.measure τ ξ w
        (R₀.value w) := hR₀
  obtain ⟨a, ha⟩ := hcoarse
  obtain ⟨b, hb⟩ := hfine
  obtain ⟨c₁, hc₁⟩ := hchamber b
  obtain ⟨c₂, hc₂⟩ := hfac L e Lf ef hL hLf
  have hgu : AnalyticOnNhd ℂ (fun t => g (affineExponents (flattenOuter S) v t)) Set.univ :=
    analyticOnNhd_comp_affine hg (flattenOuter S) v
  have hR2 : ∀ w, (normalizingNumerator T τ Lf w * R₀.denAt w) • R.num w =
      (R.denAt w * (normalizingDenominator T τ Lf ef w * g w)) • R₀.num w := hR
  refine (exists_relation_of_pullbackComparison.{uF, uV} (flattenOuter S) v P₀
    (a := normalizingNumerator T σ L)
    (b := fun t => normalizingDenominator T σ L e t * g (affineExponents (flattenOuter S) v t))
    (A := normalizingNumerator T τ Lf) (Bf := fun w => normalizingDenominator T τ Lf ef w * g w)
    (R := R) (R₀ := R₀)
    (analyticOnNhd_normalizingNumerator σ L)
    ((analyticOnNhd_normalizingDenominator σ L e).mul hgu) hR2 _ _ hEc _ _
    hD hDc (W := convergenceChamber σ (max a (max c₁ c₂))) (isOpen_convergenceChamber _ _)
    (convergenceChamber_nonempty _ _) ?hW hRs).elim fun R' hR'' => ?main
  case main =>
    obtain ⟨hR's, hR'⟩ := hR''
    have hb₀ := exists_normalizingNumerator_mul_denAt_ne_zero hL hP₀
    refine ⟨normalizedScale L e P₀ hb₀, R', isNormalizedPresentation_normalizedScale hL hP₀ hb₀,
      hR's, fun t => ?_⟩
    have hP₁ : ∀ w, (normalizingNumerator T σ L w * P₀.denAt w) •
        (normalizedScale L e P₀ hb₀).num w =
        ((normalizedScale L e P₀ hb₀).denAt w * normalizingDenominator T σ L e w) •
          P₀.num w := by
      intro w
      rw [normalizedScale_num, normalizedScale_denAt, smul_smul]
    have hne : ∃ w, normalizingNumerator T σ L w * P₀.denAt w ≠ 0 := by
      obtain ⟨w, hw⟩ := hb₀
      exact ⟨w, by rwa [regularEval_normalizingNumeratorRegular] at hw⟩
    exact RationalFamily.scaled_of_smul_num_eq (normalizedScale L e P₀ hb₀) R' P₀
      (analyticOnNhd_normalizingNumerator σ L) hgu hP₁ hR' hne t
  case hW =>
    intro t ht
    have hta : t ∈ convergenceChamber σ a :=
      fun ij hij => (le_max_left _ _).trans_lt (ht ij hij)
    have ht₁ : t ∈ convergenceChamber σ c₁ :=
      fun ij hij => ((le_max_left _ _).trans (le_max_right _ _)).trans_lt (ht ij hij)
    have ht₂ : t ∈ convergenceChamber σ c₂ :=
      fun ij hij => ((le_max_right _ _).trans (le_max_right _ _)).trans_lt (ht ij hij)
    obtain ⟨hP₀t, hA⟩ := ha t hta
    obtain ⟨hR₀t, hAf⟩ := hb _ (hc₁ t ht₁)
    obtain ⟨hnz, hn, hd⟩ := hc₂ t ht₂
    exact ⟨hP₀t, hR₀t, hnz, hn,
      congrArg (· * g (affineExponents (flattenOuter S) v t)) hd, hsq t (P₀.value t) _ hA hAf⟩

end RefinementDescent

section FirstBlock

open _root_.Polynomial

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {a b c : ℕ} {ha : 0 < a} {hb : 0 < b} {hc : 0 < c}

local notation "T" => F.canonicalTopologicalData
local notation "D₁" => twoBlocks (a + b) c (Nat.add_pos_left ha b) hc
local notation "R₁" => rightRefinement a b c ha hb hc

variable (a b c ha hb hc) in
set_option backward.isDefEq.respectTransparency.types false in
/-- Splitting the first block, scaled version (MW §I.6.3, printed p. 623, and §I.6.2, printed
pp. 619–620). Let `π₀` embed into `I((ρ₀, ρ₁), x)` and let the pair factors of `(π₀, π₁)` split
as those of `(ρ₀, π₁)` and `(ρ₁, π₁)` shifted by `x₀` and `x₁`. If `g · N((0 1), (ρ₀, π₁), ·)` has
a presentation regular at `(s₀ + x₀, s₁)` for an entire function `g` and
`N((0 1), (ρ₁, π₁), ·)` is holomorphic at `(s₀ + x₁, s₁)`, then
`t ↦ g(t₀ + x₀, t₁) N((0 1), π, t)` has a presentation regular at `s`. -/
theorem isScaledHolomorphicAt_of_firstBlockEmbedding (π : Blocks.{uF, max uF uV} T D₁)
    (hπ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible)
    (ρ : Blocks.{uF, max uF uV} T (twoBlocks a b ha hb))
    (hρ : ∀ i, letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible (ρ i).representation ∧ (ρ i).IsAdmissible)
    (x : Fin 2 → ℂ)
    (f₀ : letI := F.canonicalTopologicalData.topology
      (π 0).representation.IntertwiningMap
        (F.canonicalTopologicalData.normalizedParabolicInduced (twoBlocks a b ha hb)
          (FiniteTensor.externalSmoothObject
            (twistedBlocks T (twoBlocks a b ha hb) ρ x)).representation))
    (hf₀ : Function.Injective f₀)
    (hfac : IsPairFactorSplitting.{uF, uV} F ψ ν (π 0) (contragredientBlock π 1)
      (ρ 0) (contragredientBlock π 1) (ρ 1) (contragredientBlock π 1) (x 0) (x 1))
    (J₁ : Blocks.{uF, max uF uV} T (twoBlocks a c ha hc)) (hJ₁0 : J₁ 0 = ρ 0)
    (hJ₁1 : J₁ 1 = π 1)
    (J₂ : Blocks.{uF, max uF uV} T (twoBlocks b c hb hc)) (hJ₂0 : J₂ 0 = ρ 1)
    (hJ₂1 : J₂ 1 = π 1) (s : Fin 2 → ℂ) {g : (Fin 2 → ℂ) → ℂ}
    (hg : AnalyticOnNhd ℂ g Set.univ)
    (h₁ : IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₁ g ![s 0 + x 0, s 1])
    (h₂ : IsNormalizedHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) J₂ ![s 0 + x 1, s 1]) :
    IsScaledHolomorphicAt.{uF, uV} F ψ ν (Equiv.swap 0 1) π
      (fun t => g ![t 0 + x 0, t 1]) s := by
  let b₀ := firstSplitStageMaps.{uF, uV} a b c ha hb hc π ρ x f₀ hf₀
  let fs := flattenedStageMaps.{uF, max uF uV} T R₁ (π := π)
    (firstSplitBlocks.{uF, uV} a b c ha hb hc π ρ) (firstSplitParameter a b c ha hb hc x)
    b₀.1 b₀.2
  have h := isScaledHolomorphicAt_of_fixedRefinementStageMaps.{uF, uV} R₁ hπ
    (flattenedParameter R₁ (firstSplitParameter a b c ha hb hc x)) fs.1 fs.2
    (firstSplit_chamber a b c ha hb hc x)
    (firstSplit_factors.{uF, uV} a b c ha hb hc π ρ x hfac)
    (analyticOnNhd_comp_pair (n := 3) hg 0 2)
    (firstSplit_refinedScaledHolomorphy.{uF, uV} a b c ha hb hc π hπ ρ hρ x J₁ hJ₁0 hJ₁1
      J₂ hJ₂0 hJ₂1 s hg h₁ h₂)
  refine h.congr_fun fun t => ?_
  change g ![t 0 + x 0, t 1 + 0] = g ![t 0 + x 0, t 1]
  rw [add_zero]

end FirstBlock

end Langlands.NormalizedIntertwining
