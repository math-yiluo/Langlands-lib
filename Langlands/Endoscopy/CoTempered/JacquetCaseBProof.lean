import Langlands.Endoscopy.CoTempered.JacquetCaseB
import Langlands.Endoscopy.Parameter.TemperedProduct

/-! # Proof of the inductive case (b) of AGIKMS §7.5 -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.CoTempered
open Packet Parameter Parameter.LocalKind Langlands.Endoscopy.Classification
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart

universe u g r i o w v s

variable {W : Type w}

theorem lengths_congr {φ φ' : Multiset (W × ℕ)} (h : ∀ j, j ∈ φ ↔ j ∈ φ') (b : W) :
    lengths φ b = lengths φ' b :=
  Finset.ext fun d => by rw [mem_lengths, mem_lengths, h]

theorem upperNeighbor_congr {φ φ' : Multiset (W × ℕ)} (h : ∀ j, j ∈ φ ↔ j ∈ φ') (b : W)
    (n : ℕ) : upperNeighbor φ b n = upperNeighbor φ' b n := by
  unfold upperNeighbor upperLengths
  rw [lengths_congr h b]

theorem lowerNeighbor_congr {φ φ' : Multiset (W × ℕ)} (h : ∀ j, j ∈ φ ↔ j ∈ φ') (b : W)
    (n : ℕ) : lowerNeighbor φ b n = lowerNeighbor φ' b n := by
  unfold lowerNeighbor lowerLengths
  rw [lengths_congr h b]

variable [DecidableEq W]

namespace JacquetBlocks

/-- At odd multiplicity `m` the `m - 1` lowered copies leave the correction of Lemma 7.1.2
unchanged, also when `d = 2` and the copies are deleted. -/
theorem correction_residualB_odd {φ : Multiset (W × ℕ)} {ρ : W} {d m : ℕ}
    (hm : φ.count (ρ, d) = m) (hodd : Odd m) (c : W) (e : ℕ) :
    correction (residualB φ ρ d m) c e = correction φ c e := by
  unfold correction
  split_ifs with he
  · rfl
  have h := congrArg (fun t => baseCount t c) (balanceB hm)
  simp only [baseCount, Multiset.map_add, Multiset.count_add, Multiset.map_replicate] at h
  obtain ⟨k, hk⟩ := hodd
  have key : ∃ j, baseCount φ c = baseCount (residualB φ ρ d m) c + 2 * j := by
    unfold baseCount
    by_cases hd : 2 < d
    · simp only [added, hd, ite_true, Multiset.map_replicate] at h
      exact ⟨0, by omega⟩
    · simp only [added, hd, ite_false, Multiset.map_zero, Multiset.count_zero, add_zero] at h
      simp only [Multiset.count_replicate] at h
      split_ifs at h
      · exact ⟨k, by omega⟩
      · exact ⟨0, by omega⟩
  obtain ⟨j, hj⟩ := key
  rw [hj, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

end JacquetBlocks

/-- The index set of a two-block diagonal matrix in the form of `blockDiagonal'`. -/
def sigmaFinTwo (a b : ℕ) : (Σ i : Fin 2, Fin (![a, b] i)) ≃ Fin a ⊕ Fin b where
  toFun x := Fin.cases (motive := fun i => Fin (![a, b] i) → Fin a ⊕ Fin b) Sum.inl
    (fun i => Fin.cases (motive := fun i : Fin 1 => Fin (![a, b] i.succ) → Fin a ⊕ Fin b)
      Sum.inr (fun j => j.elim0) i) x.1 x.2
  invFun := Sum.elim (fun j => ⟨0, j⟩) (fun j => ⟨1, j⟩)
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases i <;> rfl
  right_inv := by
    rintro (j | j) <;> rfl

/-- The two-summand case of `Parameter.SumGammaStatement`, for `IsBlockSum`. -/
theorem IsBlockSum.normalizedGamma_eq (hγ : SumGammaStatement.{u,u}) {p : ℕ} [Fact p.Prime]
    {F : PadicField.{u} p} {E : Extension F} {N N₁ N₂ : ℕ}
    {φ : LRep nonarchimedean (weilSubgroup F E) N}
    {φ₁ : LRep nonarchimedean (weilSubgroup F E) N₁}
    {φ₂ : LRep nonarchimedean (weilSubgroup F E) N₂} (h : IsBlockSum φ φ₁ φ₂)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) (z : ℂ) :
    normalizedGamma.{u,u} F E φ ψ μ z =
      normalizedGamma.{u,u} F E φ₁ ψ μ z * normalizedGamma.{u,u} F E φ₂ ψ μ z := by
  obtain ⟨e, g, hg⟩ := h
  let φs : ∀ i : Fin 2, LRep nonarchimedean (weilSubgroup F E) (![N₁, N₂] i) :=
    Fin.cons φ₁ (Fin.cons φ₂ finZeroElim)
  have hblock : ∀ t, Matrix.reindex (sigmaFinTwo N₁ N₂) (sigmaFinTwo N₁ N₂)
      (Matrix.blockDiagonal' fun i => ((φs i).val t).val) =
        Matrix.fromBlocks (φ₁.val t).val 0 0 (φ₂.val t).val := by
    intro t
    ext (a | a) (b | b) <;> simp [sigmaFinTwo, Matrix.blockDiagonal'_apply, φs] <;> rfl
  have key := (hγ F E φ φs ((sigmaFinTwo N₁ N₂).trans e) g ?_).2 ψ μ z
  · rw [Fin.prod_univ_two] at key
    exact key
  · intro t
    have h1 : ((g * φ.val t * g⁻¹ * g : ComplexGL N) : Matrix (Fin N) (Fin N) ℂ) =
        (g : Matrix (Fin N) (Fin N) ℂ) * (φ.val t).val := by
      simp [mul_assoc]
    rw [← h1, Units.val_mul, hg t, ← hblock t]
    rfl

/-- The quotient of `StarFactors.ratio` after replacing `ψ₀` and `φ_{π₀}`. -/
theorem StarFactors.ratio_with (Z : StarFactors.{u}) {n' : ℕ}
    (ψ₀' : ARep nonarchimedean (weilSubgroup Z.F Z.E) n')
    (φπ₀' : LRep nonarchimedean (weilSubgroup Z.F Z.E) n') (z : ℂ) :
    ({ Z with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' } : StarFactors.{u}).ratio z =
      normalizedGamma.{u,u} Z.F Z.E (tensorL (associatedArtinRep Z.conjugateGL)
        (associatedArtinRep ψ₀')) Z.ψE Z.μ z /
      normalizedGamma.{u,u} Z.F Z.E (tensorL (associatedArtinRep Z.conjugateGL) φπ₀')
        Z.ψE Z.μ z := by
  rcases Z with ⟨p, F, E, _ | s⟩ <;> rfl

namespace JacquetDataB
variable {X Y : StarCaseData.{u,g,r,i,o,w} W} {C : StarChain X.φ₀ X.p₀}

theorem mem_bottom : (C.ρ, C.d) ∈ X.φ₀ := C.mem C.d le_rfl C.dt rfl

theorem m_pos : 0 < C.m := Multiset.count_pos.mpr mem_bottom

/-- In case (b) the highest derivative at `ρ₁ ⊠ S_d` vanishes (Theorem C.4.3), for any
tempered representation whose character agrees with that of `π̂₀` on the blocks of `φ₀`. -/
theorem deriv_none {S : DerivativeSystem.{w,v} W} (hS : S.Criterion) (hB : C.CaseB)
    (σ τ : S.Rep) (hsub : ∀ j ∈ X.φ₀, j ∈ S.param σ)
    (hgen : ∀ c e, (c, e) ∈ X.φ₀ → S.gen σ c e = S.gen τ c e)
    (hp : ∀ c e, (c, e) ∈ X.φ₀ → X.p₀ c e = correction X.φ₀ c e * S.gen τ c e) :
    S.deriv C.ρ C.d σ = none := by
  have hmem : (C.ρ, C.d) ∈ X.φ₀ := mem_bottom
  rw [hS.deriv_eq_none_iff σ C.ρ C.d C.hd (hsub _ hmem)]
  obtain ⟨hl, hsign, -, -⟩ := hB
  by_cases hd : C.d = 2
  · right
    have h := hp C.ρ C.d hmem
    have hg := hgen C.ρ C.d hmem
    rw [hsign, hd] at h
    rw [hd] at hg
    simp only [formalValue, correction, Nat.sub_self, ite_true, even_two, one_mul] at h
    exact ⟨hd, by rw [hg, ← h]⟩
  · left
    have hd3 : 3 ≤ C.d := by have := C.hd; omega
    have hlow : (C.ρ, C.d - 2) ∈ X.φ₀ := hl.resolve_left hd
    refine ⟨hd3, hsub _ hlow, fun heq => ?_⟩
    have h1 := hp C.ρ C.d hmem
    have h2 := hp C.ρ (C.d - 2) hlow
    have hf : formalValue X.p₀ C.ρ (C.d - 2) = X.p₀ C.ρ (C.d - 2) := by
      simp only [formalValue]
      split_ifs with h0
      · omega
      · rfl
    have hev : Even (C.d - 2) ↔ Even C.d := by
      rw [Nat.even_sub (by omega)]
      simp
    have hc : correction X.φ₀ C.ρ (C.d - 2) = correction X.φ₀ C.ρ C.d := by
      simp only [correction, hev]
    have hc0 : correction X.φ₀ C.ρ C.d ≠ 0 := by
      unfold correction
      split_ifs
      · exact one_ne_zero
      · exact neg_ne_zero.mpr (pow_ne_zero _ (by norm_num))
    have hsq := hS.gen_sq σ C.ρ C.d (hsub _ hmem)
    rw [hgen C.ρ C.d hmem] at hsq heq
    rw [hgen C.ρ (C.d - 2) hlow] at heq
    have e := hsign
    rw [hf, h2, hc, h1, ← heq] at e
    have h0 : correction X.φ₀ C.ρ C.d * S.gen τ C.ρ C.d = 0 := by
      linear_combination e / 2
    rcases mul_eq_zero.mp h0 with h | h
    · exact hc0 h
    · rw [h] at hsq
      norm_num at hsq

variable (J : JacquetDataB.{u,g,r,i,o,w,v,s} X Y C)
include J

theorem count_eq : (J.S.param J.σ₀).count (C.ρ, C.d) = C.m := by
  rw [J.param₀]
  rfl

/-- Theorem C.4.4 (1) applied to `π̂₀`: the parameter of `π̂₀'` and the character transport. -/
theorem residual_spec (hB : C.CaseB) :
    J.S.param J.σ₀' = JacquetBlocks.residualB X.φ₀ C.ρ C.d C.m ∧
      ∀ c e, (c, e) ∈ J.S.param J.σ₀' → J.S.gen J.σ₀' c e = J.S.gen J.σ₀ c e := by
  have hnone : J.S.deriv C.ρ C.d J.σ₀ = none :=
    deriv_none J.criterion hB J.σ₀ J.σ₀ (fun j hj => by rw [J.param₀]; exact hj)
      (fun _ _ _ => rfl)
      (fun c e h => by rw [J.pairing₀ c e h, DerivativeSystem.cotValue, J.param₀])
  have hpos : 0 < (J.S.param J.σ₀).count (C.ρ, C.d) := by
    rw [J.count_eq]
    exact m_pos
  have hodd : Odd ((J.S.param J.σ₀).count (C.ρ, C.d)) := by
    rw [J.count_eq]
    exact hB.2.2.2
  obtain ⟨σ', hprev, hparam, hgen⟩ := J.oddRule J.σ₀ C.ρ C.d C.hd hpos hodd hnone
  have hσ : σ' = J.σ₀' := Option.some_injective _ (hprev.symm.trans J.residual)
  subst hσ
  refine ⟨?_, hgen⟩
  rw [hparam, J.count_eq, J.param₀]

/-- The smaller parameter: `φ₀' = φ₀ - (ρ₁ ⊠ S_d)^{m-1} + (ρ₁ ⊠ S_{d-2})^{m-1}`. -/
theorem param_eq (hB : C.CaseB) : Y.φ₀ = JacquetBlocks.residualB X.φ₀ C.ρ C.d C.m := by
  rw [← J.param₀']
  exact (J.residual_spec hB).1

theorem mem_iff (hB : C.CaseB) (j : W × ℕ) : j ∈ Y.φ₀ ↔ j ∈ X.φ₀ := by
  rw [J.param_eq hB]
  exact JacquetBlocks.mem_residualB rfl (fun hd => hB.1.resolve_left (by omega))

/-- The character transport `⟨·, π₀'⟩_{ψ₀'} = ⟨·, π₀⟩_{ψ₀}`. -/
theorem p₀_eq (hB : C.CaseB) {c : W} {e : ℕ} (h : (c, e) ∈ Y.φ₀) : Y.p₀ c e = X.p₀ c e := by
  have hX : (c, e) ∈ X.φ₀ := (J.mem_iff hB _).mp h
  have hY : (c, e) ∈ J.S.param J.σ₀' := by
    rw [J.param₀']
    exact h
  rw [J.pairing₀' c e h, J.pairing₀ c e hX, DerivativeSystem.cotValue, DerivativeSystem.cotValue,
    (J.residual_spec hB).2 c e hY, J.param₀', J.param₀, J.param_eq hB,
    JacquetBlocks.correction_residualB_odd (m := C.m) rfl hB.2.2.2]

/-- The induction measure `dim ψ₀` decreases by `2 (m-1) dim ρ₁`. -/
theorem n_lt (hB : C.CaseB) : Y.D.factors.n < X.D.factors.n := by
  rw [← X.degree, ← Y.degree, J.dim_eq, J.param_eq hB]
  exact JacquetBlocks.lt_residualB X.dim J.dim_pos rfl hB.2.2.1 C.hd

theorem b_eq : Y.D.b = X.D.b := by
  show Y.D.factors.b.val = X.D.factors.b.val
  rw [J.factors]

/-- `⟨s_u, π⟩_ψ = ⟨s_u, π'⟩_{ψ'}`. -/
theorem ambientValue_eq (hB : C.CaseB) : Y.D.ambientValue = X.D.ambientValue := by
  by_cases hsu : X.D.su = none
  · have hsu' : Y.D.su = none := J.type.mp hsu
    simp only [StarData.ambientValue, StarMember.value, hsu, hsu', AddChar.map_zero_eq_one]
  obtain ⟨TX, TY, hIX, hIY, hφX, hφY, hpX, hpY, hbX, hbY, hnX, hnY, πX, πY, hX, hY, vX, vY,
    amb⟩ := J.sign hsu
  rw [vX, vY]
  have NX := neighborSign J.S J.criterion TX hIX
  have NY := neighborSign J.S J.criterion TY hIY
  have hmem := J.mem_iff hB
  by_cases hU : ∃ e, (X.block, e) ∈ X.φ₀ ∧ X.D.b ≤ e
  · have hUX : ∃ e, (TX.b, e) ∈ TX.φ₀ ∧ TX.n ≤ e := by
      rw [hbX, hφX, hnX]
      exact hU
    have hUY : ∃ e, (TY.b, e) ∈ TY.φ₀ ∧ TY.n ≤ e := by
      rw [hbY, hφY, hnY]
      simpa only [hmem] using hU
    rw [NX.1 πX hX hUX, NY.1 πY hY hUY]
    simp only [Setting.dUp]
    rw [hpX, hpY, hbX, hbY, hφX, hφY, hnX, hnY, upperNeighbor_congr hmem]
    apply J.p₀_eq hB
    rw [hmem]
    exact (upperNeighbor_spec (upperLengths_nonempty_iff.mpr hU)).1
  by_cases hL : (∃ e, (X.block, e) ∈ X.φ₀ ∧ e < X.D.b) ∨ Even X.D.b
  · have hUX : ¬∃ e, (TX.b, e) ∈ TX.φ₀ ∧ TX.n ≤ e := by
      rw [hbX, hφX, hnX]
      exact hU
    have hUY : ¬∃ e, (TY.b, e) ∈ TY.φ₀ ∧ TY.n ≤ e := by
      rw [hbY, hφY, hnY]
      simpa only [hmem] using hU
    have hLX : (∃ e, (TX.b, e) ∈ TX.φ₀ ∧ e < TX.n) ∨ Even TX.n := by
      rw [hbX, hφX, hnX]
      exact hL
    have hLY : (∃ e, (TY.b, e) ∈ TY.φ₀ ∧ e < TY.n) ∨ Even TY.n := by
      rw [hbY, hφY, hnY]
      simpa only [hmem] using hL
    rw [NX.2.1 πX hX hUX hLX, NY.2.1 πY hY hUY hLY]
    simp only [Setting.dLow]
    rw [hpX, hpY, hbX, hbY, hφX, hφY, hnX, hnY, lowerNeighbor_congr hmem]
    unfold formalValue
    split_ifs with h0
    · rfl
    apply J.p₀_eq hB
    rw [hmem]
    by_cases hne : (lowerLengths X.φ₀ X.block X.D.b).Nonempty
    · exact (lowerNeighbor_spec hne).1
    · simp [lowerNeighbor, hne] at h0
  -- `2α + 1` odd and `ρ_GL` absent from `φ₀`: compare the Aubert duals directly.
  have hodd : ¬Even X.D.b := fun h => hL (Or.inr h)
  have hnone : ∀ e, (X.block, e) ∉ X.φ₀ := by
    intro e he
    by_cases hle : X.D.b ≤ e
    · exact hU ⟨e, he, hle⟩
    · exact hL (Or.inl ⟨e, he, by omega⟩)
  have hρ : X.block ≠ C.ρ := fun h => hnone C.d (h ▸ mem_bottom)
  have hparam : J.S.param (TX.dual πX) = X.φ₀ + Multiset.replicate 2 (X.block, X.D.b) := by
    rw [TX.param πX, hφX, hbX, hnX]
  have hsub : ∀ j ∈ X.φ₀, j ∈ J.S.param (TX.dual πX) := by
    rw [hparam]
    exact fun j hj => Multiset.mem_add.mpr (Or.inl hj)
  have hgen : ∀ c e, (c, e) ∈ X.φ₀ → J.S.gen (TX.dual πX) c e = J.S.gen TX.σ₀ c e :=
    fun c e h => TX.restrict πX c e (by rw [hφX]; exact h)
  have hp : ∀ c e, (c, e) ∈ X.φ₀ → X.p₀ c e = correction X.φ₀ c e * J.S.gen TX.σ₀ c e := by
    intro c e h
    have := TX.pairing₀ c e (by rw [hφX]; exact h)
    rw [hpX, hφX] at this
    exact this
  have hdn := deriv_none J.criterion hB (TX.dual πX) TX.σ₀ hsub hgen hp
  have hcount : (J.S.param (TX.dual πX)).count (C.ρ, C.d) = C.m := by
    rw [hparam, Multiset.count_add, Multiset.count_replicate]
    split_ifs with h0
    · exact absurd (congrArg Prod.fst h0) hρ
    · rfl
  obtain ⟨σ', hprev, -, hgen'⟩ := J.oddRule (TX.dual πX) C.ρ C.d C.hd
    (by rw [hcount]; exact m_pos) (by rw [hcount]; exact hB.2.2.2) hdn
  have hσ : σ' = TY.dual πY := Option.some_injective _ (hprev.symm.trans (amb hodd hnone))
  subst hσ
  have hg := hgen' TY.b TY.n ((TY.mem_param πY).mpr (Or.inr rfl))
  rw [TY.pairing πY TY.b TY.n TY.gl_mem, TX.pairing πX TX.b TX.n TX.gl_mem, hg, hφX, hφY,
    hbX, hbY, hnX, hnY, correction_add_pair _ _ Iff.rfl, correction_add_pair _ _ Iff.rfl,
    J.param_eq hB, JacquetBlocks.correction_residualB_odd (m := C.m) rfl hB.2.2.2]

/-- The gamma comparison of §7.5: the two quotients agree on a punctured neighbourhood. -/
theorem ratio_eq (hγ : SumGammaStatement.{u,u}) :
    X.D.factors.ratio =ᶠ[𝓝[≠] 0] Y.D.factors.ratio := by
  let G := associatedArtinRep X.D.factors.conjugateGL
  have hX : ∀ z, X.D.factors.ratio z =
      normalizedGamma.{u,u} X.D.factors.F X.D.factors.E
          (tensorL G (associatedArtinRep X.D.factors.ψ₀)) X.D.factors.ψE X.D.factors.μ z /
        normalizedGamma.{u,u} X.D.factors.F X.D.factors.E (tensorL G X.D.factors.φπ₀)
          X.D.factors.ψE X.D.factors.μ z := fun _ => rfl
  have hY : ∀ z, Y.D.factors.ratio z =
      normalizedGamma.{u,u} X.D.factors.F X.D.factors.E
          (tensorL G (associatedArtinRep J.ψ₀')) X.D.factors.ψE X.D.factors.μ z /
        normalizedGamma.{u,u} X.D.factors.F X.D.factors.E (tensorL G J.φπ₀')
          X.D.factors.ψE X.D.factors.μ z := by
    intro z
    rw [J.factors]
    exact StarFactors.ratio_with _ _ _ z
  have h1 := fun z =>
    IsBlockSum.normalizedGamma_eq hγ (J.split.tensor G) X.D.factors.ψE X.D.factors.μ z
  have h2 := fun z =>
    IsBlockSum.normalizedGamma_eq hγ (J.splitP.tensor G) X.D.factors.ψE X.D.factors.μ z
  have h3 := fun z =>
    IsBlockSum.normalizedGamma_eq hγ (J.split'.tensor G) X.D.factors.ψE X.D.factors.μ z
  have h4 := fun z =>
    IsBlockSum.normalizedGamma_eq hγ (J.splitL.tensor G) X.D.factors.ψE X.D.factors.μ z
  filter_upwards [normalizedGamma_eventually_ne_zero (tensorL G J.Q) X.D.factors.ψE
    X.D.factors.μ 0] with z hz
  rw [hX z, hY z, h1 z, h2 z, h3 z, h4 z, ← mul_assoc, mul_div_mul_right _ _ hz]

theorem equation (hγ : SumGammaStatement.{u,u}) (hB : C.CaseB)
    (hY : Y.D.Equation) : X.D.Equation := by
  unfold StarData.Equation Langlands.Endoscopy.LocalFactor.ExtendsAtZero at *
  obtain ⟨f, hf, hf0, hfe⟩ := hY
  refine ⟨f, hf, ?_, (J.ratio_eq hγ).trans hfe⟩
  rw [hf0, J.b_eq, J.ambientValue_eq hB, J.residualValue]

end JacquetDataB

/-- AGIKMS §7.5, conditional on multiplicativity of normalized gamma factors on
block-diagonal sums. -/
theorem jacquetCaseB : JacquetCaseBStatement.{u,g,r,i,o,w,v,s} := by
  intro hγ W _ X Y C hB J
  exact ⟨J.n_lt hB, J.equation hγ hB⟩

end Langlands.Endoscopy.CoTempered
