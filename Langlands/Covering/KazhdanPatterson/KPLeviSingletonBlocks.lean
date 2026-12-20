import Langlands.Covering.KazhdanPatterson.KPLeviSeparateParameter
import Langlands.Representation.Archimedean.UnitaryCommutant
import Mathlib.Tactic.FinCases

/-! # Singleton blocks in the proper Levi parameter criterion -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Global GeneralLinear NumberField IsDedekindDomain KTheory
open Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity Langlands.Unramified
open Langlands.Analysis
open scoped _root_.InnerProductSpace ComplexConjugate
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- A commuting factor with abelian image is central, so its action is scalar. -/
theorem IsCentralizerFactor.finite_of_commute {M G E : Type} [Group M] [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [Nontrivial E]
    {ρ : Representation ℂ M E} {j : G →* M} (hj : IsCentralizerFactor j)
    (hc : ∀ g h, Commute (j g) (j h)) (hn : ∀ m x, ‖ρ m x‖ = ‖x‖)
    (hi : IsIrreducibleAction ρ) (v : E) : HasFiniteCyclicCoefficients (ρ.comp j) v := by
  let π := boundedAction ρ hn
  have hs (g : G) := Langlands.Archimedean.exists_eq_scalar_of_unitary_commute π
    (fun m => inner_map_map_of_norm hn m) ⟨inferInstance,hi⟩ (π (j g)) (by
      intro m
      obtain ⟨a,ha,b,rfl⟩ := hj m
      exact ((ha g).symm.mul_right (hc g b)).map π)
  choose χ hχ using hs
  refine ⟨Submodule.span ℂ {fun g => conj (χ g)},inferInstance,fun A _ => ?_⟩
  apply Submodule.mem_span_singleton.mpr
  refine ⟨⟪v,A v⟫_ℂ,?_⟩
  funext g
  change ⟪v,A v⟫_ℂ * conj (χ g) = ⟪π (j g) v,A v⟫_ℂ
  rw [hχ, smul_apply, ContinuousLinearMap.id_apply, inner_smul_left, mul_comm]

private theorem higher_blocks {M E ι : Type} [Group M] {G : ι → Type}
    [∀ i, Group (G i)] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [Nontrivial E] (ρ : Representation ℂ M E) (j : ∀ i, G i →* M)
    (hn : ∀ m x, ‖ρ m x‖ = ‖x‖) (hi : IsIrreducibleAction ρ)
    (d : ι → ℕ) (hd : ∀ i, 0 < d i) (hj : ∀ i, IsCentralizerFactor (j i))
    (hc : ∀ i, d i = 1 → ∀ g h, Commute (j i g) (j i h))
    (hf : ∀ i, 1 < d i → ∃ v, v ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp (j i)) v) :
    ∀ i, ∃ v, v ≠ 0 ∧ HasFiniteCyclicCoefficients (ρ.comp (j i)) v := by
  intro i
  rcases (Nat.succ_le_of_lt (hd i)).eq_or_lt with h | h
  · obtain ⟨v,hv⟩ := exists_ne (0 : E)
    exact ⟨v,hv,(hj i).finite_of_commute (hc i h.symm) hn hi v⟩
  · exact hf i h

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (B : BlockShape (r+1))
local notation "P" => kpNumberFieldAdelicProjection C.datum

private theorem singleton_scalar {d : ℕ} (hd : d = 1) (g : AdelicGL K d) :
    g ∈ (scalar : Ideles K →* AdelicGL K d).range := by
  subst d
  refine ⟨determinant g,?_⟩
  apply Units.ext
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.GeneralLinearGroup.coe_scalar]

namespace KPTraceCoverData

theorem powerBlockCommute_self (i : Fin B.length) (hi : B.size i = 1) (g h) :
    Commute (C.powerBlockInclusion B i g) (C.powerBlockInclusion B i h) := by
  have hg : g.val ∈ blockScalarPreimage (coveredBlockProjection P B i) := singleton_scalar hi _
  exact (C.blockScalar_commute_power B (Nat.succ_pos r) i ⟨g.val,hg⟩ h).map
    (coveredBlock P B i).subtype

namespace LeviSummand
variable {C B} {Q : C.LeviQuotientData B} (S : C.LeviSummand B Q)

/-- Only blocks of size at least two require a coefficient bound. -/
def HasHigherBlockCoefficients : Prop :=
  ∀ i, 1 < B.size i → ∃ x : S.val, x ≠ 0 ∧
    HasFiniteCyclicCoefficients (S.action.comp (C.powerBlockInclusion B i)) x

theorem separate_of_higher (h1 : KPMezoAssumptionOne n (r+1) c)
    (hf : S.HasHigherBlockCoefficients) : S.HasSeparateCoefficients := by
  have := S.completeSpace
  have := S.nontrivial
  exact higher_blocks S.action (C.powerBlockInclusion B) S.norm_action S.irreducible_action
    B.size B.positive (C.powerBlockFactor B h1) (C.powerBlockCommute_self B) hf

end LeviSummand
end KPTraceCoverData

private theorem size_bound {l : Fin k → ℕ} (hs : ∑ i, (l i + 1) = r+1) (hm : r+1 ≤ k)
    (i : Fin k) : ¬ 1 < l i + 1 := by
  have hsum := hs
  rw [Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hsum
  have hle : l i ≤ ∑ j, l j := Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

/-- At maximal block count local induction in the summand suffices. -/
theorem KPLeviParameter.of_minimalParabolic [CompactSpace (AdeleQuotient K)]
    {C : KPTraceCoverData hζ (r+1) c} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
    {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k) (hm : r+1 ≤ k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (S : C.LeviSummand (kpLeviShape l hs) Q) (hl : S.Induces V u) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u := by
  exact .of_separateCoefficients h1 hk e he Q S hl (S.separate_of_higher h1
    (fun i hi => (size_bound hs hm i hi).elim))

end Langlands.KazhdanPatterson
