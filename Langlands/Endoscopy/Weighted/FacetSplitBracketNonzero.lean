import Langlands.Endoscopy.Weighted.FacetSplitBracketNonzeroStatement
import Langlands.Endoscopy.Weighted.PinnedRoots
import Langlands.GroupScheme.Lie.WeightSpaceBracket
import Langlands.GroupScheme.Reductive.SplitKillingForm
import Mathlib.LinearAlgebra.RootSystem.Chain

/-! # Nonvanishing of root brackets on a split chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

universe i x y r
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

/-- Along a string of weight spaces `W n`, lines for `0 ≤ n ≤ q` and zero for `n = q + 1`,
on which `e` raises and `f` lowers the index and `⁅e, f⁆` acts on `W n` by `κ (P + 2n)`, the
operator `w ↦ ⁅f, ⁅e, w⁆⁆` acts on `W m` by `κ (q - m) (P + q + m + 1)`. -/
theorem string_lie_lie {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (W : ℤ → Submodule K L) (e f : L) (κ P : K) (q : ℕ)
    (he : ∀ n : ℤ, ∀ w ∈ W n, ⁅e, w⁆ ∈ W (n + 1))
    (hf : ∀ n : ℤ, ∀ w ∈ W n, ⁅f, w⁆ ∈ W (n - 1))
    (hh : ∀ n : ℤ, ∀ w ∈ W n, ⁅⁅e, f⁆, w⁆ = (κ * (P + 2 * n)) • w)
    (hline : ∀ n : ℤ, 0 ≤ n → n ≤ q →
      ∃ y ∈ W n, y ≠ 0 ∧ ∀ w ∈ W n, ∃ t : K, w = t • y)
    (htop : W (q + 1) = ⊥) (m : ℕ) (hm : m ≤ q) :
    ∀ w ∈ W m, ⁅f, ⁅e, w⁆⁆ = (κ * ((q : K) - m) * (P + q + m + 1)) • w := by
  have key : ∀ d m : ℕ, m + d = q →
      ∀ w ∈ W m, ⁅f, ⁅e, w⁆⁆ = (κ * ((q : K) - m) * (P + q + m + 1)) • w := by
    intro d
    induction d with
    | zero =>
      intro m hm w hw
      have hmq : m = q := by omega
      subst hmq
      have h0 : ⁅e, w⁆ = 0 := by
        have := he m w hw
        rwa [htop, Submodule.mem_bot] at this
      rw [h0, lie_zero, sub_self, mul_zero, zero_mul, zero_smul]
    | succ d ih =>
      intro m hm w hw
      obtain ⟨x, hx, -, hxs⟩ := hline m (by positivity) (by exact_mod_cast (by omega : m ≤ q))
      obtain ⟨y, hy, hy0, hys⟩ := hline ((m : ℤ) + 1) (by positivity)
        (by exact_mod_cast (by omega : m + 1 ≤ q))
      obtain ⟨α, hα⟩ := hys _ (he m x hx)
      obtain ⟨β, hβ⟩ := hxs _ (by simpa using hf ((m : ℤ) + 1) y hy)
      have hih := ih (m + 1) (by omega) y (by exact_mod_cast hy)
      have hj := hh ((m : ℤ) + 1) y hy
      rw [lie_lie, hβ, lie_smul, hα, smul_smul, hih, ← sub_smul] at hj
      have hsc : β * α - κ * ((q : K) - ((m + 1 : ℕ) : K)) * (P + q + ((m + 1 : ℕ) : K) + 1) -
          κ * (P + 2 * (((m : ℤ) + 1 : ℤ) : K)) = 0 := by
        have := sub_eq_zero.mpr hj
        rw [← sub_smul] at this
        exact (smul_eq_zero.mp this).resolve_right hy0
      obtain ⟨t, rfl⟩ := hxs w hw
      have hqK : (q : K) = m + d + 1 := by rw [← hm]; push_cast; ring
      simp only [lie_smul, hα, hβ, smul_smul]
      congr 1
      push_cast at hsc
      rw [hqK] at hsc ⊢
      linear_combination t * hsc
  exact key (q - m) m (by omega)

/-- A bracket equal to a multiple of a toral vector acts on a weight space by the
corresponding multiple of the tangent character value. -/
theorem lie_lie_toral {K : Type r} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] {p : SplitPinning G} (ξ : lieKernel p.torus.toGrp K) (κ : K)
    {e f w : Additive (lieKernel G K)} (hef : ⁅e, f⁆ = κ • toralVector p ξ)
    {α : characterLattice p.torus} (hw : w ∈ weightSpace p.inclusion α) :
    ⁅⁅e, f⁆, w⁆ = (κ * (Lie.characterValue α ξ.val : DualNumber K).snd) • w := by
  rw [hef, smul_lie, PinnedOrbit.toral_bracket ξ hw, smul_smul]

/-- **Root brackets for a split pinning.** Let `p` be a split pinning of `G` over a field
`K` in which `1, …, 4` do not vanish, and let `X c` be nonzero vectors of the root spaces. If
`⁅X_i, X_{-i}⁆ = κ • H` with `κ ≠ 0` and `H` a toral vector acting on the weight `ψ` by
`⟨ψ, i^∨⟩`, then `⁅X_i, X_j⁆ ≠ 0` whenever the sum of the roots of `i` and `j` is a root. -/
theorem SplitPinning.lie_ne_zero {K : Type r} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (p : SplitPinning G)
    (X : p.rootIndex → Additive (lieKernel G K))
    (hmem : ∀ c, X c ∈ weightSpace p.inclusion (p.rootDatum.root c)) (hX0 : ∀ c, X c ≠ 0)
    (hK : ∀ n : ℕ, 0 < n → n < 5 → (n : K) ≠ 0)
    {i j : p.rootIndex} {κ : K} (hκ0 : κ ≠ 0) (ξ : lieKernel p.torus.toGrp K)
    (hξ : ∀ ψ : characterLattice p.torus, (Lie.characterValue ψ ξ.val : DualNumber K).snd =
      ((p.rootDatum.toLinearMap ψ (p.rootDatum.coroot i) : ℤ) : K))
    (hκ : ⁅X i, X (p.rootDatum.reflectionPerm i i)⁆ = κ • toralVector p ξ)
    (hsum : p.rootDatum.root i + p.rootDatum.root j ∈ Set.range p.rootDatum.root) :
    ⁅X i, X j⁆ ≠ 0 := by
  classical
  have := p.isReduced
  let P := p.rootDatum
  have hli : LinearIndependent ℤ ![P.root i, P.root j] :=
    P.linearIndependent_of_add_mem_range_root' hsum
  have htop1 : 1 ≤ P.chainTopCoeff i j := P.one_le_chainTopCoeff_of_root_add_mem hsum
  have hdiff : (P.chainBotCoeff i j : ℤ) - P.chainTopCoeff i j = P.pairingIn ℤ j i :=
    P.chainBotCoeff_sub_chainTopCoeff hli
  have hle3 : P.chainBotCoeff i j + P.chainTopCoeff i j ≤ 3 :=
    P.chainBotCoeff_add_chainTopCoeff_le_three
  have hrange (z : ℤ) : P.root j + z • P.root i ∈ Set.range P.root ↔
      z ∈ Set.Icc (-(P.chainBotCoeff i j : ℤ)) (P.chainTopCoeff i j) :=
    P.root_add_zsmul_mem_range_iff hli
  let i' := P.reflectionPerm i i
  have hi' : P.root i' = -P.root i := by
    rw [P.root_reflectionPerm, P.reflection_apply_self]
  have hmem' : X i' ∈ weightSpace p.inclusion (-P.root i) := hi' ▸ hmem i'
  let W := fun n : ℤ => weightSpace p.inclusion (P.root j + n • P.root i)
  have he (n : ℤ) (w) (hw : w ∈ W n) : ⁅X i, w⁆ ∈ W (n + 1) := by
    have := Lie.lie_mem_weightSpace_add p.inclusion (hmem i) hw
    convert this using 2
    rw [add_smul, one_smul]
    abel
  have hf (n : ℤ) (w) (hw : w ∈ W n) : ⁅X i', w⁆ ∈ W (n - 1) := by
    have := Lie.lie_mem_weightSpace_add p.inclusion hmem' hw
    convert this using 2
    rw [sub_smul, one_smul]
    abel
  have hpij : P.pairing j i = P.pairingIn ℤ j i := by
    simpa using (P.algebraMap_pairingIn ℤ j i).symm
  have hh (n : ℤ) (w) (hw : w ∈ W n) : ⁅⁅X i, X i'⁆, w⁆ =
      (κ * (((P.pairingIn ℤ j i : ℤ) : K) + 2 * n)) • w := by
    rw [lie_lie_toral ξ κ hκ hw, hξ]
    congr 2
    rw [map_add, map_zsmul, LinearMap.add_apply, LinearMap.smul_apply,
      P.root_coroot_two, RootPairing.root_coroot_eq_pairing, hpij, smul_eq_mul]
    push_cast
    ring
  have hline (n : ℤ) (h0 : 0 ≤ n) (hn : n ≤ P.chainTopCoeff i j) :
      ∃ y ∈ W n, y ≠ 0 ∧ ∀ w ∈ W n, ∃ t : K, w = t • y := by
    obtain ⟨c, hc⟩ := (hrange n).mpr ⟨by omega, hn⟩
    show ∃ y ∈ weightSpace p.inclusion (P.root j + n • P.root i), y ≠ 0 ∧
      ∀ w ∈ weightSpace p.inclusion (P.root j + n • P.root i), ∃ t : K, w = t • y
    rw [← hc]
    refine ⟨X c, hmem c, hX0 c, ?_⟩
    intro w hw
    have hfin := SplitKillingForm.finrank_weightSpace_root p.isConnectedReductive
      p.isSplitTorus p.inclusion p.isMaximalTorus P p.isRootDatum c
    obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero'
      (⟨X c, hmem c⟩ : weightSpace p.inclusion (P.root c))
      (fun h0 => hX0 c (congrArg Subtype.val h0))).mp hfin ⟨w, hw⟩
    exact ⟨t, (congrArg Subtype.val ht).symm⟩
  have htop : W ((P.chainTopCoeff i j : ℤ) + 1) = ⊥ := by
    have hnot : P.root j + ((P.chainTopCoeff i j : ℤ) + 1) • P.root i ∉ Set.range P.root := by
      rw [hrange]
      intro hm
      have := hm.2
      omega
    have hne : P.root j + ((P.chainTopCoeff i j : ℤ) + 1) • P.root i ≠ 0 := by
      intro h0
      have := LinearIndependent.pair_iff.mp hli ((P.chainTopCoeff i j : ℤ) + 1) 1
        (by rw [one_smul, add_comm]; exact h0)
      omega
    by_contra hW
    apply hnot
    rw [show Set.range P.root = roots p.inclusion from p.isRootDatum.2.1]
    exact ⟨hne, hW⟩
  have hb0 : X j ∈ W ((0 : ℕ) : ℤ) := by
    show X j ∈ weightSpace p.inclusion (P.root j + ((0 : ℕ) : ℤ) • P.root i)
    rw [Nat.cast_zero, zero_smul, add_zero]
    exact hmem j
  have key := string_lie_lie W (X i) (X i') κ ((P.pairingIn ℤ j i : ℤ) : K)
    (P.chainTopCoeff i j) he hf hh hline htop 0 (Nat.zero_le _) (X j) hb0
  intro hzero
  rw [hzero, lie_zero] at key
  have hc := (smul_eq_zero.mp key.symm).resolve_right (hX0 j)
  have hP : ((P.pairingIn ℤ j i : ℤ) : K) =
      (P.chainBotCoeff i j : K) - P.chainTopCoeff i j := by
    rw [← hdiff]
    push_cast
    ring
  rw [hP] at hc
  have hlt : P.chainTopCoeff i j * (P.chainBotCoeff i j + 1) < 5 := by
    generalize P.chainTopCoeff i j = t at htop1 hle3 ⊢
    generalize P.chainBotCoeff i j = s at hle3 ⊢
    have : t ≤ 3 := by omega
    interval_cases t <;> omega
  apply hK _ (Nat.mul_pos (by omega) (by omega)) hlt
  have hc' : κ * ((P.chainTopCoeff i j : K) * ((P.chainBotCoeff i j : K) + 1)) = 0 := by
    rw [← hc]
    push_cast
    ring
  push_cast
  exact (mul_eq_zero.mp hc').resolve_left hκ0

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance bracketAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance bracketFiniteTypeBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType (extG G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

/-- The natural numbers `1, …, 4` do not vanish in the algebraic closure of a field of
characteristic at least `5`. -/
theorem natCast_ne_zero_of_lt_five (hp : 5 ≤ ringChar k) {n : ℕ} (h0 : 0 < n) (h5 : n < 5) :
    (n : kbar) ≠ 0 := by
  intro hn
  have hk : (n : k) = 0 := by
    apply (algebraMap k kbar).injective
    rw [map_natCast, hn, map_zero]
  rw [ringChar.spec] at hk
  have := Nat.le_of_dvd h0 hk
  omega

/-- **Root brackets on a split chart.** In characteristic at least `5`, if opposite root
vectors bracket to nonzero multiples of the coroot toral vectors, then `⁅X_a, X_b⁆ ≠ 0`
whenever `a + b` is a root. -/
theorem SplitChart.raw_lie_ne_zero (S : SplitChart R k) (hp : 5 ≤ ringChar k)
    (htoral : ∀ a b : R, D.datum.root b = -D.datum.root a → ∃ κ : AlgebraicClosure k, κ ≠ 0 ∧
      ⁅S.raw a, S.raw b⁆ = κ • (Lie.kernelBaseChangeLinearEquiv k (AlgebraicClosure k) S.G
        (AlgebraicClosure k)).symm (S.expand ((Algebra.linearMap ℤ (AlgebraicClosure k)).comp
          (D.datum.toLinearMap.flip (D.datum.coroot a)), 0)))
    {a b d : R} (h : D.datum.root d = D.datum.root a + D.datum.root b) :
    ⁅S.raw a, S.raw b⁆ ≠ 0 := by
  let p := S.p.toSplitPinning
  let ia := S.L.index.symm a
  let jb := S.L.index.symm b
  have hroot (c : R) : p.rootDatum.root (S.L.index.symm c) = S.L.weight (D.datum.root c) := by
    rw [← S.L.root, Equiv.apply_symm_apply]
  have hmem (c : p.rootIndex) :
      S.raw (S.L.index c) ∈ weightSpace p.inclusion (p.rootDatum.root c) := by
    rw [← S.L.root]
    exact S.mem _
  have hsum : p.rootDatum.root ia + p.rootDatum.root jb ∈ Set.range p.rootDatum.root :=
    ⟨S.L.index.symm d, by rw [hroot, hroot, hroot, h, map_add]⟩
  let ia' := p.rootDatum.reflectionPerm ia ia
  have hneg : D.datum.root (S.L.index ia') = -D.datum.root a := by
    apply S.L.weight.injective
    rw [S.L.root, p.rootDatum.root_reflectionPerm, p.rootDatum.reflection_apply_self, map_neg,
      ← hroot]
  obtain ⟨κ, hκ0, hκ⟩ := htoral a (S.L.index ia') hneg
  obtain ⟨ξ, hξ, hexp⟩ := S.toral ((Algebra.linearMap ℤ (AlgebraicClosure k)).comp
    (D.datum.toLinearMap.flip (D.datum.coroot a)))
  rw [hexp, LinearEquiv.symm_apply_apply] at hκ
  have hξ' (ψ : characterLattice p.torus) : (Lie.characterValue ψ ξ.val : DualNumber kbar).snd =
      ((p.rootDatum.toLinearMap ψ (p.rootDatum.coroot ia) : ℤ) : kbar) := by
    have hia : S.L.index ia = a := Equiv.apply_symm_apply _ _
    rw [← hξ, ← S.L.weight.apply_symm_apply ψ, S.L.coordinates_apply, S.L.pairing ia, hia]
    rfl
  have hXa : S.raw (S.L.index ia) = S.raw a := congrArg S.raw (Equiv.apply_symm_apply _ _)
  have hXb : S.raw (S.L.index jb) = S.raw b := congrArg S.raw (Equiv.apply_symm_apply _ _)
  have hne := SplitPinning.lie_ne_zero p (fun c => S.raw (S.L.index c)) hmem
    (fun c => S.nonzero _) (fun n h0 h5 => natCast_ne_zero_of_lt_five hp h0 h5) hκ0 ξ hξ'
    (by
      show ⁅S.raw (S.L.index ia), S.raw (S.L.index ia')⁆ = _
      rw [hXa]
      exact hκ)
    hsum
  change ⁅S.raw (S.L.index ia), S.raw (S.L.index jb)⁆ ≠ 0 at hne
  rwa [hXa, hXb] at hne

/-- Proof of `SplitBracketNonzeroStatement`. -/
theorem splitBracketNonzero : SplitBracketNonzeroStatement.{i,x,y,r} := by
  intro D R k _ S hp htoral a b d h
  exact S.raw_lie_ne_zero hp htoral h

end Langlands.Endoscopy.Weighted.Facet
