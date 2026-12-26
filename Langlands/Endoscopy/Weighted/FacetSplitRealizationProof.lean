import Langlands.Endoscopy.Weighted.FacetSplitBracketNonzero
import Langlands.Endoscopy.Weighted.FacetSplitChartRelations
import Langlands.Endoscopy.Weighted.FacetTransportGenerationProof

/-! # Rational split charts realize the tame transport

A chart over the local field and a split chart over the residue field normalized by the same
words share their integral structure constants. The Galois action on the chart turns these
constants into multiplicative relations between the residues of the transport data, and these
relations are exactly what the split chart needs in order to realize every tame operator.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie GeometricLie

universe i x y r u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k
local notation "extS" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance realizationSplitAffine {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extS G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance realizationRootsFinite {T : Set D.I} : Fintype T := Fintype.ofFinite T

section Rank

omit [Finite k] in
/-- A root that is the sum of two roots forces two independent roots, since the datum is
reduced. -/
theorem two_le_finrank_of_add {a b d : R}
    (h : D.datum.root d = D.datum.root a + D.datum.root b) : 2 ≤ Module.finrank ℤ D.X := by
  have hne : ∀ e : D.I, D.datum.root e ≠ 0 := fun e => D.datum.ne_zero e
  have hab : (a : D.I) ≠ b := by
    intro e
    rw [← e] at h
    have hdep : ¬ LinearIndependent ℤ ![D.datum.root d, D.datum.root a] := by
      rw [LinearIndependent.pair_iff]
      intro H
      have e1 := H 1 (-2) (by rw [h, one_smul, neg_smul, two_smul, add_neg_cancel])
      exact one_ne_zero e1.1
    rcases RootPairing.IsReduced.eq_or_eq_neg (P := D.datum) _ _ hdep with e1 | e1
    · rw [h] at e1
      exact hne a (by simpa using e1)
    · rw [h] at e1
      apply hne a
      have e3 : (3 : ℤ) • D.datum.root a = 0 := by
        rw [show (3 : ℤ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul, e1,
          neg_add_cancel]
      exact (smul_eq_zero.mp e3).resolve_left (by norm_num)
  have hab' : D.datum.root a ≠ -D.datum.root b := by
    intro e
    apply hne d
    rw [h, e, neg_add_cancel]
  have hli := RootPairing.IsReduced.linearIndependent D.datum hab hab'
  have e4 := hli.fintype_card_le_finrank
  simpa using e4

omit [Finite k] in
/-- When there is a root triple, the Waldspurger bound forces the residue characteristic to be
at least `5`. -/
theorem five_le_of_good {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) {a b d : R}
    (h : D.datum.root d = D.datum.root a + D.datum.root b) : 5 ≤ ringChar k := by
  have h2 := two_le_finrank_of_add h
  have h4 : 4 ≤ ringChar k := by
    have := hp.2.1
    omega
  have hprime := hp.1
  by_contra hlt
  have e : ringChar k = 4 := by omega
  rw [e] at hprime
  exact absurd hprime (by norm_num)

end Rank

section Split

omit [Finite k] in
/-- The multipliers of a tame operator are nonzero. -/
theorem TameOperator.multiplier_ne_zero' (τ : TameOperator k) (s : ℚ) : τ.multiplier s ≠ 0 := by
  unfold TameOperator.multiplier
  split
  · exact zpow_ne_zero _ (Units.ne_zero _)
  · exact one_ne_zero

omit [Finite k] in
/-- The multiplier of a tame operator at depth `0` is `1`. -/
theorem TameOperator.multiplier_zero' (τ : TameOperator k) : τ.multiplier 0 = 1 := by
  unfold TameOperator.multiplier
  split <;> simp

omit [Finite k] in
/-- A bracket relation between root vectors after base change descends to the vectors in the
Lie algebra of the base-changed split group. -/
theorem SplitChart.lie_raw_of_root (S : SplitChart R k) {a c : R}
    {Z : Additive (lieKernel (extS S.G) kbar)}
    (H : ⁅S.root a, S.root c⁆ = Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar Z) :
    ⁅S.raw a, S.raw c⁆ = Z := by
  apply (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).injective
  rw [Lie.kernelBaseChangeLinearEquiv_lie]
  exact H

omit [Finite k] in
/-- In characteristic different from `2`, the toral vectors of the coroots of a split chart are
nonzero. -/
theorem SplitChart.corootVector_ne_zero (S : SplitChart R k) (h2 : (2 : kbar) ≠ 0) (a : R) :
    S.corootVector a ≠ 0 := by
  intro h0
  rw [SplitChart.corootVector, LinearEquiv.map_eq_zero_iff] at h0
  have e := congrArg Prod.fst (S.expand.injective (h0.trans (map_zero S.expand).symm))
  have e' := LinearMap.congr_fun e (D.datum.root a)
  rw [corootPoint, LinearMap.comp_apply, LinearMap.flip_apply, RootPairing.root_coroot_two] at e'
  apply h2
  simpa using e'

/-- **Rational split charts realize the tame transport**, given the nonvanishing of the
brackets of root vectors on root triples. -/
theorem SplitChart.realizes_of_normalized {C : Chart R P} {S : SplitChart R k} {w : Words W}
    {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ} (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w) (ht : C.Realizes t)
    (hv : t.Position v) (htame : ∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den)
    (hS : S.NormalizedBy w)
    (hnz : 5 ≤ ringChar k →
      (∀ a b : R, D.datum.root b = -D.datum.root a → ∃ κ : kbar, κ ≠ 0 ∧
        ⁅S.raw a, S.raw b⁆ = κ • (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm
          (S.expand ((Algebra.linearMap ℤ kbar).comp
            (D.datum.toLinearMap.flip (D.datum.coroot a)), 0))) →
      ∀ {a b d : R}, D.datum.root d = D.datum.root a + D.datum.root b →
        ⁅S.raw a, S.raw b⁆ ≠ 0) :
    S.Realizes t v := by
  intro τ
  obtain ⟨H, hH, hfin⟩ := weightImageStatement ht
  have hw : IsOfFinOrder (t.weight τ) := by
    have hmem : t.weight τ ∈ H := by
      rw [← SetLike.mem_coe, hH]
      exact ⟨τ, rfl⟩
    exact H.subtype.isOfFinOrder (isOfFinOrder_of_finite (⟨t.weight τ, hmem⟩ : H))
  have hopp : ∀ a b : R, D.datum.root b = -D.datum.root a → ∃ n : ℤ, (n : kbar) ≠ 0 ∧
      ⁅C.root a, C.root b⁆ = n • C.expand (toralCoroot K a, 0) ∧
      ⁅S.raw a, S.raw b⁆ = (n : kbar) • S.corootVector a := by
    intro a b hb
    obtain ⟨n, -, hn', h1, h2⟩ := exists_bracket_normalized_opposite hp hr hC hS hb
    refine ⟨n, hn', h1, S.lie_raw_of_root ?_⟩
    rw [map_smul, SplitChart.corootVector, LinearEquiv.apply_symm_apply, Int.cast_smul_eq_zsmul]
    exact h2
  have htri : ∀ a b d : R, D.datum.root d = D.datum.root a + D.datum.root b → ∃ n : ℤ,
      ⁅C.root a, C.root b⁆ = n • C.root d ∧ ⁅S.raw a, S.raw b⁆ = (n : kbar) • S.raw d := by
    intro a b d hd
    obtain ⟨n, h1, h2⟩ := exists_bracket_normalized hp hr hC hS hd
    refine ⟨n, h1, S.lie_raw_of_root ?_⟩
    rw [map_smul, Int.cast_smul_eq_zsmul]
    exact h2
  have hcv : ∀ a : R, S.corootVector a ≠ 0 := fun a =>
    S.corootVector_ne_zero (two_ne_zero_bar hp hr a) a
  have hden : ∀ a : R, ¬ ringChar k ∣ (-v (D.datum.root a)).den := fun a => by
    rw [Rat.neg_den]
    exact htame a
  let c : R → kbarˣ := fun a => Units.mk0 ((t.residue τ a : kbar) *
    τ.multiplier (-v (D.datum.root a))) (mul_ne_zero (Units.ne_zero _)
      (TameOperator.multiplier_ne_zero' τ _))
  refine S.realizes_of_relations t v τ hw (fun a χ => ht.coroot τ a χ) c (fun a => rfl)
    ?_ ?_ ?_ ?_ ?_
  · intro a b d hd
    refine hnz (five_le_of_good hp hr hd) (fun a' b' hb' => ?_) hd
    obtain ⟨n, hn, -, h2⟩ := hopp a' b' hb'
    exact ⟨n, hn, h2⟩
  · intro a b hb
    obtain ⟨n, hn, -, h2⟩ := hopp a b hb
    rw [h2]
    exact smul_ne_zero hn (hcv a)
  · intro a b hb
    obtain ⟨n, -, -, h2⟩ := hopp a b hb
    exact ⟨n, h2⟩
  · intro a b d κ κ' hd e e'
    obtain ⟨n, hC1, hS1⟩ := htri a b d hd
    have hι : D.datum.root (t.index τ d) =
        D.datum.root (t.index τ a) + D.datum.root (t.index τ b) := by
      rw [← t.root, ← t.root, ← t.root, hd, map_add]
    obtain ⟨n', hC2, hS2⟩ := htri _ _ _ hι
    have hκ : κ = n := smul_left_injective kbar (S.nonzero d) (e.symm.trans hS1)
    have hκ' : κ' = n' := smul_left_injective kbar (S.nonzero _) (e'.symm.trans hS2)
    have hres := ht.residue_triple hv τ hd hC1 hC2
    have hm : τ.multiplier (-v (D.datum.root d)) =
        τ.multiplier (-v (D.datum.root a)) * τ.multiplier (-v (D.datum.root b)) := by
      rw [← TransportGeneration.multiplier_add τ (hden a) (hden b), hd, map_add, neg_add]
    simp only [c, Units.val_mk0]
    rw [hκ, hκ', hm]
    linear_combination (τ.multiplier (-v (D.datum.root a)) *
      τ.multiplier (-v (D.datum.root b))) * hres
  · intro a b κ κ' hb e e'
    obtain ⟨n, -, hC1, hS1⟩ := hopp a b hb
    have hι : D.datum.root (t.index τ b) = -D.datum.root (t.index τ a) := by
      rw [← t.root, ← t.root, hb, map_neg]
    obtain ⟨n', -, hC2, hS2⟩ := hopp _ _ hι
    have hκ : κ = n := smul_left_injective kbar (hcv a) (e.symm.trans hS1)
    have hκ' : κ' = n' := smul_left_injective kbar (hcv _) (e'.symm.trans hS2)
    have hres := ht.residue_opposite hv τ hb (two_ne_zero_sep A hp hr a) hC1 hC2
    have hm : τ.multiplier (-v (D.datum.root a)) * τ.multiplier (-v (D.datum.root b)) = 1 := by
      have hvb : -v (D.datum.root b) = v (D.datum.root a) := by
        rw [hb, map_neg, neg_neg]
      have hda : ¬ ringChar k ∣ (v (D.datum.root a)).den := htame a
      rw [hvb, ← TransportGeneration.multiplier_add τ (hden a) hda, neg_add_cancel,
        TameOperator.multiplier_zero']
    simp only [c, Units.val_mk0]
    rw [hκ, hκ']
    linear_combination hres - ((t.residue τ a : kbar) * t.residue τ b * n') * hm

end Split

/-- **Rational split charts realize the tame transport** (Fintzen, Theorem 4.1.1): at a position
with tame root values, when a chart normalized by the words realizes the transport data, every
rational split chart normalized by the same words realizes the same data at the position. -/
theorem splitRealization : SplitRealizationStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hC ht hv htame S hS _
  exact S.realizes_of_normalized hp hr hC ht hv htame hS
    (fun h5 htoral _ _ _ hd => S.raw_lie_ne_zero h5 htoral hd)

end Langlands.Endoscopy.Weighted.Facet
