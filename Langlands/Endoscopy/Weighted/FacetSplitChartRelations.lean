import Langlands.Endoscopy.Weighted.FacetSplitChartBracket
import Langlands.Endoscopy.Weighted.FacetChartCoroots
import Langlands.Endoscopy.Weighted.FacetRationalLift

/-! # Common structure constants of charts normalized by the same words

A chart over the local field and a split chart over the residue field that are normalized by
the same words have the same integral structure constants on their root vectors: for a root
triple `α_d = α_a + α_c` one integer `n` gives `⁅X_a, X_c⁆ = n • X_d` in both, and for opposite
roots one integer `n`, invertible in both fields, gives `⁅X_a, X_c⁆ = n • H_a` with `H_a` the
coordinate vector of the coroot of `a`.

On the chart side the Galois action turns these relations into relations between the residues
of the transport data: `n_d · r_d = r_a r_b · n'_d` for root triples and `n = r_a r_b · n'` for
opposite roots, where the primed integers are those of the transported roots.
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

variable {D : BasedDatum.{i,x,y}} {W R S : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "extS" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance relationsAffine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance relationsFinite {G : GroupScheme (Spec (CommRingCat.of F))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType (extG G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance relationsSplitAffine {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extS G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance relationsSplitFinite {G : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType G.X.hom] : LocallyOfFiniteType (extS G).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

local instance relationsRootsFinite {T : Set D.I} : Fintype T := Fintype.ofFinite T

section Insert

private theorem insertRoots_single {L : Type*} [Zero L] [DecidableEq R] [DecidableEq S] (h : S ⊆ R)
    (a : S) (c : L) : insertRoots h (Pi.single a c) = Pi.single (Set.inclusion h a) c := by
  funext b
  unfold insertRoots
  split_ifs with hb
  · by_cases e : b = Set.inclusion h a
    · subst e
      simp [Set.inclusion]
    · have e' : (⟨b.val, hb⟩ : S) ≠ a := fun e' => e (by subst e'; rfl)
      rw [Pi.single_eq_of_ne e', Pi.single_eq_of_ne e]
  · have e : b ≠ Set.inclusion h a := by
      rintro rfl
      exact hb a.property
    rw [Pi.single_eq_of_ne e]

private theorem insertRoots_zero {L : Type*} [Zero L] (h : S ⊆ R) :
    insertRoots h (0 : S → L) = 0 := by
  funext b
  simp [insertRoots]

end Insert

/-! ### Restriction of charts -/

section ChartRestriction

variable {C : Chart R P} {E : Chart S P} {h : S ⊆ R} {j : E.G ⟶ C.G}

theorem Chart.expand_single_one [DecidableEq R] (C : Chart R P) (a : R) :
    C.expand (0, Pi.single a 1) = C.root a := by
  rw [C.roots, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_smul]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

theorem Chart.root_ne_zero (C : Chart R P) (a : R) : C.root a ≠ 0 := by
  intro h0
  apply C.nonzero a
  apply (Lie.kernelBaseChangeLinearEquiv F K C.G K).injective
  rw [map_zero]
  have e := congrArg (adjoint C.G K C.g⁻¹) h0
  rwa [Chart.root, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply, map_zero] at e

/-- The Lie map of a restriction of charts is injective. -/
theorem Chart.Restricts.injective (hj : C.Restricts E h j) :
    Function.Injective (Lie.targetMapLinear j K) := by
  intro X Y hXY
  obtain ⟨⟨X₀, z⟩, rfl⟩ := E.expand.surjective X
  obtain ⟨⟨Y₀, w⟩, rfl⟩ := E.expand.surjective Y
  rw [hj.expand, hj.expand] at hXY
  have e := C.expand.injective hXY
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have hzw : z = w := by
    funext a
    have := congrFun e (Set.inclusion h a)
    simpa [insertRoots, a.property] using this
  rw [hzw]

private theorem Chart.Restricts.map_root (hj : C.Restricts E h j) (a : S) :
    Lie.targetMapLinear j K (E.root a) = C.root (Set.inclusion h a) := by
  classical
  rw [← E.expand_single_one, hj.expand, insertRoots_single, C.expand_single_one]

theorem Chart.Restricts.map_toral (hj : C.Restricts E h j) (X : ToralPoint D K) :
    Lie.targetMapLinear j K (E.expand (X, 0)) = C.expand (X, 0) := by
  rw [hj.expand, insertRoots_zero]

/-- A bracket relation of ambient root vectors restricts. -/
theorem Chart.Restricts.lie_root (hj : C.Restricts E h j) {a c : S}
    {Z : Additive (lieKernel E.G K)}
    (H : ⁅C.root (Set.inclusion h a), C.root (Set.inclusion h c)⁆ = Lie.targetMapLinear j K Z) :
    ⁅E.root a, E.root c⁆ = Z := by
  apply hj.injective
  rw [Lie.targetMapLinear_lie, hj.map_root, hj.map_root]
  exact H

end ChartRestriction

section SplitRestriction

variable {C : SplitChart R k} {E : SplitChart S k} {h : S ⊆ R} {j : E.G ⟶ C.G}

omit [Finite k] in
theorem SplitChart.expand_single_one [DecidableEq R] (C : SplitChart R k) (a : R) :
    C.expand (0, Pi.single a 1) = C.root a := by
  rw [C.roots, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_smul]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

omit [Finite k] in
theorem SplitChart.Restricts.injective (hj : C.Restricts E h j) :
    Function.Injective (Lie.targetMapLinear j kbar) := by
  intro X Y hXY
  obtain ⟨⟨X₀, z⟩, rfl⟩ := E.expand.surjective X
  obtain ⟨⟨Y₀, w⟩, rfl⟩ := E.expand.surjective Y
  rw [hj.expand, hj.expand] at hXY
  have e := C.expand.injective hXY
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e⟩ := e
  have hzw : z = w := by
    funext a
    have := congrFun e (Set.inclusion h a)
    simpa [insertRoots, a.property] using this
  rw [hzw]

omit [Finite k] in
theorem SplitChart.Restricts.map_root (hj : C.Restricts E h j) (a : S) :
    Lie.targetMapLinear j kbar (E.root a) = C.root (Set.inclusion h a) := by
  classical
  rw [← E.expand_single_one, hj.expand, insertRoots_single, C.expand_single_one]

omit [Finite k] in
theorem SplitChart.Restricts.map_toral (hj : C.Restricts E h j) (X : ToralPoint D kbar) :
    Lie.targetMapLinear j kbar (E.expand (X, 0)) = C.expand (X, 0) := by
  rw [hj.expand, insertRoots_zero]

omit [Finite k] in
theorem SplitChart.Restricts.lie_root (hj : C.Restricts E h j) {a c : S}
    {Z : Additive (lieKernel E.G kbar)}
    (H : ⁅C.root (Set.inclusion h a), C.root (Set.inclusion h c)⁆ =
      Lie.targetMapLinear j kbar Z) :
    ⁅E.root a, E.root c⁆ = Z := by
  apply hj.injective
  rw [Lie.targetMapLinear_lie, hj.map_root, hj.map_root]
  exact H

end SplitRestriction

/-! ### Arithmetic consequences of the Waldspurger bound -/

section Good

variable {N : ℕ}

omit [Finite k] in
/-- When there is a root, the Waldspurger bound forces the residue characteristic to be odd. -/
theorem not_dvd_two_of_good (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (a : R) : ¬ ringChar k ∣ 2 := by
  have h1 : 0 < Module.finrank ℤ D.X :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, D.datum.ne_zero a⟩
  have h3 : 3 ≤ ringChar k := by
    have := hp.2.1
    omega
  intro hd
  have := Nat.le_of_dvd two_pos hd
  omega

theorem two_ne_zero_sep (A : FieldFrame k F) (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (a : R) : (2 : K) ≠ 0 := by
  intro h2
  apply not_dvd_two_of_good hp hr a
  apply ringChar_dvd_of_natCast A
  apply (algebraMap F K).injective
  rw [map_natCast, map_zero]
  exact_mod_cast h2

omit [Finite k] in
theorem two_ne_zero_bar (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (a : R) : (2 : kbar) ≠ 0 := by
  intro h2
  apply not_dvd_two_of_good hp hr a
  rw [Algebra.ringChar_eq k kbar]
  exact (ringChar.spec kbar 2).mp (by exact_mod_cast h2)

theorem exists_ne_zero_one_add {E : Type*} [Field E] (h2 : (2 : E) ≠ 0) :
    ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0 :=
  ⟨1, one_ne_zero, by rw [one_add_one_eq_two]; exact h2⟩

omit [Finite k] in
/-- Under the Waldspurger bound, the order of the Weyl group of a pinning in Levi coordinates
over the algebraic closure of the residue field is invertible there. -/
theorem weyl_isUnit_of_good_bar {M : GroupScheme (Spec (CommRingCat.of kbar))}
    [IsAffineHom M.X.hom] {q : SplitPinning M} (L : LeviCoordinates q D R)
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) :
    IsUnit (Nat.card q.rootDatum.weylGroup : kbar) := by
  let := Ngo.finite_weylGroup D.datum
  have hn : ¬ ringChar k ∣ Nat.card D.datum.weylGroup :=
    not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
      ((RootPairing.Equiv.weightHom D.datum).comp D.datum.weylGroup.subtype)
      ((RootPairing.Equiv.weightHom_injective D.datum).comp Subtype.val_injective)
  refine isUnit_iff_ne_zero.mpr fun h => hn (dvd_trans ?_ L.weyl_dvd)
  rw [Algebra.ringChar_eq k kbar]
  exact (ringChar.spec kbar _).mp h

end Good

/-! ### Ambient charts built from the words -/

section Ambient

variable {M : Chart W P} {M' : SplitChart W k} {w : Words W}

/-- **Root triples.** Charts built from the same words have one integral structure constant. -/
theorem Chart.FromWords.exists_bracket (hM : M.FromWords w) (hM' : M'.FromWords w)
    (hw : IsUnit (Nat.card M.p.toSplitPinning.rootDatum.weylGroup : K))
    (hK : ∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0) (hK' : ∃ y : kbar, y ≠ 0 ∧ 1 + y ≠ 0)
    {a c d : W} (h : D.datum.root d = D.datum.root a + D.datum.root c) :
    ∃ n : ℤ, ⁅M.root a, M.root c⁆ = n • M.root d ∧ ⁅M'.root a, M'.root c⁆ = n • M'.root d := by
  obtain ⟨b, m, hb, hX⟩ := hM
  obtain ⟨b', m', hb', hX'⟩ := hM'
  obtain ⟨n, h1, h2⟩ := exists_bracket_words M.L m hw hK M'.L m' hK' w b b' hb hb' M.raw M'.raw
    hX hX' M.nonzero M.mem h
  refine ⟨n, ?_, ?_⟩
  · simp only [Chart.root]
    rw [← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie, h1, map_zsmul, map_zsmul]
  · simp only [SplitChart.root]
    rw [← Lie.kernelBaseChangeLinearEquiv_lie, h2, map_zsmul]

/-- **Opposite roots.** Charts built from the same words have one integral toral structure
constant, invertible in both fields. -/
theorem Chart.FromWords.exists_bracket_opposite (hM : M.FromWords w) (hM' : M'.FromWords w)
    (hw : IsUnit (Nat.card M.p.toSplitPinning.rootDatum.weylGroup : K))
    (hw' : IsUnit (Nat.card M'.p.toSplitPinning.rootDatum.weylGroup : kbar))
    (hK : ∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0) (hK' : ∃ y : kbar, y ≠ 0 ∧ 1 + y ≠ 0)
    {a c : W} (h : D.datum.root c = -D.datum.root a) :
    ∃ n : ℤ, (n : K) ≠ 0 ∧ (n : kbar) ≠ 0 ∧
      ⁅M.root a, M.root c⁆ = n • M.expand (toralCoroot K a, 0) ∧
      ⁅M'.root a, M'.root c⁆ = n • M'.expand (toralCoroot kbar a, 0) := by
  obtain ⟨b, m, hb, hX⟩ := hM
  obtain ⟨b', m', hb', hX'⟩ := hM'
  obtain ⟨n, hn, hn', h1, h2⟩ := exists_bracket_words_opposite M.L m hw hK M'.L m' hw' hK' w b b'
    hb hb' M.raw M'.raw hX hX' M.nonzero M.mem M'.nonzero M'.mem h
  obtain ⟨ξ, hξ, e⟩ := M.toral (toralCoroot K a)
  obtain ⟨ξ', hξ', e'⟩ := M'.toral (toralCoroot kbar a)
  refine ⟨n, hn, hn', ?_, ?_⟩
  · rw [e]
    simp only [Chart.root]
    rw [← Lie.adjoint_lie, ← Lie.kernelBaseChangeLinearEquiv_lie, h1 ξ hξ, map_zsmul, map_zsmul]
  · rw [e']
    simp only [SplitChart.root]
    rw [← Lie.kernelBaseChangeLinearEquiv_lie, h2 ξ' hξ', map_zsmul]

end Ambient

/-! ### Normalized charts -/

section Normalized

variable {C : Chart R P} {S' : SplitChart R k} {w : Words W} {N : ℕ}

/-- **Root triples.** A chart and a split chart normalized by the same words have one integral
structure constant on every root triple. -/
theorem exists_bracket_normalized (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w) (hS : S'.NormalizedBy w)
    {a c d : R} (h : D.datum.root d = D.datum.root a + D.datum.root c) :
    ∃ n : ℤ, ⁅C.root a, C.root c⁆ = n • C.root d ∧ ⁅S'.root a, S'.root c⁆ = n • S'.root d := by
  obtain ⟨M, hRW, j, hM, hj⟩ := hC
  obtain ⟨M', hRW', j', hM', hj'⟩ := hS
  obtain ⟨n, h1, h2⟩ := Chart.FromWords.exists_bracket hM hM' (weyl_isUnit_of_good A M.L hp hr)
    (exists_ne_zero_one_add (two_ne_zero_sep A hp hr a))
    (exists_ne_zero_one_add (two_ne_zero_bar hp hr a))
    (a := Set.inclusion hRW a) (c := Set.inclusion hRW c) (d := Set.inclusion hRW d) h
  refine ⟨n, hj.lie_root ?_, hj'.lie_root ?_⟩
  · rw [map_zsmul, hj.map_root]
    exact h1
  · rw [map_zsmul, hj'.map_root]
    exact h2

/-- **Opposite roots.** A chart and a split chart normalized by the same words have one
integral toral structure constant on every pair of opposite roots, invertible in both
fields. -/
theorem exists_bracket_normalized_opposite (hp : WaldspurgerGood N (ringChar k))
    (hr : Module.finrank ℤ D.X ≤ N) (hC : C.NormalizedBy w) (hS : S'.NormalizedBy w)
    {a c : R} (h : D.datum.root c = -D.datum.root a) :
    ∃ n : ℤ, (n : K) ≠ 0 ∧ (n : kbar) ≠ 0 ∧
      ⁅C.root a, C.root c⁆ = n • C.expand (toralCoroot K a, 0) ∧
      ⁅S'.root a, S'.root c⁆ = n • S'.expand (toralCoroot kbar a, 0) := by
  obtain ⟨M, hRW, j, hM, hj⟩ := hC
  obtain ⟨M', hRW', j', hM', hj'⟩ := hS
  obtain ⟨n, hn, hn', h1, h2⟩ := Chart.FromWords.exists_bracket_opposite hM hM'
    (weyl_isUnit_of_good A M.L hp hr) (weyl_isUnit_of_good_bar M'.L hp hr)
    (exists_ne_zero_one_add (two_ne_zero_sep A hp hr a))
    (exists_ne_zero_one_add (two_ne_zero_bar hp hr a))
    (a := Set.inclusion hRW a) (c := Set.inclusion hRW c) h
  refine ⟨n, hn, hn', hj.lie_root ?_, hj'.lie_root ?_⟩
  · rw [map_zsmul, hj.map_toral]
    exact h1
  · rw [map_zsmul, hj'.map_toral]
    exact h2

end Normalized

/-! ### Residue relations on the chart side -/

section Residues

variable {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ}

omit [Finite k] in
theorem Transport.Position.shift_add (hv : t.Position v) (τ : TameOperator k) {a b d : R}
    (hd : D.datum.root d = D.datum.root a + D.datum.root b) :
    t.shift τ a + t.shift τ b = t.shift τ d := by
  have ea := hv τ a
  have eb := hv τ b
  have ed := hv τ d
  have hι : D.datum.root (t.index τ d) =
      D.datum.root (t.index τ a) + D.datum.root (t.index τ b) := by
    rw [← t.root, ← t.root, ← t.root, hd, map_add]
  rw [hι, map_add, hd, map_add] at ed
  linarith

omit [Finite k] in
theorem Transport.Position.shift_neg (hv : t.Position v) (τ : TameOperator k) {a b : R}
    (hb : D.datum.root b = -D.datum.root a) :
    t.shift τ a + t.shift τ b = 0 := by
  have ea := hv τ a
  have eb := hv τ b
  have hι : D.datum.root (t.index τ b) = -D.datum.root (t.index τ a) := by
    rw [← t.root, ← t.root, hb, map_neg]
  rw [hι, map_neg, hb, map_neg] at eb
  linarith

/-- **Root triples on the chart side.** The structure constants of a root triple and of the
transported triple intertwine the residues of the transport data. -/
theorem Chart.Realizes.residue_triple (ht : C.Realizes t) (hv : t.Position v)
    (τ : TameOperator k) {a b d : R} (hd : D.datum.root d = D.datum.root a + D.datum.root b)
    {n n' : ℤ} (h : ⁅C.root a, C.root b⁆ = n • C.root d)
    (h' : ⁅C.root (t.index τ a), C.root (t.index τ b)⁆ = n' • C.root (t.index τ d)) :
    (n : kbar) * (t.residue τ d : kbar) = (t.residue τ a : kbar) * t.residue τ b * n' := by
  obtain ⟨σ, hσ⟩ := exists_realizedBy B τ
  obtain ⟨ca, hra, ea⟩ := ht.multiplier τ σ hσ a
  obtain ⟨cb, hrb, eb⟩ := ht.multiplier τ σ hσ b
  obtain ⟨cd, hrd, ed⟩ := ht.multiplier τ σ hσ d
  have hs := hv.shift_add τ hd
  have hK : ((n : K) * cd.val.val) • C.root (t.index τ d) =
      (ca.val.val * cb.val.val * n') • C.root (t.index τ d) := by
    have e1 : σ • ⁅C.root a, C.root b⁆ = ⁅σ • C.root a, σ • C.root b⁆ :=
      Lie.lieKernelMapLinear_lie _ _ _
    have e2 : σ • (n • C.root d) = n • σ • C.root d :=
      map_zsmul (lieKernelMapLinear C.G σ.toAlgHom) n _
    rw [h, ea, eb, smul_lie, lie_smul, h', e2, ed] at e1
    rw [mul_smul, mul_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact e1
  have hK' := smul_left_injective K (C.root_ne_zero _) hK
  have hT : (n : B.tameField) * cd.val = ca.val * cb.val * n' := by
    apply Subtype.ext
    push_cast
    exact hK'
  have hpc : n • cd = n' • (⟨ca.val * cb.val, LiftGrade.mul_mem_piece P hs ca.property
      cb.property⟩ : P.graded.piece (t.shift τ d)) := by
    apply Subtype.ext
    rw [AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul, hT, mul_comm]
  have e3 := congrArg (P.graded.reduce _) hpc
  rw [map_zsmul, map_zsmul, hrd, LiftGrade.reduce_mul P hs ca cb, hra, hrb, zsmul_eq_mul,
    zsmul_eq_mul] at e3
  rw [e3]
  ring

/-- The Galois action moves the coordinate vector of a coroot to that of the transported
coroot. -/
theorem Chart.Realizes.changePoint_toralCoroot (ht : C.Realizes t) (τ : TameOperator k)
    (σ : Gal(K/F)) (a : R) :
    changePoint (t.weight τ) (galoisValues σ) (toralCoroot K a) =
      toralCoroot K (t.index τ a) := by
  refine LinearMap.ext fun χ => ?_
  have e := ht.coroot τ a ((t.weight τ).symm χ)
  rw [LinearEquiv.apply_symm_apply] at e
  simp only [changePoint, weylPoint, galoisValues, LinearMap.comp_apply, toralCoroot_apply,
    LinearEquiv.coe_coe]
  rw [e]
  exact map_intCast σ _

theorem Chart.expand_toralCoroot_ne_zero (C : Chart R P) (h2 : (2 : K) ≠ 0) (a : R) :
    C.expand (toralCoroot K a, 0) ≠ 0 := by
  intro h0
  have e := congrArg Prod.fst (C.expand.injective (h0.trans (map_zero C.expand).symm))
  have e' := LinearMap.congr_fun e (D.datum.root a)
  rw [toralCoroot_apply, RootPairing.root_coroot_two] at e'
  apply h2
  exact_mod_cast e'

/-- **Opposite roots on the chart side.** The toral structure constants of a pair of opposite
roots and of the transported pair are related by the product of the residues. -/
theorem Chart.Realizes.residue_opposite (ht : C.Realizes t) (hv : t.Position v)
    (τ : TameOperator k) {a b : R} (hb : D.datum.root b = -D.datum.root a) (h2 : (2 : K) ≠ 0)
    {n n' : ℤ} (h : ⁅C.root a, C.root b⁆ = n • C.expand (toralCoroot K a, 0))
    (h' : ⁅C.root (t.index τ a), C.root (t.index τ b)⁆ =
      n' • C.expand (toralCoroot K (t.index τ a), 0)) :
    (n : kbar) = (t.residue τ a : kbar) * t.residue τ b * n' := by
  obtain ⟨σ, hσ⟩ := exists_realizedBy B τ
  obtain ⟨ca, hra, ea⟩ := ht.multiplier τ σ hσ a
  obtain ⟨cb, hrb, eb⟩ := ht.multiplier τ σ hσ b
  have hs := hv.shift_neg τ hb
  have hK : (n : K) • C.expand (toralCoroot K (t.index τ a), 0) =
      (ca.val.val * cb.val.val * n') • C.expand (toralCoroot K (t.index τ a), 0) := by
    have e1 : σ • ⁅C.root a, C.root b⁆ = ⁅σ • C.root a, σ • C.root b⁆ :=
      Lie.lieKernelMapLinear_lie _ _ _
    have e2 : σ • (n • C.expand (toralCoroot K a, 0)) =
        n • σ • C.expand (toralCoroot K a, 0) :=
      map_zsmul (lieKernelMapLinear C.G σ.toAlgHom) n _
    rw [h, ea, eb, smul_lie, lie_smul, h', e2, ht.tangent τ σ hσ,
      ht.changePoint_toralCoroot τ σ a] at e1
    rw [mul_smul, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    exact e1
  have hK' := smul_left_injective K (C.expand_toralCoroot_ne_zero h2 _) hK
  have hT : (n : B.tameField) = ca.val * cb.val * n' := by
    apply Subtype.ext
    push_cast
    exact hK'
  have hpc : n • (⟨1, LiftGrade.one_mem_piece P⟩ : P.graded.piece 0) =
      n' • (⟨ca.val * cb.val, LiftGrade.mul_mem_piece P hs ca.property cb.property⟩ :
        P.graded.piece 0) := by
    apply Subtype.ext
    rw [AddSubgroup.coe_zsmul, AddSubgroup.coe_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_one, hT,
      mul_comm]
  have e3 := congrArg (P.graded.reduce _) hpc
  rw [map_zsmul, map_zsmul, LiftGrade.reduce_one P, LiftGrade.reduce_mul P hs ca cb, hra, hrb,
    zsmul_eq_mul, zsmul_eq_mul, mul_one] at e3
  rw [e3]
  ring

end Residues

end Langlands.Endoscopy.Weighted.Facet
