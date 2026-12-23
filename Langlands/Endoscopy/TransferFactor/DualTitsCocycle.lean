import Langlands.Endoscopy.TransferFactor.ChiEmbedding
import Langlands.Group.RootBaseCoxeter

/-!
# Dual Tits representatives and their multiplication defect

Let `grp ⊆ GL_n(ℂ) × W` be a matrix model of an L-group, `j : T̂ → GL_n(ℂ)` an identification
of the dual torus `T̂ = Hom(Y, ℂ^×)` with a maximal torus of its identity part, and `x a` the
simple root homomorphisms of a pinning, for a finite reduced root pairing `P` over `ℤ` with base
`b` whose coroots are the roots of `T̂`. Assume that every simple root has a unique simple Tits
element `n(s_a) = x_a(1) x_{-a}(-1) x_a(1)` (`IsDualSimpleTitsElement`) and that these satisfy
the braid relations of the Weyl group.

Then (Langlands–Shelstad, *On the definition of transfer factors*, §2.1):

* every Weyl element `ω` has a unique dual Tits representative `n(ω)`, the product of the simple
  Tits elements along any reduced word (`existsUnique_isDualTitsElement`); this is Matsumoto's
  theorem `Langlands.Group.RootBase.prod_map_eq_of_braid`;
* `n(ω)` acts on `T̂` as `ω` (`tits_conj`) and lies in the identity part of `grp`;
* `n(s_a)² = α_a(-1)`, where `α_a ∈ X` is the coroot of the dual simple root (`simpleTits_sq`);
* `n(x) n(y) = t(x, y) n(xy)`, where `t(x, y) = ∏ β^∨(-1)` over the positive roots `β` with
  `x⁻¹β < 0` and `(xy)⁻¹β > 0` (`tits_mul_tits`), LS Lemma 2.1.A;
* an element `c` of `grp` acting on `T̂` through an automorphism `g` of `P` that permutes the
  simple root homomorphisms satisfies `c n(ω) c⁻¹ = n(g ω g⁻¹)` (`tits_conj_aut`).
-/

noncomputable section

namespace Langlands.Endoscopy.TransferFactor.DualTits

open Multiplicative Langlands.Group Langlands.Group.RootBase Langlands.Endoscopy.Parameter
open scoped Classical

universe u v w x

section Action

variable {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  (P : RootPairing ι ℤ X Y)

/-- The Weyl group acting on the points `Hom(Y, ℂ^×)` of the dual torus through the
(contravariant) coweight map; this is a left action. -/
def weylDual (ω : P.weylGroup) (t : Multiplicative Y →* ℂˣ) : Multiplicative Y →* ℂˣ :=
  t.comp ω.val.toHom.coweightMap.toAddMonoidHom.toMultiplicative

theorem weylDual_one (t : Multiplicative Y →* ℂˣ) : weylDual P 1 t = t :=
  rfl

theorem weylDual_mul (g h : P.weylGroup) (t : Multiplicative Y →* ℂˣ) :
    weylDual P (g * h) t = weylDual P g (weylDual P h t) :=
  rfl

theorem weylDual_ofIdx (i : ι) (t : Multiplicative Y →* ℂˣ) :
    weylDual P (RootPairing.weylGroup.ofIdx P i) t =
      t.comp (P.coreflection i).toLinearMap.toAddMonoidHom.toMultiplicative :=
  rfl

/-- The Weyl group acts on the points `z ⊗ α` through its action on `X`. -/
theorem weylDual_tensorPoint (g : P.weylGroup) (z : ℂˣ) (α : X) :
    weylDual P g (tensorPoint P.toLinearMap z α) =
      tensorPoint P.toLinearMap z ((g : RootPairing.Aut P).weightEquiv α) := by
  refine MonoidHom.ext fun y => ?_
  change z ^ (P.toLinearMap α ((g : RootPairing.Aut P).toHom.coweightMap (toAdd y))) =
    z ^ (P.toLinearMap ((g : RootPairing.Aut P).weightEquiv α) (toAdd y))
  rw [RootPairing.Equiv.toLinearMap_weightEquiv]
  rfl

theorem weylDual_tensorPoint_root (g : P.weylGroup) (z : ℂˣ) (i : ι) :
    weylDual P g (tensorPoint P.toLinearMap z (P.root i)) =
      tensorPoint P.toLinearMap z (P.root (P.weylGroupToPerm g i)) := by
  rw [weylDual_tensorPoint, ← RootPairing.weylGroup_apply_root]
  rfl

/-- An automorphism of the root pairing acting on the points `Hom(Y, ℂ^×)` of the dual torus
through its (contravariant) coweight map; this left action extends `weylDual`. -/
def autDual (g : RootPairing.Aut P) (t : Multiplicative Y →* ℂˣ) : Multiplicative Y →* ℂˣ :=
  t.comp g.toHom.coweightMap.toAddMonoidHom.toMultiplicative

theorem autDual_apply (g : RootPairing.Aut P) (t : Multiplicative Y →* ℂˣ) (y : Y) :
    autDual P g t (ofAdd y) = t (ofAdd (g.toHom.coweightMap y)) :=
  rfl

theorem autDual_one (t : Multiplicative Y →* ℂˣ) : autDual P 1 t = t :=
  rfl

theorem autDual_mul (g h : RootPairing.Aut P) (t : Multiplicative Y →* ℂˣ) :
    autDual P (g * h) t = autDual P g (autDual P h t) :=
  rfl

theorem weylDual_eq_autDual (ω : P.weylGroup) (t : Multiplicative Y →* ℂˣ) :
    weylDual P ω t = autDual P ω t :=
  rfl

theorem autDual_inv_autDual (g : RootPairing.Aut P) (t : Multiplicative Y →* ℂˣ) :
    autDual P g⁻¹ (autDual P g t) = t := by
  rw [← autDual_mul, inv_mul_cancel, autDual_one]

theorem autDual_autDual_inv (g : RootPairing.Aut P) (t : Multiplicative Y →* ℂˣ) :
    autDual P g (autDual P g⁻¹ t) = t := by
  rw [← autDual_mul, mul_inv_cancel, autDual_one]

/-- Evaluation of `g⁻¹ t` on a negative coroot. -/
theorem autDual_inv_neg_coroot (g : RootPairing.Aut P) (t : Multiplicative Y →* ℂˣ) (i : ι) :
    autDual P g⁻¹ t (ofAdd (-P.coroot i)) = t (ofAdd (-P.coroot (g.indexEquiv i))) := by
  rw [autDual_apply, map_neg, RootPairing.Hom.coroot_coweightMap_apply,
    RootPairing.Equiv.indexEquiv_inv, Equiv.Perm.inv_def, Equiv.symm_symm,
    RootPairing.Equiv.indexHom_apply]

/-- Conjugation of the Weyl action by an automorphism. -/
theorem weylDual_weylConj (g : RootPairing.Aut P) (ω : P.weylGroup)
    (t : Multiplicative Y →* ℂˣ) :
    weylDual P (weylConj P g ω) (autDual P g t) = autDual P g (weylDual P ω t) := by
  change autDual P (g * ω * g⁻¹) (autDual P g t) = autDual P (g * ω) t
  rw [← autDual_mul, inv_mul_cancel_right]

private theorem zpow_two_injective :
    Function.Injective fun k : ℤ => Units.mk0 (2 : ℂ) two_ne_zero ^ k := by
  intro k l hkl
  have h1 := congrArg (fun z : ℂˣ => ‖(z : ℂ)‖) hkl
  simp only [Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_zpow, Complex.norm_ofNat] at h1
  exact zpow_right_injective₀ (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) h1

include P in
/-- The points of the dual torus separate the cocharacters. -/
theorem eq_of_forall_dual {y y' : Y}
    (h : ∀ t : Multiplicative Y →* ℂˣ, t (ofAdd y) = t (ofAdd y')) : y = y' := by
  by_contra hne
  obtain ⟨α, hα⟩ : ∃ α : X, P.toLinearMap α (y - y') ≠ 0 := by
    by_contra! H
    apply sub_ne_zero.mpr hne
    apply P.toLinearMap.flip.toPerfPair.injective
    rw [map_zero]
    ext α
    simpa using H α
  apply hα
  have := zpow_two_injective (h (tensorPoint P.toLinearMap (Units.mk0 2 two_ne_zero) α))
  rw [map_sub, sub_eq_zero]
  exact this

/-- **Faithfulness**: an automorphism of the root pairing acting trivially on the dual torus
is trivial. -/
theorem eq_one_of_autDual (g : RootPairing.Aut P) (h : ∀ t, autDual P g t = t) : g = 1 := by
  have hcw : ∀ y, g.toHom.coweightMap y = y := fun y =>
    eq_of_forall_dual P fun t =>
      (congrArg (fun s => s (ofAdd y)) (h t) : t (ofAdd (g.toHom.coweightMap y)) = t (ofAdd y))
  apply RootPairing.Equiv.coweightHom_injective P
  rw [map_one, RootPairing.Equiv.coweightHom_apply, MulOpposite.op_eq_one_iff]
  ext y
  rw [RootPairing.Equiv.coweightEquiv_apply, hcw]
  rfl

theorem autDual_injective {g g' : RootPairing.Aut P}
    (h : ∀ t, autDual P g t = autDual P g' t) : g = g' := by
  have := eq_one_of_autDual P (g⁻¹ * g') fun t => by
    rw [autDual_mul, ← h, autDual_inv_autDual]
  exact inv_mul_eq_one.mp this

end Action

/-- `i ∈ ℂ^×`. -/
private def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

private theorem unitI_mul_self : unitI * unitI = -1 := by
  ext
  simp [unitI]

private theorem unitI_sq : unitI ^ (2 : ℤ) = -1 := by
  rw [zpow_two, unitI_mul_self]

/-- A word in the simple roots, coerced to a list of indices. -/
theorem coe_list_eq {ι : Type v} {p : ι → Prop} (l : List (Subtype p)) :
    (l : List ι) = l.map Subtype.val := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a.val :: ·) ih

section Tits

variable {W : Type u} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} [Finite ι] [P.IsReduced] {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}

variable (grp b j x) in
/-- Every simple root has a unique simple Tits element, and these satisfy the braid relations
of the Weyl group. -/
structure SimpleLifts : Prop where
  unique : ∀ a ∈ b.support, ∃! m, IsDualSimpleTitsElement grp P j x a m
  braid : ∀ m : b.support → ComplexGL n,
    (∀ a : b.support, IsDualSimpleTitsElement grp P j x a (m a)) → ∀ a c : b.support,
    let d := orderOf (RootPairing.weylGroup.ofIdx P a * RootPairing.weylGroup.ofIdx P c)
    ((CoxeterSystem.alternatingWord a c d).map m).prod =
      ((CoxeterSystem.alternatingWord c a d).map m).prod

/-- The simple Tits element of a simple root. -/
def simpleTits (h : SimpleLifts grp b j x) (a : b.support) : ComplexGL n :=
  (h.unique a a.2).exists.choose

omit [Finite ι] [P.IsReduced] in
theorem simpleTits_spec (h : SimpleLifts grp b j x) (a : b.support) :
    IsDualSimpleTitsElement grp P j x a (simpleTits h a) :=
  (h.unique a a.2).exists.choose_spec

omit [Finite ι] [P.IsReduced] in
theorem eq_simpleTits (h : SimpleLifts grp b j x) {a : b.support} {m : ComplexGL n}
    (hm : IsDualSimpleTitsElement grp P j x a m) : m = simpleTits h a :=
  (h.unique a a.2).unique hm (simpleTits_spec h a)

omit [Finite ι] [P.IsReduced] in
theorem braid_simpleTits (h : SimpleLifts grp b j x) :
    SatisfiesBraidRelations (simple b) (simpleTits h) :=
  fun a c => h.braid (simpleTits h) (simpleTits_spec h) a c

omit [Finite ι] [P.IsReduced] in
private theorem map_ofIdx_coe (l : List b.support) :
    ((l : List ι).map fun i => RootPairing.weylGroup.ofIdx P i) = l.map (simple b) := by
  rw [coe_list_eq, List.map_map]
  rfl

omit [Finite ι] [P.IsReduced] in
private theorem forall₂_iff_eq_map (h : SimpleLifts grp b j x) (l : List b.support)
    (ms : List (ComplexGL n)) :
    List.Forall₂ (fun i m' => IsDualSimpleTitsElement grp P j x i m') (l : List ι) ms ↔
      ms = l.map (simpleTits h) := by
  rw [coe_list_eq, List.forall₂_map_left_iff]
  induction l generalizing ms with
  | nil =>
    constructor
    · intro hl
      cases hl
      rfl
    · intro hl
      rw [hl]
      exact List.Forall₂.nil
  | cons a l ih =>
    constructor
    · intro hl
      cases hl with
      | cons hm hrest =>
        rw [List.map_cons, eq_simpleTits h hm, (ih _).mp hrest]
    · intro hl
      rw [hl, List.map_cons]
      exact List.Forall₂.cons (simpleTits_spec h a) ((ih _).mpr rfl)

/-- The dual Tits elements are the products of the simple Tits elements along the words of
minimal length. -/
theorem isDualTitsElement_iff (h : SimpleLifts grp b j x) (ω : P.weylGroup) (m : ComplexGL n) :
    IsDualTitsElement grp P b j x ω m ↔ ∃ l : List b.support,
      (l.map (simple b)).prod = ω ∧ l.length = len b ω ∧ m = (l.map (simpleTits h)).prod := by
  unfold IsDualTitsElement
  simp only [map_ofIdx_coe, forall₂_iff_eq_map h]
  constructor
  · rintro ⟨l, ms, hl, hmin, rfl, rfl⟩
    refine ⟨l, hl, ?_, rfl⟩
    have := (minimal_iff b l).mp (fun y hy => hmin y (hy.trans hl))
    rw [this, hl]
  · rintro ⟨l, hl, hlen, rfl⟩
    refine ⟨l, l.map (simpleTits h), hl, ?_, rfl, rfl⟩
    have := (minimal_iff b l).mpr (by rw [hlen, hl])
    intro y hy
    exact this y (hy.trans hl.symm)

/-- **Existence and uniqueness of dual Tits representatives** (LS §2.1). -/
theorem existsUnique_isDualTitsElement (h : SimpleLifts grp b j x) (ω : P.weylGroup) :
    ∃! m, IsDualTitsElement grp P b j x ω m := by
  obtain ⟨l, hl, hlen⟩ := exists_list_length_eq b ω
  refine ⟨(l.map (simpleTits h)).prod, (isDualTitsElement_iff h ω _).mpr ⟨l, hl, hlen, rfl⟩, ?_⟩
  intro m hm
  obtain ⟨l', hl', hlen', rfl⟩ := (isDualTitsElement_iff h ω m).mp hm
  refine prod_map_eq_of_braid b (braid_simpleTits h) ?_ ?_ (hl'.trans hl.symm)
  · rw [hl', hlen']
  · rw [hl, hlen]

/-- The dual Tits representative of a Weyl element. -/
def tits (h : SimpleLifts grp b j x) (ω : P.weylGroup) : ComplexGL n :=
  (existsUnique_isDualTitsElement h ω).exists.choose

theorem tits_spec (h : SimpleLifts grp b j x) (ω : P.weylGroup) :
    IsDualTitsElement grp P b j x ω (tits h ω) :=
  (existsUnique_isDualTitsElement h ω).exists.choose_spec

theorem eq_tits (h : SimpleLifts grp b j x) {ω : P.weylGroup} {m : ComplexGL n}
    (hm : IsDualTitsElement grp P b j x ω m) : m = tits h ω :=
  (existsUnique_isDualTitsElement h ω).unique hm (tits_spec h ω)

theorem tits_eq (h : SimpleLifts grp b j x) {l : List b.support}
    (hl : l.length = len b (l.map (simple b)).prod) :
    tits h (l.map (simple b)).prod = (l.map (simpleTits h)).prod :=
  (eq_tits h ((isDualTitsElement_iff h _ _).mpr ⟨l, rfl, hl, rfl⟩)).symm

theorem tits_one (h : SimpleLifts grp b j x) : tits h 1 = 1 := by
  have := tits_eq h (l := []) (by rw [List.map_nil, List.prod_nil, len_one]; rfl)
  simpa using this

theorem tits_mul_simple (h : SimpleLifts grp b j x) (ω : P.weylGroup) (a : b.support)
    (hpos : b.IsPos (P.weylGroupToPerm ω a)) :
    tits h (ω * simple b a) = tits h ω * simpleTits h a := by
  obtain ⟨l, hl, hlen⟩ := exists_list_length_eq b ω
  have hl' : ((l ++ [a]).map (simple b)).prod = ω * simple b a := by
    rw [List.map_append, List.prod_append, hl]
    simp
  have hlen' : (l ++ [a]).length = len b ((l ++ [a]).map (simple b)).prod := by
    rw [hl', List.length_append, List.length_singleton, hlen]
    exact ((len_mul_ofIdx b ω a.2).1 hpos).symm
  have e1 := tits_eq h hlen'
  have e2 := tits_eq h (l := l) (by rw [hl, hlen])
  rw [hl'] at e1
  rw [hl] at e2
  rw [e1, e2, List.map_append, List.prod_append]
  simp

theorem tits_eq_mul_simple (h : SimpleLifts grp b j x) (ω : P.weylGroup) (a : b.support)
    (hneg : ¬ b.IsPos (P.weylGroupToPerm ω a)) :
    tits h ω = tits h (ω * simple b a) * simpleTits h a := by
  have hpos : b.IsPos (P.weylGroupToPerm (ω * simple b a) a) := by
    rw [map_mul, Equiv.Perm.mul_apply, simple, weylGroupToPerm_ofIdx,
      weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff]
    exact hneg
  rw [← tits_mul_simple h _ a hpos, mul_assoc, simple, ofIdx_mul_self, mul_one]

omit [Finite ι] [P.IsReduced] in
theorem simpleTits_conj (h : SimpleLifts grp b j x) (a : b.support)
    (t : Multiplicative Y →* ℂˣ) :
    simpleTits h a * j t * (simpleTits h a)⁻¹ = j (weylDual P (simple b a) t) := by
  obtain ⟨u, -, -, hact⟩ := simpleTits_spec h a
  exact hact t

omit [Finite ι] [P.IsReduced] in
private theorem prod_conj (h : SimpleLifts grp b j x) (l : List b.support)
    (t : Multiplicative Y →* ℂˣ) :
    (l.map (simpleTits h)).prod * j t * (l.map (simpleTits h)).prod⁻¹ =
      j (weylDual P (l.map (simple b)).prod t) := by
  induction l generalizing t with
  | nil => simp [weylDual_one]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [weylDual_mul, ← simpleTits_conj h a, ← ih]
    group

/-- **The dual Tits representative of `ω` acts on the dual torus as `ω`.** -/
theorem tits_conj (h : SimpleLifts grp b j x) (ω : P.weylGroup) (t : Multiplicative Y →* ℂˣ) :
    tits h ω * j t * (tits h ω)⁻¹ = j (weylDual P ω t) := by
  obtain ⟨l, hl, hlen⟩ := exists_list_length_eq b ω
  have e := tits_eq h (l := l) (by rw [hl, hlen])
  rw [hl] at e
  rw [e, prod_conj h l t, hl]

theorem tits_mul_j (h : SimpleLifts grp b j x) (ω : P.weylGroup) (t : Multiplicative Y →* ℂˣ) :
    tits h ω * j t = j (weylDual P ω t) * tits h ω := by
  rw [← tits_conj h ω t]
  group

variable (hroot : ∀ a ∈ b.support, IsDualRootHom grp j (P.coroot a) (x a))
include hroot

omit [Finite ι] [P.IsReduced] in
theorem simpleTits_mem (h : SimpleLifts grp b j x) (a : b.support) :
    (simpleTits h a, (1 : W)) ∈ grp := by
  obtain ⟨u, hu, hm, -⟩ := simpleTits_spec h a
  rw [hm]
  have e : ((x a (ofAdd 1) * u (ofAdd (-1)) * x a (ofAdd 1)), (1 : W)) =
      (x a (ofAdd 1), (1 : W)) * (u (ofAdd (-1)), (1 : W)) * (x a (ofAdd 1), (1 : W)) := by
    simp
  rw [e]
  exact grp.mul_mem (grp.mul_mem ((hroot a a.2).1 _) (hu.1 _)) ((hroot a a.2).1 _)

/-- The dual Tits representatives lie in the identity part `grp ∩ (GL_n × 1)`. -/
theorem tits_mem (h : SimpleLifts grp b j x) (ω : P.weylGroup) : (tits h ω, (1 : W)) ∈ grp := by
  obtain ⟨l, hl, hlen⟩ := exists_list_length_eq b ω
  have e := tits_eq h (l := l) (by rw [hl, hlen])
  rw [hl] at e
  rw [e]
  clear e hl hlen
  induction l with
  | nil => exact grp.one_mem
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons]
    have e : ((simpleTits h a * (l.map (simpleTits h)).prod), (1 : W)) =
        (simpleTits h a, (1 : W)) * ((l.map (simpleTits h)).prod, (1 : W)) := by simp
    rw [e]
    exact grp.mul_mem (simpleTits_mem hroot h a) ih

omit [Finite ι] [P.IsReduced] in
/-- **The square of a simple Tits element** is `α_a(-1)`, where `α_a` is the root of `P` (the
coroot of the dual simple root). -/
theorem simpleTits_sq (h : SimpleLifts grp b j x) (a : b.support) :
    simpleTits h a * simpleTits h a = j (tensorPoint P.toLinearMap (-1) (P.root a)) := by
  obtain ⟨u, hu, hm, hact⟩ := simpleTits_spec h a
  set m := simpleTits h a with hmdef
  set t₀ := tensorPoint P.toLinearMap unitI (P.root a) with ht₀
  have hpair : P.toLinearMap (P.root a) (P.coroot a) = 2 := by
    rw [RootPairing.root_coroot_eq_pairing, RootPairing.pairing_same]
  have hv : t₀ (ofAdd (P.coroot a)) = -1 := by
    rw [ht₀, tensorPoint]
    simp only [MonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_toMultiplicative,
      LinearMap.toAddMonoidHom_coe, zpowersHom_apply]
    erw [hpair]
    exact unitI_sq
  have hv' : t₀ (ofAdd (-P.coroot a)) = -1 := by
    rw [ofAdd_neg, map_inv, hv, inv_neg_one]
  have hX : j t₀ * x a (ofAdd 1) * (j t₀)⁻¹ = (x a (ofAdd 1))⁻¹ := by
    rw [(hroot a a.2).2, hv, ← map_inv]
    congr 1
    simp
  have hU : j t₀ * u (ofAdd (-1)) * (j t₀)⁻¹ = (u (ofAdd (-1)))⁻¹ := by
    rw [hu.2, hv', ← map_inv]
    congr 1
    simp
  have hinv : j t₀ * m * (j t₀)⁻¹ = m⁻¹ := by
    have e : j t₀ * m * (j t₀)⁻¹ = (j t₀ * x a (ofAdd 1) * (j t₀)⁻¹) *
        (j t₀ * u (ofAdd (-1)) * (j t₀)⁻¹) * (j t₀ * x a (ofAdd 1) * (j t₀)⁻¹) := by
      rw [hm]
      group
    rw [e, hX, hU, hm]
    group
  set J := j (t₀ * t₀⁻¹.comp
      (P.coreflection a).toLinearMap.toAddMonoidHom.toMultiplicative) with hJ
  have hconj : j t₀ * m * (j t₀)⁻¹ = J * m := by
    have hj : j t₀⁻¹ = (j t₀)⁻¹ := map_inv j t₀
    rw [hJ, map_mul, ← hact t₀⁻¹, hj]
    group
  have e : m⁻¹ = J * m := hinv.symm.trans hconj
  have eJ : J = m⁻¹ * m⁻¹ := by
    calc J = (J * m) * m⁻¹ := by group
      _ = m⁻¹ * m⁻¹ := by rw [← e]
  have hsq : m * m = J⁻¹ := by
    rw [eJ, ← mul_inv_rev, inv_inv]
  rw [hsq, hJ, ← map_inv]
  congr 1
  refine MonoidHom.ext fun y => ?_
  have hk : P.toLinearMap (P.root a) (P.coreflection a (toAdd y)) =
      -P.toLinearMap (P.root a) (toAdd y) := by
    rw [RootPairing.coreflection_apply, map_sub, map_smul, hpair, smul_eq_mul]
    ring
  change (unitI ^ (P.toLinearMap (P.root a) (toAdd y)) *
      (unitI ^ (P.toLinearMap (P.root a) (P.coreflection a (toAdd y))))⁻¹)⁻¹ =
    (-1) ^ (P.toLinearMap (P.root a) (toAdd y))
  rw [hk, zpow_neg, inv_inv, ← mul_zpow, unitI_mul_self, ← inv_zpow, inv_neg_one]

end Tits

section Sign

variable {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} [Fintype ι] [P.IsReduced] (b : P.Base)

/-- The roots `β > 0` with `x⁻¹ β < 0` and `(x y)⁻¹ β > 0`. -/
def signSet (v w : P.weylGroup) : Finset ι :=
  Finset.univ.filter fun β => b.IsPos β ∧ ¬ b.IsPos (P.weylGroupToPerm v⁻¹ β) ∧
    b.IsPos (P.weylGroupToPerm (v * w)⁻¹ β)

/-- The multiplication defect `t(v, w) = ∏ β(-1)` of the dual Tits representatives (LS
Lemma 2.1.A), the product over `signSet` of the points `(-1) ⊗ α_β` of the dual torus. -/
def titsSign (v w : P.weylGroup) : Multiplicative Y →* ℂˣ :=
  ∏ β ∈ signSet b v w, tensorPoint P.toLinearMap (-1) (P.root β)

omit [P.IsReduced] in
theorem titsSign_one (v : P.weylGroup) : titsSign b v 1 = 1 := by
  refine Finset.prod_eq_one fun β hβ => ?_
  rw [signSet, Finset.mem_filter, mul_one] at hβ
  exact absurd hβ.2.2.2 hβ.2.2.1

omit [Fintype ι] [P.IsReduced] in
private theorem perm_mul_simple_inv (z : P.weylGroup) (a : b.support) (β : ι) :
    P.weylGroupToPerm (z * simple b a)⁻¹ β =
      P.reflectionPerm a (P.weylGroupToPerm z⁻¹ β) := by
  rw [mul_inv_rev, simple, ofIdx_inv, map_mul, Equiv.Perm.mul_apply, weylGroupToPerm_ofIdx]

omit [Fintype ι] [P.IsReduced] in
private theorem perm_inv_apply (z : P.weylGroup) (β : ι) :
    P.weylGroupToPerm z (P.weylGroupToPerm z⁻¹ β) = β := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply]

omit [Fintype ι] [P.IsReduced] in
private theorem perm_inv_mul_apply (v y : P.weylGroup) (γ : ι) :
    P.weylGroupToPerm v⁻¹ (P.weylGroupToPerm (v * y) γ) = P.weylGroupToPerm y γ := by
  rw [← Equiv.Perm.mul_apply, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]

omit [Fintype ι] [P.IsReduced] in
private theorem ne_of_reflectionPerm_ne {a γ : ι} (h : γ ≠ P.reflectionPerm a a) :
    P.reflectionPerm a γ ≠ a := fun h' => h <| by
  have := congrArg (P.reflectionPerm a) h'
  rwa [P.reflectionPerm_self] at this

theorem signSet_mul_simple_of_isPos (v y : P.weylGroup) (a : b.support)
    (hy : b.IsPos (P.weylGroupToPerm y a)) (hz : b.IsPos (P.weylGroupToPerm (v * y) a)) :
    signSet b v (y * simple b a) = signSet b v y := by
  ext β
  simp only [signSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← mul_assoc, perm_mul_simple_inv]
  set γ := P.weylGroupToPerm (v * y)⁻¹ β with hγ
  have hβ : β = P.weylGroupToPerm (v * y) γ := (perm_inv_apply (v * y) β).symm
  by_cases h1 : γ = a
  · have hx : P.weylGroupToPerm v⁻¹ β = P.weylGroupToPerm y a := by
      rw [hβ, h1, perm_inv_mul_apply]
    rw [hx, h1, isPos_reflectionPerm_self_iff]
    simp only [hy, not_true_eq_false, false_and, and_false]
  by_cases h2 : γ = P.reflectionPerm a a
  · have hb : ¬ b.IsPos β := by
      rw [hβ, h2, weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff, not_not]
      exact hz
    simp only [hb, false_and]
  · rw [isPos_reflectionPerm_iff b a.2 h1 (ne_of_reflectionPerm_ne h2)]

theorem signSet_mul_simple_of_not_isPos (v y : P.weylGroup) (a : b.support)
    (hy : b.IsPos (P.weylGroupToPerm y a)) (hz : ¬ b.IsPos (P.weylGroupToPerm (v * y) a)) :
    signSet b v (y * simple b a) =
      insert (P.weylGroupToPerm (v * y * simple b a) a) (signSet b v y) := by
  set β₀ := P.weylGroupToPerm (v * y * simple b a) a with hβ₀
  have hβ₀' : β₀ = P.weylGroupToPerm (v * y) (P.reflectionPerm a a) := by
    rw [hβ₀, map_mul, Equiv.Perm.mul_apply, simple, weylGroupToPerm_ofIdx]
  have hβ₀pos : b.IsPos β₀ := by
    rw [hβ₀', weylGroupToPerm_reflectionPerm_self, isPos_reflectionPerm_self_iff]
    exact hz
  ext β
  simp only [signSet, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← mul_assoc, perm_mul_simple_inv]
  set γ := P.weylGroupToPerm (v * y)⁻¹ β with hγ
  have hβ : β = P.weylGroupToPerm (v * y) γ := (perm_inv_apply (v * y) β).symm
  by_cases h1 : γ = a
  · have hb : ¬ b.IsPos β := by rw [hβ, h1]; exact hz
    have hne : β ≠ β₀ := fun h => hb (h ▸ hβ₀pos)
    simp only [hb, hne, false_and, false_or]
  by_cases h2 : γ = P.reflectionPerm a a
  · have he : β = β₀ := by rw [hβ, h2, hβ₀']
    have hx : ¬ b.IsPos (P.weylGroupToPerm v⁻¹ β) := by
      rw [hβ, h2, perm_inv_mul_apply, weylGroupToPerm_reflectionPerm_self,
        isPos_reflectionPerm_self_iff, not_not]
      exact hy
    rw [h2, P.reflectionPerm_self]
    simp only [he, true_or, iff_true]
    exact ⟨hβ₀pos, he ▸ hx, RootPairing.Base.isPos_of_mem_support a.2⟩
  · have hne : β ≠ β₀ := fun h => h2 (by rw [hγ, h, hβ₀', ← Equiv.Perm.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, Equiv.Perm.one_apply])
    rw [isPos_reflectionPerm_iff b a.2 h1 (ne_of_reflectionPerm_ne h2)]
    simp only [hne, false_or]

theorem titsSign_mul_simple_of_isPos (v y : P.weylGroup) (a : b.support)
    (hy : b.IsPos (P.weylGroupToPerm y a)) (hz : b.IsPos (P.weylGroupToPerm (v * y) a)) :
    titsSign b v (y * simple b a) = titsSign b v y := by
  unfold titsSign
  rw [signSet_mul_simple_of_isPos b v y a hy hz]

theorem titsSign_mul_simple_of_not_isPos (v y : P.weylGroup) (a : b.support)
    (hy : b.IsPos (P.weylGroupToPerm y a)) (hz : ¬ b.IsPos (P.weylGroupToPerm (v * y) a)) :
    titsSign b v (y * simple b a) =
      tensorPoint P.toLinearMap (-1) (P.root (P.weylGroupToPerm (v * y * simple b a) a)) *
        titsSign b v y := by
  unfold titsSign
  rw [signSet_mul_simple_of_not_isPos b v y a hy hz, Finset.prod_insert]
  intro hmem
  have h3 := (Finset.mem_filter.mp hmem).2.2.2
  rw [map_mul P.weylGroupToPerm (v * y), Equiv.Perm.mul_apply,
    ← Equiv.Perm.mul_apply (P.weylGroupToPerm (v * y)⁻¹), ← map_mul, inv_mul_cancel, map_one,
    Equiv.Perm.one_apply, simple, weylGroupToPerm_ofIdx, isPos_reflectionPerm_self_iff] at h3
  exact h3 (RootPairing.Base.isPos_of_mem_support a.2)

end Sign

section Cocycle

variable {W : Type u} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} [Fintype ι] [P.IsReduced] {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
  (hroot : ∀ a ∈ b.support, IsDualRootHom grp j (P.coroot a) (x a))
include hroot

/-- **The multiplication of dual Tits representatives** (LS Lemma 2.1.A):
`n(v) n(w) = t(v, w) n(v w)` with `t(v, w) = ∏ β(-1)` over the positive roots `β` of the dual
torus with `v⁻¹ β < 0` and `(v w)⁻¹ β > 0`, where `β(-1) = (-1) ⊗ α_β`. -/
theorem tits_mul_tits (h : SimpleLifts grp b j x) (v w : P.weylGroup) :
    tits h v * tits h w = j (titsSign b v w) * tits h (v * w) := by
  suffices H : ∀ (k : ℕ) (w : P.weylGroup), len b w = k →
      tits h v * tits h w = j (titsSign b v w) * tits h (v * w) from H _ w rfl
  intro k
  induction k with
  | zero =>
    intro w hw
    obtain ⟨l, hl, hlen⟩ := exists_list_length_eq b w
    rw [hw, List.length_eq_zero_iff] at hlen
    subst hlen
    rw [List.map_nil, List.prod_nil] at hl
    subst hl
    rw [tits_one, mul_one, titsSign_one, map_one, one_mul, mul_one]
  | succ k ih =>
    intro w hw
    obtain ⟨l, hl, hlen⟩ := exists_list_length_eq b w
    obtain ⟨l', a, rfl⟩ : ∃ l' a, l = l' ++ [a] := by
      rcases List.eq_nil_or_concat l with h0 | ⟨L, a, hL⟩
      · subst h0
        rw [hw] at hlen
        simp at hlen
      · exact ⟨L, a, by simpa using hL⟩
    set y := (l'.map (simple b)).prod with hydef
    have hwy : w = y * simple b a := by
      rw [← hl, List.map_append, List.prod_append]
      simp [hydef]
    have hl' : l'.length = k := by
      rw [List.length_append, List.length_singleton, hw] at hlen
      omega
    have h1 : len b y ≤ k := hl' ▸ len_le_length b l'
    have hylen : len b y = k := by
      rcases len_mul_simple b y a with h2 | h2 <;> rw [← hwy, hw] at h2 <;> omega
    have hpos : b.IsPos (P.weylGroupToPerm y a) :=
      (len_lt_len_mul_simple_iff b y a).mp (by rw [← hwy, hw, hylen]; omega)
    subst hwy
    rw [tits_mul_simple h y a hpos, ← mul_assoc (tits h v), ih y hylen, ← mul_assoc v]
    by_cases hz : b.IsPos (P.weylGroupToPerm (v * y) a)
    · rw [mul_assoc, ← tits_mul_simple h (v * y) a hz,
        titsSign_mul_simple_of_isPos b v y a hpos hz]
    · rw [tits_eq_mul_simple h (v * y) a hz, mul_assoc, mul_assoc, simpleTits_sq hroot h a,
        tits_mul_j h, weylDual_tensorPoint_root, titsSign_mul_simple_of_not_isPos b v y a hpos hz,
        map_mul, ← mul_assoc, ← map_mul, ← map_mul, mul_comm (titsSign b v y)]

end Cocycle

section Conj

variable {W : Type u} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {ι : Type v} {X : Type w} [AddCommGroup X] {Y : Type x} [AddCommGroup Y]
  {P : RootPairing ι ℤ X Y} [Finite ι] [P.IsReduced] {b : P.Base}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : ι → Multiplicative ℂ →* ComplexGL n}
  {c : ComplexGL n} {g : RootPairing.Aut P}

omit [Finite ι] [P.IsReduced] in
/-- If `c` acts on the dual torus as `g` and conjugates the root homomorphism of the simple root
`a` into that of the simple root `a'`, then `a'` is the transport of `a` by `g`. -/
theorem eq_indexEquiv_of_conj
    (hroot : ∀ a ∈ b.support, IsDualRootHom grp j (P.coroot a) (x a))
    (hinj : ∀ a ∈ b.support, Function.Injective (x a))
    (hc : ∀ t, c * j t * c⁻¹ = j (autDual P g t)) {a a' : ι} (ha : a ∈ b.support)
    (ha' : a' ∈ b.support) (hx : ∀ z, c * x a z * c⁻¹ = x a' z) : a' = g.indexEquiv a := by
  have key : ∀ t : Multiplicative Y →* ℂˣ,
      t (ofAdd (P.coroot a)) = t (ofAdd (g.toHom.coweightMap (P.coroot a'))) := by
    intro t
    have e1 := congrArg (fun m => c * m * c⁻¹) ((hroot a ha).2 t (ofAdd 1))
    have e2 : c * (j t * x a (ofAdd 1) * (j t)⁻¹) * c⁻¹ =
        (c * j t * c⁻¹) * (c * x a (ofAdd 1) * c⁻¹) * (c * j t * c⁻¹)⁻¹ := by group
    rw [e2, hc, hx, hx, (hroot a' ha').2] at e1
    have e3 := Multiplicative.ofAdd.injective (hinj a' ha' e1)
    simp only [toAdd_ofAdd, mul_one] at e3
    exact (Units.ext e3).symm
  have h1 := eq_of_forall_dual P key
  rw [RootPairing.Hom.coroot_coweightMap_apply] at h1
  rw [P.coroot.injective h1, Equiv.apply_symm_apply]

omit [Finite ι] [P.IsReduced] in
/-- Conjugation by `c`, acting on the dual torus as an automorphism `g` that permutes the simple
root homomorphisms, carries the simple Tits element of `a` to that of `g a`. -/
theorem simpleTits_conj_aut (h : SimpleLifts grp b j x) {w : W} (hcw : (c, w) ∈ grp)
    (hc : ∀ t, c * j t * c⁻¹ = j (autDual P g t))
    (hg : ∀ a ∈ b.support, g.indexEquiv a ∈ b.support)
    (hx : ∀ a ∈ b.support, ∀ z, c * x a z * c⁻¹ = x (g.indexEquiv a) z) (a : b.support) :
    c * simpleTits h a * c⁻¹ = simpleTits h ⟨g.indexEquiv a, hg a a.2⟩ := by
  apply eq_simpleTits h
  obtain ⟨u, hu, hm, hact⟩ := simpleTits_spec h a
  have hc' : ∀ t, c⁻¹ * j t * c = j (autDual P g⁻¹ t) := fun t => by
    have := hc (autDual P g⁻¹ t)
    rw [autDual_autDual_inv] at this
    rw [← this]
    group
  refine ⟨(MulAut.conj c).toMonoidHom.comp u, ⟨fun z => ?_, fun t z => ?_⟩, ?_, fun t => ?_⟩
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have e : (c * u z * c⁻¹, (1 : W)) = (c, w) * (u z, 1) * (c, w)⁻¹ :=
      Prod.ext rfl (by simp)
    rw [e]
    exact grp.mul_mem (grp.mul_mem hcw (hu.1 z)) (grp.inv_mem hcw)
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have e : j t * (c * u z * c⁻¹) * (j t)⁻¹ =
        c * ((c⁻¹ * j t * c) * u z * (c⁻¹ * j t * c)⁻¹) * c⁻¹ := by group
    rw [e, hc', hu.2, autDual_inv_neg_coroot]
  · simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [hm]
    change c * (x a (ofAdd 1) * u (ofAdd (-1)) * x a (ofAdd 1)) * c⁻¹ =
      x (g.indexEquiv a) (ofAdd 1) * (c * u (ofAdd (-1)) * c⁻¹) * x (g.indexEquiv a) (ofAdd 1)
    rw [← hx a a.2]
    group
  · have e : c * simpleTits h a * c⁻¹ * j t * (c * simpleTits h a * c⁻¹)⁻¹ =
        c * (simpleTits h a * (c⁻¹ * j t * c) * (simpleTits h a)⁻¹) * c⁻¹ := by group
    rw [e, hc', hact, hc]
    congr 1
    change autDual P g (autDual P (RootPairing.Equiv.reflection P a) (autDual P g⁻¹ t)) =
      autDual P (RootPairing.Equiv.reflection P (g.indexEquiv a)) t
    rw [← autDual_mul, ← autDual_mul, conj_reflection]

/-- **Conjugation of dual Tits representatives**: conjugation by `c`, acting on the dual torus
as an automorphism `g` that permutes the simple root homomorphisms, carries `n(ω)` to
`n(g ω g⁻¹)`. -/
theorem tits_conj_aut (h : SimpleLifts grp b j x) {w : W} (hcw : (c, w) ∈ grp)
    (hc : ∀ t, c * j t * c⁻¹ = j (autDual P g t))
    (hg : ∀ a ∈ b.support, g.indexEquiv a ∈ b.support)
    (hx : ∀ a ∈ b.support, ∀ z, c * x a z * c⁻¹ = x (g.indexEquiv a) z) (ω : P.weylGroup) :
    c * tits h ω * c⁻¹ = tits h (weylConj P g ω) := by
  let σ : b.support → b.support := fun a => ⟨g.indexEquiv a, hg a a.2⟩
  obtain ⟨l, hl, hlen⟩ := exists_list_length_eq b ω
  have e := tits_eq h (l := l) (by rw [hl, hlen])
  rw [hl] at e
  have hl' : ((l.map σ).map (simple b)).prod = weylConj P g ω := by
    rw [← hl, map_list_prod, List.map_map, List.map_map]
    congr 1
    exact List.map_congr_left fun a _ => (weylConj_ofIdx P g a).symm
  have hlen' : (l.map σ).length = len b ((l.map σ).map (simple b)).prod := by
    rw [hl', List.length_map, hlen, len_weylConj b g hg]
  have e' := tits_eq h hlen'
  rw [hl'] at e'
  rw [e, e', List.map_map]
  have := map_list_prod (MulAut.conj c).toMonoidHom (l.map (simpleTits h))
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, List.map_map] at this
  rw [this]
  congr 1
  exact List.map_congr_left fun a _ => simpleTits_conj_aut h hcw hc hg hx a

end Conj

end Langlands.Endoscopy.TransferFactor.DualTits
