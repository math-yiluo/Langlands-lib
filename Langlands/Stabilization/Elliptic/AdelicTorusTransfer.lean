import Langlands.GroupTheory.CocycleCohomology
import Mathlib.GroupTheory.Index
import Mathlib.RepresentationTheory.Coinvariants

/-! Transfer of the degree −1 Tate cochain along an inclusion of finite groups. -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusTransfer

universe u

variable {G H : Type u} [Group G] [Group H]

/-- Representatives of left cosets, taking the identity at the distinguished coset. -/
structure Representatives (d : H →* G) where
  inj : Function.Injective d
  rep : G ⧸ d.range → G
  proj : ∀ i, (↑(rep i) : G ⧸ d.range) = i
  base : rep ↑(1 : G) = 1

namespace Representatives

variable {d : H →* G}

/-- Choose representatives for an injective homomorphism. -/
def choose (hd : Function.Injective d) : Representatives d := by
  classical
  refine ⟨hd, fun i => if i = ↑(1 : G) then 1 else Quotient.out i, ?_, ite_eq_left rfl⟩
  intro i
  split
  · exact (by assumption : i = ↑(1 : G)).symm
  · exact Quotient.out_eq i

variable (R : Representatives d)

theorem proj_mul (i : G ⧸ d.range) (h : H) :
    (↑(R.rep i * d h) : G ⧸ d.range) = i :=
  (QuotientGroup.mk_mul_of_mem (R.rep i) (show d h ∈ d.range from ⟨h, rfl⟩)).trans
    (R.proj i)

/-- Coordinates on the group with respect to a left transversal. -/
def coord : ((G ⧸ d.range) × H) ≃ G :=
  Equiv.ofBijective (fun p => R.rep p.1 * d p.2) (by
    constructor
    · rintro ⟨i, h⟩ ⟨j, k⟩ (e : R.rep i * d h = R.rep j * d k)
      have h₁ := R.proj_mul i h
      rw [e, R.proj_mul] at h₁
      subst j
      rw [R.inj (mul_left_cancel e)]
    · intro g
      obtain ⟨h, eh⟩ := (QuotientGroup.eq.mp (R.proj (↑g : G ⧸ d.range)))
      refine ⟨(↑g, h), ?_⟩
      change R.rep ↑g * d h = g
      rw [eh, mul_inv_cancel_left])

@[simp] theorem coord_apply (i : G ⧸ d.range) (h : H) :
    R.coord (i, h) = R.rep i * d h := rfl

/-- The subgroup factor in left translation of a representative. -/
def factor (g : G) (i : G ⧸ d.range) : H := (R.coord.symm (g * R.rep i)).2

theorem translate (g : G) (i : G ⧸ d.range) :
    g * R.rep i = R.rep (g • i) * d (R.factor g i) := by
  have e : (↑(g * R.rep i) : G ⧸ d.range) = g • i :=
    congrArg (g • ·) (R.proj i)
  unfold factor
  generalize ht : g * R.rep i = t at *
  obtain ⟨⟨j, h⟩, rfl⟩ := R.coord.surjective t
  rw [coord_apply, R.proj_mul] at e
  rw [Equiv.symm_apply_apply, coord_apply, e]

theorem factor_mul (g t : G) (i : G ⧸ d.range) :
    R.factor (g * t) i = R.factor g (t • i) * R.factor t i := by
  apply R.inj
  apply mul_left_cancel (a := R.rep ((g * t) • i))
  rw [← R.translate, mul_assoc, R.translate t, ← mul_assoc, R.translate g, mul_assoc,
    map_mul, mul_smul]

theorem smul_base (h : H) : d h • (↑(1 : G) : G ⧸ d.range) = ↑(1 : G) := by
  change (↑(d h * 1) : G ⧸ d.range) = _
  simpa only [one_mul, mul_one] using
    QuotientGroup.mk_mul_of_mem (1 : G) (show d h ∈ d.range from ⟨h, rfl⟩)

theorem factor_base (h : H) : R.factor (d h) ↑(1 : G) = h := by
  have f := R.translate (d h) ↑(1 : G)
  rw [smul_base, R.base, one_mul, mul_one] at f
  exact R.inj f.symm

end Representatives

variable {C J : Type u} [CommGroup C] [MulDistribMulAction G C]

private theorem change_section (y : NormalizedTwoCocycle G C) (a : G → C) (ha : a 1 = 1) :
    ∃ Y : NormalizedTwoCocycle G C, Y.cohomologyClass = y.cohomologyClass ∧
      ∀ g h, Y (g, h) * a (g * h) = a g * (g • a h) * y (g, h) := by
  let f : G × G → C := fun p => a p.1 * (p.1 • a p.2) * y p / a (p.1 * p.2)
  have hf : groupCohomology.IsMulCocycle₂ f := by
    intro g h j
    simp only [f, smul_div', smul_mul', mul_smul, mul_assoc g h j,
      div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
    have e : y (g * h, j) * y (g, h) = (g • y (h, j)) * y (g, h * j) := y.cocycle g h j
    calc
      _ = y (g * h, j) * y (g, h) * (a (g * h) * (g • h • a j) *
          a g * (g • a h) * (g • a (h * j)) * a (g * (h * j))) := by ac_rfl
      _ = _ := by rw [e]; ac_rfl
  let Y : NormalizedTwoCocycle G C := ⟨f, hf, by simp [f, ha]⟩
  have e : ∀ g h, Y (g, h) * a (g * h) = a g * (g • a h) * y (g, h) :=
    fun _ _ => div_mul_cancel _ _
  exact ⟨Y, Y.cohomologyClass_eq_of_cochain y a e, e⟩

namespace Representatives

variable {d : H →* G} (R : Representatives d)

include R in
/-- Change the section to agree on the subgroup with a prescribed cohomologous cocycle.
The new section also respects multiplication of a representative by a subgroup element. -/
theorem adapt (y : NormalizedTwoCocycle G C) (z : H × H → C) (b : H → C) (hb : b 1 = 1)
    (h : ∀ k l, z (k, l) * b (k * l) = b k * (d k • b l) * y (d k, d l)) :
    ∃ Y : NormalizedTwoCocycle G C, Y.cohomologyClass = y.cohomologyClass ∧
      ∀ g i l, Y (g, R.rep i * d l) =
        Y (g, R.rep i) * (R.rep (g • i) • z (R.factor g i, l)) := by
  let a : G → C := fun t =>
    let p := R.coord.symm t
    R.rep p.1 • b p.2 * y (R.rep p.1, d p.2)
  have acoord (i : G ⧸ d.range) (k : H) :
      a (R.rep i * d k) = R.rep i • b k * y (R.rep i, d k) := by
    change a (R.coord (i, k)) = _
    simp only [a, Equiv.symm_apply_apply]
  have ad (k : H) : a (d k) = b k := by
    simpa [R.base] using acoord ↑(1 : G) k
  have ar (i) : a (R.rep i) = 1 := by simpa [hb] using acoord i 1
  obtain ⟨Y, hY, e⟩ := change_section y a (by simpa [hb] using ad 1)
  have yd (k l : H) : Y (d k, d l) = z (k, l) := by
    have t := e (d k) (d l)
    rw [← map_mul, ad, ad, ad, ← h] at t
    exact mul_right_cancel t
  have yr (i k) : Y (R.rep i, d k) = 1 := by
    have t := e (R.rep i) (d k)
    rw [ar, one_mul, ad, acoord] at t
    exact mul_right_cancel (t.trans (one_mul _).symm)
  have yrd (i k l) : Y (R.rep i * d k, d l) = R.rep i • z (k, l) := by
    have t := Y.cocycle (R.rep i) (d k) (d l)
    rw [yr, mul_one, yd, ← map_mul, yr, mul_one] at t
    exact t
  refine ⟨Y, hY, fun g i l => ?_⟩
  have t := Y.cocycle g (R.rep i) (d l)
  rw [yr, smul_one, one_mul, R.translate, yrd, mul_comm] at t
  exact t.symm

variable [CommGroup J] [MulDistribMulAction G J]

/-- Lift the adapted cocycle through the quotient. The ambiguity within each coset
is a constant in its subgroup variable. -/
theorem lift (q : J →* C) (hq : Function.Surjective q) (eqv : ∀ (g : G) j, q (g • j) = g • q j)
    (y : NormalizedTwoCocycle G C) (z : H × H → J) (b : H → C) (hb : b 1 = 1)
    (h : ∀ k l, q (z (k, l)) * b (k * l) = b k * (d k • b l) * y (d k, d l)) :
    ∃ (Y : NormalizedTwoCocycle G C) (B : G × G → J), Y.cohomologyClass = y.cohomologyClass ∧
      (∀ p, q (B p) = Y p) ∧ ∀ g i, ∃ c : J, ∀ l,
        B (g, R.rep i * d l) = c * (R.rep (g • i) • z (R.factor g i, l)) := by
  obtain ⟨Y, hY, e⟩ := R.adapt y (q ∘ z) b hb h
  choose s hs using hq
  let B : G × G → J := fun p =>
    let i := (R.coord.symm p.2).1
    let l := (R.coord.symm p.2).2
    s (Y (p.1, R.rep i)) * (R.rep (p.1 • i) • z (R.factor p.1 i, l))
  have ec (g i l) : B (g, R.rep i * d l) =
      s (Y (g, R.rep i)) * (R.rep (g • i) • z (R.factor g i, l)) := by
    change B (g, R.coord (i, l)) = _
    simp only [B, Equiv.symm_apply_apply]
  refine ⟨Y, B, hY, ?_, fun g i => ⟨_, ec g i⟩⟩
  rintro ⟨g, t⟩
  obtain ⟨⟨i, l⟩, rfl⟩ := R.coord.surjective t
  rw [coord_apply, ec, map_mul, hs, eqv, e]
  rfl

variable [Fintype H] {X M : Type u} [AddCommGroup X] [CommGroup M]
  (ρ : Representation ℤ G X) (x : X)

private theorem coset_sum (hx : (∑ h : H, ρ (d h) x) = 0) (a : G) :
    (∑ h : H, ρ (a * d h) x) = 0 := by
  simp only [map_mul, Module.End.mul_apply, ← map_sum, hx, map_zero]

include R in
theorem norm_zero [Fintype G] (hx : (∑ h : H, ρ (d h) x) = 0) :
    (∑ g : G, ρ g x) = 0 := by
  classical
  let _ := Fintype.ofFinite (G ⧸ d.range)
  rw [← R.coord.sum_comp (fun g => ρ g x), Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun i _ => coset_sum ρ x hx (R.rep i)

variable (ev : X → J →* M)

omit [MulDistribMulAction G J] in
private theorem constant_prod (hadd : ∀ x₁ x₂ j, ev (x₁ + x₂) j = ev x₁ j * ev x₂ j)
    (hx : (∑ h : H, ρ (d h) x) = 0) (a : G) (j : J) :
    (∏ h : H, ev (ρ (a * d h) x) j) = 1 := by
  let f : X →+ Additive M := AddMonoidHom.mk' (fun w => Additive.ofMul (ev w j))
    (by intros; rw [hadd, ofMul_mul])
  apply Additive.ofMul.injective
  rw [ofMul_prod, ofMul_one]
  change ∑ h : H, f (ρ (a * d h) x) = 0
  rw [← map_sum, coset_sum ρ x hx, map_zero]

/-- The subgroup cochain translated by `a`, including the action on its coefficients. -/
def term (d : H →* G) (z : H × H → J) (a : G) (k : H) : M :=
  ∏ l : H, ev (ρ (a * d (k * l)) x) (a • z (k, l))

variable (z : H × H → J)

theorem term_mul (hadd : ∀ x₁ x₂ j, ev (x₁ + x₂) j = ev x₁ j * ev x₂ j)
    (hx : (∑ h : H, ρ (d h) x) = 0)
    (hz : ∀ k l m, z (k * l, m) * z (k, l) = (d k • z (l, m)) * z (k, l * m))
    (a : G) (k l : H) :
    term ρ x ev d z a (k * l) =
      term ρ x ev d z a k * term ρ x ev d z (a * d k) l := by
  unfold term
  have hc := constant_prod ρ x ev hadd hx (a * d (k * l)) (a • z (k, l))
  have er := Equiv.prod_comp (Equiv.mulLeft l)
    (fun t => ev (ρ (a * d (k * t)) x) (a • z (k, t)))
  rw [← mul_one (∏ m, ev (ρ (a * d (k * l * m)) x) (a • z (k * l, m))),
    ← hc, ← er, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro m _
  simp only [show Equiv.mulLeft l m = l * m from rfl, mul_assoc a, ← map_mul d, ← mul_assoc k l m]
  rw [← map_mul, ← smul_mul', hz, smul_mul', map_mul, mul_smul, mul_comm]

variable [Fintype (G ⧸ d.range)]

/-- Transfer of the subgroup cochain using left cosets. -/
def transfer (g : G) : M :=
  ∏ i : G ⧸ d.range, term ρ x ev d z (R.rep (g • i)) (R.factor g i)

theorem eval_lift [Fintype G] (hadd : ∀ x₁ x₂ j, ev (x₁ + x₂) j = ev x₁ j * ev x₂ j)
    (hx : (∑ h : H, ρ (d h) x) = 0)
    (B : G × G → J) (hB : ∀ g i, ∃ c : J, ∀ l,
      B (g, R.rep i * d l) = c * (R.rep (g • i) • z (R.factor g i, l))) (g : G) :
    (∏ t : G, ev (ρ (g * t) x) (B (g, t))) = R.transfer ρ x ev z g := by
  rw [← R.coord.prod_comp (fun t => ev (ρ (g * t) x) (B (g, t))), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  obtain ⟨c, hc⟩ := hB g i
  simp only [coord_apply, hc, map_mul (ev _), ← mul_assoc g, Finset.prod_mul_distrib]
  rw [constant_prod ρ x ev hadd hx (g * R.rep i), one_mul]
  unfold term
  apply Finset.prod_congr rfl
  intro l _
  rw [R.translate, mul_assoc, map_mul d]

theorem transfer_mul {Γ : Type u} [Group Γ] (π : Γ →* G) (act : Γ → M →* M)
    (hadd : ∀ x₁ x₂ j, ev (x₁ + x₂) j = ev x₁ j * ev x₂ j)
    (hx : (∑ h : H, ρ (d h) x) = 0)
    (hz : ∀ k l m, z (k * l, m) * z (k, l) = (d k • z (l, m)) * z (k, l * m))
    (he : ∀ (s : Γ) w j, act s (ev w j) = ev (ρ (π s) w) (π s • j))
    (s t : Γ) : R.transfer ρ x ev z (π (s * t)) =
      R.transfer ρ x ev z (π s) * act s (R.transfer ρ x ev z (π t)) := by
  unfold transfer
  rw [map_mul, ← Equiv.prod_comp (MulAction.toPerm (π t)) (fun i =>
    term ρ x ev d z (R.rep (π s • i)) (R.factor (π s) i)),
    map_prod, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [R.factor_mul, mul_smul, term_mul ρ x ev z hadd hx hz, ← R.translate]
  apply congrArg (term ρ x ev d z (R.rep (π s • π t • i)) (R.factor (π s) (π t • i)) * ·)
  unfold term
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro l _
  rw [he, mul_smul, mul_assoc, map_mul ρ (π s), Module.End.mul_apply]

variable {N : Type u} [CommGroup N] (p : M →* N)

/-- Projection away from the support of all conjugates of the subgroup cocycle. -/
theorem project_away (hp : ∀ (a : G) w k l, p (ev w (a • z (k, l))) = 1) (g : G) :
    p (R.transfer ρ x ev z g) = 1 := by
  unfold transfer term
  simp only [map_prod, hp, Finset.prod_const_one]

/-- At a place fixed by precisely the subgroup, only the identity coset contributes. -/
theorem project_base
    (hp : ∀ a : G, a ∉ d.range → ∀ w k l, p (ev w (a • z (k, l))) = 1) (h : H) :
    p (R.transfer ρ x ev z (d h)) =
      ∏ l : H, p (ev (ρ (d (h * l)) x) (z (h, l))) := by
  classical
  unfold transfer
  rw [map_prod, Finset.prod_eq_single_of_mem (↑(1 : G) : G ⧸ d.range) (Finset.mem_univ _)]
  · rw [smul_base, R.base, R.factor_base]
    simp only [term, one_mul, one_smul, map_prod]
  · intro i _ hi
    have hr : R.rep (d h • i) ∉ d.range := by
      rintro ⟨k, he⟩
      apply hi
      apply (MulAction.bijective (α := G) (β := G ⧸ d.range) (d h)).injective
      change d h • i = d h • (↑(1 : G) : G ⧸ d.range)
      rw [smul_base, ← R.proj (d h • i), ← he]
      simpa [R.base] using R.proj_mul ↑(1 : G) k
    unfold term
    rw [map_prod]
    exact Finset.prod_eq_one fun l _ => hp _ hr _ _ _

end Representatives

end Langlands.Stabilization.Elliptic.TorusTransfer
