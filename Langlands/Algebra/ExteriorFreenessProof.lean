import Langlands.Algebra.ExteriorFreeness
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Free

/-! # Elimination in finite free exterior modules -/

namespace Langlands.Algebra

open Module ExteriorAlgebra
open Set.powersetCard

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Multiplication by a signed complementary monomial isolates the coefficient of `s`
when all lower degrees vanish. -/
private lemma selectMonomial (b : Basis ι F V) (s : Finset ι) :
    ∃ y : ExteriorAlgebra F V, ∀ x : ExteriorAlgebra F V,
      (∀ t ∈ (b.ExteriorAlgebra.repr x).support, s.card ≤ t.card) →
      y * x = b.ExteriorAlgebra.repr x s • b.ExteriorAlgebra Finset.univ := by
  classical
  let B := b.ExteriorAlgebra
  have hd : Disjoint (ofCard (s := sᶜ) rfl).val (ofCard (s := s) rfl).val := disjoint_compl_left
  have hd' : (disjUnion hd).val = Finset.univ := by
    rw [coe_disjUnion, Finset.disjUnion_eq_union]
    change sᶜ ∪ s = Finset.univ
    ext i
    simp [or_comm, em]
  have hprod := basis_mul_of_disjoint b _ _ hd
  rw [hd'] at hprod
  refine ⟨(Equiv.Perm.sign (permOfDisjoint hd))⁻¹ • B sᶜ, ?_⟩
  intro x hmin
  have hmul : B sᶜ * x = B.repr x s • (B sᶜ * B s) := by
    conv_lhs => rhs; rw [← B.sum_repr x]
    rw [Finset.mul_sum, Finset.sum_eq_single s, mul_smul_comm]
    · intro t _ hts
      by_cases ht : B.repr x t = 0
      · rw [ht, zero_smul, mul_zero]
      have hn : ¬ Disjoint sᶜ t := by
        intro hd
        exact (hmin t (Finsupp.mem_support_iff.mpr ht)).not_gt (Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨disjoint_compl_left_iff.mp hd, hts⟩))
      rw [mul_smul_comm]
      have hz : B sᶜ * B t = 0 := basis_mul_of_not_disjoint b
        (ofCard (s := sᶜ) rfl) (ofCard (s := t) rfl) hn
      rw [hz, smul_zero]
    · simp
  rw [smul_mul_assoc, hmul, show B sᶜ * B s = _ from hprod, smul_comm, inv_smul_smul]

/-- Every nonzero principal left ideal contains the top class. -/
private lemma top_mul (b : Basis ι F V) (x : ExteriorAlgebra F V) (hx : x ≠ 0) :
    ∃ y, y * x = b.ExteriorAlgebra Finset.univ := by
  classical
  let B := b.ExteriorAlgebra
  have h : (B.repr x).support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff B.repr B.repr.injective).mpr hx)
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ Finset.card h
  obtain ⟨u, hu⟩ := selectMonomial b s
  have hc : B.repr x s ≠ 0 := Finsupp.mem_support_iff.mp hs
  refine ⟨(B.repr x s)⁻¹ • u, ?_⟩
  rw [smul_mul_assoc, hu x hmin, inv_smul_smul₀ hc]

/-- A scalar whose product on the left by the top class is nonzero is a unit. -/
private lemma unit_pivot (b : Basis ι F V) :
    ∀ a, b.ExteriorAlgebra Finset.univ * a ≠ 0 → IsUnit a := by
  classical
  let _ : FiniteDimensional F (ExteriorAlgebra F V) := Module.Finite.of_basis b.ExteriorAlgebra
  intro a ha
  have hinj : Function.Injective (LinearMap.mulRight F a) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro x hx
    change x * a = 0 at hx
    by_contra h
    obtain ⟨y, hy⟩ := top_mul b x h
    exact ha (by rw [← hy, mul_assoc, hx, mul_zero])
  obtain ⟨x, hx⟩ := LinearMap.surjective_of_injective hinj 1
  change x * a = 1 at hx
  exact ⟨⟨a, x, hinj (show a * x * a = 1 * a by rw [mul_assoc, hx, mul_one, one_mul]), hx⟩, rfl⟩

section Elim
variable {A M : Type*} [Ring A] [AddCommGroup M] [Module A M]

/-- The kernel of a basis coordinate has the remaining coordinates as free parameters. -/
private lemma coordFree {I : Type*} [Fintype I] (b : Basis I A M) (i : I) :
    Module.Free A (LinearMap.ker (b.coord i)) := by
  classical
  let L : (LinearMap.ker (b.coord i)) →ₗ[A] ({j // j ≠ i} → A) :=
    LinearMap.pi fun j => (b.coord j.val).domRestrict _
  apply Module.Free.of_equiv (LinearEquiv.ofBijective L ?_).symm
  constructor
  · intro x y hxy
    apply Subtype.ext
    apply b.repr.injective
    ext j
    by_cases hj : j = i
    · subst j
      exact (show b.coord i x.val = 0 from x.property).trans
        (show b.coord i y.val = 0 from y.property).symm
    exact congrFun hxy ⟨j, hj⟩
  · intro f
    let g : I → A := fun j => if h : j ≠ i then f ⟨j, h⟩ else 0
    have hg (j : I) : b.coord j (b.equivFun.symm g) = g j :=
      congrFun (b.equivFun.apply_symm_apply g) j
    refine ⟨⟨b.equivFun.symm g, show b.coord i _ = 0 by rw [hg]; simp [g]⟩, ?_⟩
    ext j
    exact (hg j.val).trans (dite_eq_left j.property)

/-- Normalize a unit coordinate by right multiplication to retain left linearity. -/
private lemma pivot [Module.Free A M] [Module.Finite A M]
    (z : A) (hz : ∀ a, z * a ≠ 0 → IsUnit a) (v : M) (hv : z • v ≠ 0) :
    ∃ h : M →ₗ[A] A, h v = 1 ∧ Module.Free A (LinearMap.ker h) := by
  classical
  let b := Module.Free.chooseBasis A M
  obtain ⟨i, hi⟩ : ∃ i, z * b.coord i v ≠ 0 := by
    by_contra! h
    apply hv
    apply b.repr.injective
    ext i
    rw [map_smul, map_zero]
    exact h i
  obtain ⟨u, hu⟩ := hz _ hi
  let h := (LinearMap.mulRight A (↑u⁻¹ : A)).comp (b.coord i)
  refine ⟨h, show b.coord i v * (↑u⁻¹ : A) = 1 by rw [← hu, Units.mul_inv], ?_⟩
  have hk : LinearMap.ker h = LinearMap.ker (b.coord i) := by
    ext x
    change b.coord i x * (↑u⁻¹ : A) = 0 ↔ b.coord i x = 0
    exact Units.mul_left_eq_zero u⁻¹
  rw [hk]
  exact coordFree b i

variable {N : Type*} [AddCommGroup N] [Module A N]

/-- Eliminate one source generator and one target coordinate at each step. -/
private lemma freeCokerFin (z : A) (hz0 : z ≠ 0) (hz : ∀ a, z * a ≠ 0 → IsUnit a)
    (n : ℕ) [Module.Free A M] [Module.Finite A M]
    (f : (Fin n → A) →ₗ[A] M) (g : M →ₗ[A] N)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ m, g m = 0 ↔ ∃ x, f x = m) : Module.Free A N := by
  classical
  induction n generalizing M with
  | zero =>
    apply Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨?_, hg⟩)
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro m hm
    obtain ⟨x, rfl⟩ := (hex m).mp hm
    rw [Subsingleton.elim x 0, map_zero]
  | succ n ih =>
    let e := Fin.consLinearEquiv A (n := n) (fun _ => A)
    let p : A × (Fin n → A) →ₗ[A] M := f.comp e.toLinearMap
    have hp : Function.Injective p := hf.comp e.injective
    have hgp (x) : g (p x) = 0 := (hex _).mpr ⟨e x, rfl⟩
    let v := p (1, 0)
    have hv : z • v ≠ 0 := by
      intro h
      have h' : z • ((1 : A), (0 : Fin n → A)) = 0 := hp (by rw [map_smul, map_zero]; exact h)
      exact hz0 (by simpa using congrArg Prod.fst h')
    obtain ⟨l, hl, hl'⟩ := pivot z hz v hv
    have hlp (a : A) (x : Fin n → A) : l (p (a, x)) = a + l (p (0, x)) := by
      have h : (a, x) = a • ((1 : A), (0 : Fin n → A)) + (0, x) := by simp
      rw [h, map_add, map_smul, map_add, map_smul]
      change a * l v + _ = _
      rw [hl, mul_one]
    let u := (-(l.comp (p.comp (LinearMap.inr A A (Fin n → A))))).prod LinearMap.id
    let w := (p.comp u).codRestrict (LinearMap.ker l) fun x => by
      change l (p (-l (p (0, x)), x)) = 0
      rw [hlp, neg_add_cancel]
    let q := (LinearMap.id - l.smulRight v).codRestrict (LinearMap.ker l) fun x => by
      change l (x - l x • v) = 0
      rw [map_sub, map_smul, hl, smul_eq_mul, mul_one, sub_self]
    have hq : Function.Surjective q := by
      intro x
      refine ⟨x.val, Subtype.ext ?_⟩
      change x.val - l x.val • v = x.val
      rw [show l x.val = 0 from x.property, zero_smul, sub_zero]
    have _ := Module.Finite.of_surjective q hq
    refine ih w (g.domRestrict (LinearMap.ker l)) ?_ ?_ ?_
    · intro x y h
      exact congrArg Prod.snd (hp (congrArg Subtype.val h))
    · intro y
      obtain ⟨m, rfl⟩ := hg y
      refine ⟨q m, ?_⟩
      change g (m - l m • v) = g m
      rw [map_sub, map_smul, show g v = 0 from hgp _, smul_zero, sub_zero]
    · intro m
      constructor
      · intro hm
        obtain ⟨a, ha⟩ := (hex m.val).mp hm
        obtain ⟨⟨c, x⟩, rfl⟩ := e.surjective a
        change p (c, x) = m.val at ha
        have hc : c = -l (p (0, x)) := eq_neg_of_add_eq_zero_left (by
          rw [← hlp, ha]; exact m.property)
        refine ⟨x, Subtype.ext ?_⟩
        change p (-l (p (0, x)), x) = m.val
        rw [← hc, ha]
      · rintro ⟨x, rfl⟩
        exact hgp (u x)
end Elim

/-- For a nonzero vector, choose a smallest monomial across all coordinates. The same
complementary monomial then puts the entire vector in the image of the top class. -/
private lemma topMultiple (b : Basis ι F V) {M : Type*} [AddCommGroup M]
    [Module (ExteriorAlgebra F V) M] [Module.Free (ExteriorAlgebra F V) M]
    [Module.Finite (ExteriorAlgebra F V) M] (x : M) (hx : x ≠ 0) :
    ∃ (a : ExteriorAlgebra F V) (y : M),
      a • x ≠ 0 ∧ a • x = b.ExteriorAlgebra Finset.univ • y := by
  classical
  let A := ExteriorAlgebra F V
  let B := b.ExteriorAlgebra
  let C := Module.Free.chooseBasis A M
  let T := fun i => (B.repr (C.equivFun x i)).support
  have hT : (Finset.univ.biUnion T).Nonempty := by
    obtain ⟨i, hi⟩ : ∃ i, C.equivFun x i ≠ 0 := by
      by_contra! h
      exact hx (C.equivFun.injective (by ext i; rw [map_zero]; exact h i))
    obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr
      ((map_ne_zero_iff B.repr B.repr.injective).mpr hi)
    exact ⟨t, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ Finset.card hT
  obtain ⟨a, ha⟩ := selectMonomial b s
  let c := fun i => B.repr (C.equivFun x i) s
  have ha' (i) : C.equivFun (a • x) i = c i • B Finset.univ := by
    rw [map_smul]
    exact ha _ fun t ht => hmin t (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, ht⟩)
  refine ⟨a, C.equivFun.symm (fun i => c i • (1 : A)), ?_, ?_⟩
  · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hs
    intro heq
    have h := ha' i
    rw [heq, map_zero, Pi.zero_apply] at h
    exact smul_ne_zero (show c i ≠ 0 from Finsupp.mem_support_iff.mp hi) (B.ne_zero _) h.symm
  · apply C.equivFun.injective
    ext i
    rw [ha', map_smul, C.equivFun.apply_symm_apply]
    change c i • B Finset.univ = B Finset.univ * (c i • (1 : A))
    rw [mul_smul_comm, mul_one]

/-- In a split surjection with nonzero kernel, a kernel vector with a unit coordinate
can be removed while keeping the surjection split. -/
private lemma freeOfRetract (b : Basis ι F V) {M N : Type*}
    [AddCommGroup M] [Module F M] [Module (ExteriorAlgebra F V) M]
    [IsScalarTower F (ExteriorAlgebra F V) M] [Module.Finite F M]
    [Module.Free (ExteriorAlgebra F V) M] [AddCommGroup N] [Module (ExteriorAlgebra F V) N]
    (g : M →ₗ[ExteriorAlgebra F V] N) (r : N →ₗ[ExteriorAlgebra F V] M)
    (hgr : ∀ x, g (r x) = x) : Module.Free (ExteriorAlgebra F V) N := by
  classical
  let A := ExteriorAlgebra F V
  let z := b.ExteriorAlgebra Finset.univ
  generalize hn : finrank F M = n
  induction n using Nat.strong_induction_on generalizing M with
  | h n ih =>
    have _ := Module.Finite.of_restrictScalars_finite F A M
    by_cases hg : Function.Injective g
    · exact Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨hg, fun x => ⟨r x, hgr x⟩⟩)
    rw [injective_iff_map_eq_zero] at hg
    push Not at hg
    obtain ⟨x, hx, hx'⟩ := hg
    obtain ⟨a, y, hax, hxy⟩ := topMultiple b x hx'
    let v := y - r (g y)
    have hv : z • v ≠ 0 := by
      have h : z • g y = 0 := by
        rw [← map_smul, ← hxy, map_smul, hx, smul_zero]
      unfold v
      rw [smul_sub, ← map_smul, h, map_zero, sub_zero, ← hxy]
      exact hax
    have hgv : g v = 0 := by
      unfold v
      rw [map_sub, hgr, sub_self]
    obtain ⟨l, hl, hl'⟩ := pivot z (unit_pivot b) v hv
    have hlt : finrank F (LinearMap.ker l) < n := by
      rw [← hn]
      apply Submodule.finrank_lt (s := (LinearMap.ker l).restrictScalars F)
      intro htop
      have hv' : v ∈ (LinearMap.ker l).restrictScalars F := htop.symm ▸ Submodule.mem_top
      exact one_ne_zero (hl.symm.trans (show l v = 0 from hv'))
    let q := (LinearMap.id - l.smulRight v).codRestrict (LinearMap.ker l) fun x => by
      change l (x - l x • v) = 0
      rw [map_sub, map_smul, hl, smul_eq_mul, mul_one, sub_self]
    have _ : Module.Finite F (LinearMap.ker l) :=
      inferInstanceAs (Module.Finite F ((LinearMap.ker l).restrictScalars F))
    refine ih _ hlt (g.domRestrict (LinearMap.ker l)) (q.comp r) ?_ rfl
    intro x
    change g (r x - l (r x) • v) = x
    rw [map_sub, map_smul, hgv, smul_zero, sub_zero, hgr]

universe u v w

/-- Direct summands are free over the exterior algebra. -/
theorem exteriorSummand : ExteriorSummandStatement.{u, v, w} := by
  intro F _ V _ _ _ M _ _ _ _ _ _ N P h
  exact freeOfRetract (Module.finBasis F V) (N.projectionOnto P h) N.subtype
    (Submodule.projectionOnto_apply_left h)

/-- Freeness of the middle layer of the filtration at the end of Ngô §7.7. -/
theorem exteriorSubquotient : ExteriorSubquotientStatement.{u, v, w} := by
  intro F _ V _ _ _ M _ _ _ _ _ _ K H hKH hK hQ
  classical
  let A := ExteriorAlgebra F V
  let b := Module.finBasis F V
  obtain ⟨r, hr⟩ := H.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr H.mkQ_surjective)
  have hr' (x) : H.mkQ (r x) = x := LinearMap.congr_fun hr x
  let q := (LinearMap.id - r.comp H.mkQ).codRestrict H fun x => by
    change x - r (H.mkQ x) ∈ H
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hr', sub_self]
  have hq (x : H) : q (H.subtype x) = x := by
    apply Subtype.ext
    change x.val - r (H.mkQ x.val) = x.val
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero H).mpr x.property, map_zero, sub_zero]
  have _ := freeOfRetract b q H.subtype hq
  have _ : Module.Finite F K := inferInstanceAs (Module.Finite F (K.restrictScalars F))
  have _ : Module.Finite F H := inferInstanceAs (Module.Finite F (H.restrictScalars F))
  have _ := Module.Finite.of_restrictScalars_finite F A K
  have _ := Module.Finite.of_restrictScalars_finite F A H
  let C := Module.Free.chooseBasis A K
  let e := (C.reindex (Fintype.equivFin _)).equivFun.symm
  let i := (Submodule.inclusion hKH).comp e.toLinearMap
  let p := K.comap H.subtype
  refine freeCokerFin (b.ExteriorAlgebra Finset.univ) (b.ExteriorAlgebra.ne_zero _)
    (unit_pivot b) _ i p.mkQ ((Submodule.inclusion_injective hKH).comp e.injective)
    p.mkQ_surjective ?_
  intro m
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hm
    obtain ⟨x, hx⟩ := e.surjective ⟨m.val, hm⟩
    exact ⟨x, Subtype.ext (congrArg (fun k : K => k.val) hx)⟩
  · rintro ⟨x, rfl⟩
    exact (e x).property

/-- Freeness of summands and middle subquotients. -/
theorem exteriorFreeness : ExteriorFreenessStatement.{u, v, w} :=
  ⟨exteriorSummand, exteriorSubquotient⟩

end Langlands.Algebra
