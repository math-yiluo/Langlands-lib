import Langlands.Endoscopy.Weighted.GradeBracketLift
import Langlands.Algebra.JacobsonMorozov
import Langlands.GroupScheme.Rational.CentralRootRestriction
import Langlands.GroupScheme.Torus.CentralRigidityReduction

/-! # Positive-weight bracket surjectivity in bounded characteristic -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

universe u

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

section Operators

open Module

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
  {A B H : End k V}

private theorem shift_raise_pow (hHA : H * A = A * H + (2 : k) • A) (n : ℕ) :
    (H - (n : k) • 1) * A ^ n = A ^ n * (H + (n : k) • 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (H - ((n + 1 : ℕ) : k) • 1) * A =
        A * (H - (n : k) • 1) + A := by
      rw [sub_mul, hHA, smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_one,
        Nat.cast_succ]
      module
    rw [pow_succ', ← mul_assoc, h, add_mul, mul_assoc A, ih]
    simp only [mul_add, mul_smul_comm, mul_one, Nat.cast_succ, mul_assoc]
    module

/-- A positive Cartan eigenvalue `i` and a bound on the raising order of `y`
force its class in the raising cokernel to vanish. -/
theorem mem_raise_range_of_order (hAB : A * B = B * A + H)
    (hHA : H * A = A * H + (2 : k) • A)
    {i : ℕ} (hi : 0 < i) {y : V} (hy : H y = (i : k) • y)
    {n : ℕ} (hp : i + n ≤ ringChar k) (hn : (A ^ n) y = 0) :
    y ∈ A.range := by
  have cast {m : ℕ} (h : 0 < m) (hm : m < ringChar k) : (m : k) ≠ 0 :=
    fun e => Nat.not_dvd_of_pos_of_lt h hm ((ringChar.spec k m).mp e)
  have stable {v : V} (hv : v ∈ A.range) : H v ∈ A.range := by
    obtain ⟨w, rfl⟩ := hv
    refine ⟨H w + (2 : k) • w, ?_⟩
    simpa only [map_add, map_smul, End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply] using (LinearMap.congr_fun hHA w).symm
  suffices aux : ∀ m : ℕ, i + m ≤ ringChar k → ∀ x : V, (A ^ m) x = 0 →
      ∀ c : k, c ≠ 0 → x - c • y ∈ A.range → y ∈ A.range by
    exact aux n hp y hn 1 one_ne_zero (by simp)
  intro m
  induction m with
  | zero =>
    intro _ x hx c hc h
    have he : x = 0 := by simpa using hx
    rw [he, zero_sub] at h
    simpa [smul_smul, hc] using A.range.smul_mem c⁻¹ (A.range.neg_mem h)
  | succ m ih =>
    intro hpm x hx c hc h
    have hc₁ : (m : k) + 1 ≠ 0 := by
      simpa using cast (m := m + 1) (by omega) (by omega)
    have hc₂ : (i : k) + m ≠ 0 := by
      simpa using cast (m := i + m) (by omega) (by omega)
    have e := Langlands.Algebra.pow_succ_mul_eq_of_sl2_pair hAB hHA m
    rw [shift_raise_pow hHA] at e
    refine ih (by omega) (((m : k) + 1) • (H x + (m : k) • x) - A (B x)) ?_
      (((m : k) + 1) * ((i : k) + m) * c) (mul_ne_zero (mul_ne_zero hc₁ hc₂) hc) ?_
    · rw [map_sub, map_smul, sub_eq_zero]
      have he := LinearMap.congr_fun e x
      simp only [End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, End.one_apply,
        hx, map_zero, zero_add] at he
      simpa only [pow_succ A m, End.mul_apply] using he.symm
    · have h₁ := A.range.sub_mem
        (A.range.smul_mem ((m : k) + 1) (A.range.add_mem (stable h) (A.range.smul_mem (m : k) h)))
        (show A (B x) ∈ A.range from ⟨B x, rfl⟩)
      rw [map_sub, map_smul, hy] at h₁
      convert h₁ using 1
      module

end Operators

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
/-- If `X` has weight two, the cocharacter differential is `[X,Y]`,
and no weight reaches the characteristic, then every vector of positive
weight lies in the image of bracketing with `X`. -/
theorem bracket_surjective_of_bounded_weights
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G)
    {X Y : Additive (lieKernel G k)}
    (hx : X ∈ weightSpace ν (Gm.powerHom _ 2))
    (hXY : ⁅X,Y⁆ = Lie.cocharacterLieVector ν)
    (hb : ∀ w : ℤ, (ringChar k : ℤ) ≤ w → weightSpace ν (Gm.powerHom _ w) = ⊥)
    {w : ℤ} (hw : 0 < w) {y : Additive (lieKernel G k)}
    (hy : y ∈ weightSpace ν (Gm.powerHom _ w)) :
    ∃ z : Additive (lieKernel G k), ⁅z,X⁆ = y := by
  by_cases h : (ringChar k : ℤ) ≤ w
  · rw [hb w h, Submodule.mem_bot] at hy
    exact ⟨0, by rw [hy, zero_lie]⟩
  let A : Module.End k (Additive (lieKernel G k)) := LieAlgebra.ad k _ X
  let B : Module.End k (Additive (lieKernel G k)) := LieAlgebra.ad k _ Y
  let H : Module.End k (Additive (lieKernel G k)) :=
    LieAlgebra.ad k _ (Lie.cocharacterLieVector ν)
  have hAB : A * B = B * A + H := by
    apply LinearMap.ext
    intro v
    change ⁅X, ⁅Y,v⁆⁆ = ⁅Y, ⁅X,v⁆⁆ + ⁅Lie.cocharacterLieVector ν,v⁆
    rw [← hXY, leibniz_lie, add_comm]
  have hHA : H * A = A * H + (2 : k) • A := by
    apply LinearMap.ext
    intro v
    change ⁅Lie.cocharacterLieVector ν, ⁅X,v⁆⁆ =
      ⁅X, ⁅Lie.cocharacterLieVector ν,v⁆⁆ + (2 : k) • ⁅X,v⁆
    rw [leibniz_lie, Lie.lie_cocharacterLieVector_of_mem_weightSpace ν 2 hx, smul_lie,
      Int.cast_ofNat, add_comm]
  have he : H y = (w.toNat : k) • y := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hw.le]
    exact Lie.lie_cocharacterLieVector_of_mem_weightSpace ν w hy
  have hm (n : ℕ) : (A ^ n) y ∈ weightSpace ν (Gm.powerHom _ (w + 2 * n)) := by
    induction n with
    | zero => simpa using hy
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, show w + 2 * ((n.succ : ℕ) : ℤ) =
        2 + (w + 2 * n) by omega, map_add]
      exact Lie.lie_mem_weightSpace_add ν hx ih
  let n := ringChar k - w.toNat
  have hn := hm n
  rw [hb _ (by unfold n; omega), Submodule.mem_bot] at hn
  obtain ⟨z, hz⟩ := mem_raise_range_of_order hAB hHA (by omega) he (by unfold n; omega) hn
  change ⁅X,z⁆ = y at hz
  exact ⟨-z, by rw [neg_lie, lie_skew, hz]⟩

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- The graded raising condition follows from a bounded cocharacter with
`dν(1) = [X,Y]`. No grade or weight hypothesis on `Y` is needed. -/
theorem grade_bracket_of_bounded_weights {m : ℕ} [NeZero m]
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    {C : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (j : C ⟶ G) (hj : a.fixedSubgroup.IsRepresentedBy j) (r : ZMod m)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ identityComponent C)
    {X Y : Additive (lieKernel G k)} (hX : X ∈ grade a r)
    (hx : X ∈ weightSpace (χ ≫ identityComponentι C ≫ j) (Gm.powerHom _ 2))
    (hXY : ⁅X,Y⁆ = Lie.cocharacterLieVector (χ ≫ identityComponentι C ≫ j))
    (hb : ∀ w : ℤ, (ringChar k : ℤ) ≤ w →
      weightSpace (χ ≫ identityComponentι C ≫ j) (Gm.powerHom _ w) = ⊥) :
    ∀ i : ℤ, 1 ≤ i → ∀ y ∈ grade a r ⊓ weightSpace (χ ≫ identityComponentι C ≫ j)
      (Gm.powerHom _ (i + 2)), ∃ z ∈ weightSpace χ (Gm.powerHom _ i),
        ⁅Lie.targetMapLinear (identityComponentι C ≫ j) k z, X⁆ = y := by
  intro i hi y hy
  exact grade_bracket_lift a j hj r χ i hX hx hy
    (bracket_surjective_of_bounded_weights _ hx hXY hb (w := i + 2) (by omega) hy.2)

private theorem zero_weight_member {D : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom D.X.hom] (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ D) (i : ℤ) :
    (0 : Additive (lieKernel D k)) ∈ weightSpace χ (Gm.powerHom _ i) :=
  Submodule.zero_mem _

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
/-- The trivial cocharacter gives the required weight and bracket conditions at zero. -/
theorem grade_bracket_for_zero {m : ℕ} [NeZero m]
    (a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G)
    {C : GroupScheme (Spec (CommRingCat.of k))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
    (j : C ⟶ G) (r : ZMod m) :
    ∃ χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ identityComponent C,
      (0 : Additive (lieKernel G k)) ∈ weightSpace (χ ≫ identityComponentι C ≫ j)
        (Gm.powerHom _ 2) ∧
      ∀ i : ℤ, 1 ≤ i → ∀ y ∈ grade a r ⊓ weightSpace (χ ≫ identityComponentι C ≫ j)
        (Gm.powerHom _ (i + 2)), ∃ z ∈ weightSpace χ (Gm.powerHom _ i),
          ⁅Lie.targetMapLinear (identityComponentι C ≫ j) k z, (0 : Additive (lieKernel G k))⁆ = y := by
  classical
  refine ⟨0, Submodule.zero_mem _, ?_⟩
  intro i hi y hy
  refine ⟨0, zero_weight_member (k := k) (D := identityComponent C) 0 i, ?_⟩
  let ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G := 0
  have hy₀ : y ∈ weightSpace ν 0 := by
    rw [weightSpace_zero_eq_top_of_isCentral ν CentralRigidity.isCentral_zero]
    trivial
  have hyi := hy.2
  have hcomp : (0 : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ identityComponent C) ≫
      identityComponentι C ≫ j = ν := by
    apply (CentralRigidity.hom_eq_one_iff_eq_zero _).mp
    rw [Grp.comp_hom_hom, CentralRigidity.zero_hom_hom, MonObj.one_comp]
  rw [hcomp] at hyi
  have hne : (0 : characterLattice (Gm (Spec (CommRingCat.of k)))) ≠ Gm.powerHom _ (i + 2) := by
    intro e
    rw [← map_zero (Gm.powerHom (Spec (CommRingCat.of k)))] at e
    have := Gm.powerHom_injective k e
    omega
  have hd := (isInternal_weightSpace_of_isSplitTorus k G (Gm _) isSplitTorus_gm ν
    ).submodule_iSupIndep.pairwiseDisjoint hne
  rw [lie_zero]
  exact (Submodule.disjoint_def.mp hd y hy₀ hyi).symm

end Langlands.Endoscopy.Weighted.GradedNilpotent
