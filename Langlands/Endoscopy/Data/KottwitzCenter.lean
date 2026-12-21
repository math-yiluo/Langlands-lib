import Langlands.Endoscopy.Data.KottwitzAut
import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Discreteness of the fixed central quotient

For Kottwitz (1984), §7.3, it suffices that each component of `D.CenterQuotient`
is a point. We prove this locally, by averaging a Lie algebra element over the
cosets of the subgroup supplied by `HasFiniteAction`.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data.EndoscopicDatum
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.LinearLieGroup
open scoped Matrix Matrix.Norms.Operator Topology
open NormedSpace

universe u
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}

private theorem closed_ambient (ha : L.toMatrixLGroup.Algebraic) :
    IsClosed (L.dual : Set (ComplexGL L.n)) := by
  rw [← closure_subset_iff_isClosed]
  intro g hg
  apply ha
  intro p hp
  have hc : Continuous (fun y : ComplexGL L.n => fun ij : Fin L.n × Fin L.n => y.val ij.1 ij.2) :=
    continuous_pi fun ij => Units.continuous_val.matrix_elem ij.1 ij.2
  exact closure_minimal (t := {y : ComplexGL L.n |
    MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0}) (fun y hy => hp y hy)
    (isClosed_eq (p.continuous_eval.comp hc) continuous_const) hg

variable [TopologicalSpace W] {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)

private theorem closed_endoscopic (ha : L.toMatrixLGroup.Algebraic) :
    IsClosed (D.dual : Set (ComplexGL L.n)) := by
  let S := {g | g ∈ L.dual ∧ D.s * g = g * D.s}
  have hS : IsClosed S := (closed_ambient ha).inter (isClosed_eq
    (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
  have h1 : (1 : ComplexGL L.n) ∈ S := ⟨L.dual.one_mem, by simp⟩
  have he : (D.dual : Set (ComplexGL L.n)) = connectedComponentIn S 1 :=
    Set.ext fun _ => D.mem_dual_iff
  rw [he, connectedComponentIn_eq_image h1]
  exact hS.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent

private theorem closed_centerFixed (ha : L.toMatrixLGroup.Algebraic) :
    IsClosed (D.centerFixed : Set (ComplexGL L.n)) := by
  have hc : IsClosed (center L.toMatrixLGroup : Set (ComplexGL L.n)) :=
    (closed_ambient ha).inter (Set.isClosed_centralizer _)
  have hD : IsClosed (D.dualCenter : Set (ComplexGL L.n)) :=
    (D.closed_endoscopic ha).inter (Set.isClosed_centralizer _)
  refine hD.inter (s₂ := {z : ComplexGL L.n | ∀ x ∈ D.group,
      x.1 * z * x.1⁻¹ * z⁻¹ ∈ center L.toMatrixLGroup}) ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun x => ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ => hc.preimage (show Continuous
    (fun z : ComplexGL L.n => x.1 * z * x.1⁻¹ * z⁻¹) by fun_prop)

local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ

private theorem commute_derivative {n : ℕ} {f : ℝ → Mat n} {A B : Mat n}
    (hd : HasDerivAt f A 0) (hc : ∀ t, Commute B (f t)) : Commute B A := by
  have he : (fun t => B * f t) = fun t => f t * B := funext fun t => (hc t).eq
  have h := hd.const_mul B
  rw [he] at h
  exact h.unique (hd.mul_const B)

/-- Differentiate the central commutator along the exponential curve. -/
private theorem commute_difference {X : Mat L.n}
    (hX : ∀ t : ℝ, expUnit _ (t • X) ∈ D.centerFixed)
    {x : ComplexGL L.n × W} (hx : x ∈ D.group) {g : ComplexGL L.n} (hg : g ∈ L.dual) :
    Commute g.val (x.1.val * X * (x.1⁻¹).val - X) := by
  have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa using! hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have hd' : HasDerivAt (fun t : ℝ => exp (-(t • X))) (-X) 0 := by
    simpa using! hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0
  have h := ((hd.const_mul x.1.val).mul_const (x.1⁻¹).val).mul hd'
  simp only [zero_smul, neg_zero, exp_zero, mul_one, Units.mul_inv, one_mul, ← sub_eq_add_neg] at h
  refine commute_derivative h fun t => ?_
  have hz := (hX t).2 x hx
  exact congrArg Units.val (Subgroup.mem_centralizer_iff.mp hz.2 g hg)

omit [TopologicalSpace W] in
open scoped ComplexOrder in
private theorem fixed_of_commute_difference {X : Mat L.n} (hL : L.toMatrixLGroup.IsReductiveModel)
    {g : ComplexGL L.n} (hg : g ∈ L.dual)
    (hc : ∀ h ∈ L.dual, Commute h.val (g.val * X * (g⁻¹).val - X)) :
    g.val * X * (g⁻¹).val = X := by
  -- The commutant is closed under adjoints, and A is orthogonal to it for the trace pairing.
  let A := g.val * X * (g⁻¹).val - X
  obtain ⟨h, hh, he⟩ := hL.2 g hg
  have hcomm : Aᴴ * g.val = g.val * Aᴴ := by
    have he' : g.valᴴ * A = A * g.valᴴ := he ▸ (hc h hh).eq
    simpa using congrArg Matrix.conjTranspose he'
  apply sub_eq_zero.mp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change (Aᴴ * (g.val * X * (g⁻¹).val - X)).trace = 0
  rw [mul_sub, Matrix.trace_sub, ← mul_assoc, ← mul_assoc, hcomm, mul_assoc g.val,
    Matrix.trace_units_conj, sub_self]

private theorem conj_eq_of_inner {X : Mat L.n}
    (hX : ∀ t : ℝ, expUnit _ (t • X) ∈ D.centerFixed)
    (hL : L.toMatrixLGroup.IsReductiveModel) {x : ComplexGL L.n × W} (hx : x ∈ D.group)
    (hi : ∃ g ∈ L.dual, ∀ y ∈ L.dual, x.1 * y * x.1⁻¹ = g * y * g⁻¹) :
    x.1.val * X * (x.1⁻¹).val = X := by
  obtain ⟨g, hg, h⟩ := hi
  have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
    simpa using! hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0
  have he : (fun t : ℝ => x.1.val * exp (t • X) * (x.1⁻¹).val) =
      fun t => g.val * exp (t • X) * (g⁻¹).val :=
    funext fun t => congrArg Units.val (h _ (D.dual_le (hX t).1.1))
  have hdx := (hd.const_mul x.1.val).mul_const (x.1⁻¹).val
  rw [he] at hdx
  have hder := hdx.unique ((hd.const_mul g.val).mul_const (g⁻¹).val)
  rw [hder]
  apply fixed_of_commute_difference hL hg
  rw [← hder]
  exact fun _ hh => D.commute_difference hX hx hh

/-- The kernel over the identity is stable under the first coordinates. -/
private theorem conj_fst_mem_dual {x : ComplexGL L.n × W} (hx : x ∈ D.group)
    {g : ComplexGL L.n} (hg : g ∈ D.dual) : x.1 * g * x.1⁻¹ ∈ D.dual := by
  change (x.1 * g * x.1⁻¹, (1 : W)) ∈ D.group
  have h := D.group.mul_mem (D.group.mul_mem hx (show (g, (1 : W)) ∈ D.group from hg))
    (D.group.inv_mem hx)
  change (x.1 * g * x.1⁻¹, x.2 * 1 * x.2⁻¹) ∈ D.group at h
  simpa using h

private theorem conj_mem_lieDual (ha : L.toMatrixLGroup.Algebraic) {X : Mat L.n}
    (hX : ∀ t : ℝ, expUnit _ (t • X) ∈ D.centerFixed)
    {x : ComplexGL L.n × W} (hx : x ∈ D.group) :
    x.1.val * X * (x.1⁻¹).val ∈ lieSubmodule D.dual (D.closed_endoscopic ha) := by
  intro t
  rw [← smul_mul_assoc, ← mul_smul_comm, expUnit_conj]
  exact D.conj_fst_mem_dual hx (hX t).1.1

private theorem commute_of_elliptic (ha : L.toMatrixLGroup.Algebraic) (he : D.IsElliptic)
    {Y : Mat L.n} (hY : Y ∈ lieSubmodule D.dual (D.closed_endoscopic ha))
    (hf : ∀ x ∈ D.group, Commute x.1.val Y) {g : ComplexGL L.n} (hg : g ∈ L.dual) :
    Commute g.val Y := by
  let f : ℝ → ComplexGL L.n := fun t => expUnit _ (t • Y)
  have hc : Continuous f := (continuous_expUnit _).comp (continuous_id.smul continuous_const)
  have h1 : 1 ∈ Set.range f := ⟨0, Units.ext (by change exp ((0 : ℝ) • Y) = 1; simp)⟩
  apply commute_of_forall_commute_exp
  intro t
  have hmem : f t ∈ center L.toMatrixLGroup := by
    apply he
    refine (isPreconnected_range hc).subset_connectedComponentIn h1 ?_ (Set.mem_range_self t)
    rintro _ ⟨s, rfl⟩
    refine ⟨hY s, fun x hx => Prod.ext ?_ (show 1 * x.2 = x.2 * 1 by simp)⟩
    change f s * x.1 = x.1 * f s
    exact Units.ext ((hf x hx).smul_right s).exp_right.symm.eq
  exact congrArg Units.val (Subgroup.mem_centralizer_iff.mp hmem.2 g hg)

/-- The sum of conjugates is invariant under the permutation of the left cosets. -/
private theorem commute_sum_cosets {n : ℕ} {G : Type*} [Group G] (ρ : G →* ComplexGL n)
    (N : Subgroup G) [Fintype (G ⧸ N)] (X : Mat n)
    (hi : ∀ x ∈ N, (ρ x).val * X * ((ρ x)⁻¹).val = X) (g : G) :
    Commute (ρ g).val (∑ q : G ⧸ N, (ρ q.out).val * X * ((ρ q.out)⁻¹).val) := by
  let f : G → Mat n := fun x => (ρ x).val * X * ((ρ x)⁻¹).val
  have hm (x y : G) : f (x * y) = (ρ x).val * f y * ((ρ x)⁻¹).val := by
    simp only [f, map_mul, mul_inv_rev, Units.val_mul, mul_assoc]
  have hq (q : G ⧸ N) : f (g * q.out) = f (g • q).out := by
    have hh : (g • q).out⁻¹ * (g * q.out) ∈ N := by
      rw [← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
    have ht := hm (g • q).out ((g • q).out⁻¹ * (g * q.out))
    rw [mul_inv_cancel_left, show f _ = X from hi _ hh] at ht
    exact ht
  let Y := ∑ q : G ⧸ N, f q.out
  have hfix : (ρ g).val * Y * ((ρ g)⁻¹).val = Y := by
    unfold Y
    rw [Finset.mul_sum, Finset.sum_mul]
    trans ∑ q : G ⧸ N, f (g • q).out
    · apply Finset.sum_congr rfl
      intro q _
      rw [← hm, hq]
    exact Equiv.sum_comp (MulAction.toPerm g) (fun q : G ⧸ N => f q.out)
  change (ρ g).val * Y = Y * (ρ g).val
  calc
    _ = (ρ g).val * Y * ((ρ g)⁻¹).val * (ρ g).val := by rw [mul_assoc, Units.inv_mul, mul_one]
    _ = _ := by rw [hfix]

private theorem commute_of_sum {n : ℕ} {Q : Type*} [Fintype Q] [Nonempty Q]
    {B X : Mat n} (f : Q → Mat n) (hs : Commute B (∑ q, f q))
    (hd : ∀ q, Commute B (f q - X)) : Commute B X := by
  -- Subtracting the sum of the differences recovers a positive multiple of X.
  have ht : Commute B (∑ q, (f q - X)) := Commute.sum_right _ _ _ (fun q _ => hd q)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ] at ht
  have h := hs.sub_right ht
  rw [sub_sub_cancel] at h
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  have h' := h.smul_right (Fintype.card Q : ℝ)⁻¹
  rwa [inv_smul_smul₀ (by positivity : (Fintype.card Q : ℝ) ≠ 0)] at h'

private theorem commute_lie_centerFixed (hL : L.toMatrixLGroup.IsReductiveModel)
    (hfin : L.toMatrixLGroup.HasFiniteAction) (he : D.IsElliptic)
    {X : Mat L.n} (hX : ∀ t : ℝ, expUnit _ (t • X) ∈ D.centerFixed)
    {g : ComplexGL L.n} (hg : g ∈ L.dual) : Commute g.val X := by
  classical
  obtain ⟨N, hN, hi⟩ := hfin
  let H := N.comap ((MonoidHom.snd (ComplexGL L.n) W).comp D.group.subtype)
  let ρ := (MonoidHom.fst (ComplexGL L.n) W).comp D.group.subtype
  let : Fintype (D.group ⧸ H) := Fintype.ofFinite _
  let f := fun q : D.group ⧸ H => (ρ q.out).val * X * ((ρ q.out)⁻¹).val
  have hfix : ∀ x ∈ H, (ρ x).val * X * ((ρ x)⁻¹).val = X :=
    fun x hx => D.conj_eq_of_inner hX hL x.property (hi _ (D.le x.property) hx)
  refine commute_of_sum f (D.commute_of_elliptic hL.1 he ?_ ?_ hg) ?_
  · apply Submodule.sum_mem
    exact fun q _ => D.conj_mem_lieDual hL.1 hX q.out.property
  · exact fun x hx => commute_sum_cosets ρ H X hfix ⟨x, hx⟩
  · exact fun q => D.commute_difference hX q.out.property hg

/-- Ellipticity makes the fixed central quotient discrete. The finite-index
subgroup need not be normal. -/
theorem discrete_centerQuotient (hL : L.toMatrixLGroup.IsReductiveModel)
    (hfin : L.toMatrixLGroup.HasFiniteAction) (he : D.IsElliptic) :
    DiscreteTopology D.CenterQuotient := by
  apply QuotientGroup.discreteTopology
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  obtain ⟨V, ho, h1, hV⟩ := exists_nhds_one_subset_expUnit_image (D.closed_centerFixed hL.1)
  have hn := (ho.preimage (continuous_subtype_val (p := (· ∈ D.centerFixed)))).mem_nhds
    (show (1 : D.centerFixed).val ∈ V from h1)
  refine Filter.mem_of_superset hn ?_
  intro u hu
  change u.val ∈ center L.toMatrixLGroup
  refine ⟨D.dual_le u.property.1.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
  obtain ⟨X, hX, hx⟩ := hV u.val hu u.property
  intro g hg
  rw [← hx]
  exact Units.ext (D.commute_lie_centerFixed hL hfin he (X := X) hX hg).exp_right.eq

end Langlands.Endoscopy.Data.EndoscopicDatum
