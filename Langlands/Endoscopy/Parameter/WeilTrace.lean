import Langlands.Endoscopy.Parameter.WeilConstituents
import Langlands.VirtualRepresentation.Weil.ExactRealizationProof
import Langlands.LinearAlgebra.PositiveTraceForms
import Mathlib.RepresentationTheory.Character

/-! # Recovering Weil constituents from characters -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Langlands.VirtualRepresentation Weil ExactCoefficients Langlands.FiniteRepresentation
open scoped MonoidAlgebra Classical
universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]

/-- Evaluation of the trace character of an actual continuous isomorphism class. -/
def weilClassTrace (g : G) : ContinuousClasses.{u,v} G → ℂ :=
  Quotient.lift (fun A => A.val.representation.character g) fun _ _ h => by
    obtain ⟨e⟩ := h
    exact congrFun (Representation.char_iso e) g

theorem weilClassTrace_additive (g : G) :
    ExactGrothendieckGroup.IsExactAdditive _ (weilClassTrace.{u,v} g) := by
    intro A B C f q h
    exact PositiveTraceForms.trace_eq_add_of_exact f.toLinearMap q.toLinearMap h.1 h.2.1 h.2.2
      (A.val.representation g) (B.val.representation g) (C.val.representation g)
      (f.isIntertwining' g).symm (q.isIntertwining' g)

/-- Evaluation of the character on the exact Grothendieck group. -/
def weilExactTrace (g : G) : ContinuousExactGroup.{u,v} G →ₗ[ℤ] ℂ :=
  ExactGrothendieckGroup.lift _ (weilClassTrace g) (weilClassTrace_additive g)

theorem weilExactTrace_coefficients (g : G) (A : ContinuousObjects.{u,v} G) :
    weilExactTrace g (realizeExact G (coefficients A)) = A.val.representation.character g := by
  rw [coefficients, realizeExact_seriesSum]
  exact ExactGrothendieckGroup.lift_ofRepresentation _ _ (weilClassTrace_additive g) A

private theorem trace_generator (g : G) (b : IrreducibleBasis.{u,v} G) :
    weilExactTrace g (realizeExact G (generator b)) = (representative b).representation.character g := by
  rw [realizeExact_generator]
  refine (ExactGrothendieckGroup.lift_ofClass _ _ (weilClassTrace_additive g)
    (basisContinuousClass G b)).trans ?_
  rw [basisContinuousClass, ← Quotient.out_eq b.2.val]
  rfl

private theorem rep_simple (b : IrreducibleBasis.{u,v} G) :
    IsSimpleModule ℂ[G] (representative b).representation.asModule :=
  (Representation.irreducible_iff_isSimpleModule_asModule _).mp b.2.val.out.property.2

private theorem rep_eq {a b : IrreducibleBasis.{u,v} G}
    (e : (representative a).representation.asModule ≃ₗ[ℂ[G]]
      (representative b).representation.asModule) : a = b := by
  let ρ := (representative a).representation
  let σ := (representative b).representation
  apply basis_ext
  rw [← Quotient.out_eq a.2.val, ← Quotient.out_eq b.2.val]
  apply Quotient.sound
  change Nonempty (ρ.Equiv σ)
  let f := ρ.asModuleEquiv.symm.trans ((e.restrictScalars ℂ).trans σ.asModuleEquiv)
  refine ⟨Representation.Equiv.mk f fun g => LinearMap.ext fun v => ?_⟩
  change σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g v))) =
    σ g (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm v)))
  rw [ρ.asModuleEquiv_symm_map_rho, e.map_smul, σ.asModuleEquiv_map_smul, σ.asAlgebraHom_of]

private def algebraTrace (b : IrreducibleBasis.{u,v} G) (r : ℂ[G]) : ℂ :=
  LinearMap.trace ℂ _ ((representative b).representation.asAlgebraHom r)

private theorem isolate (S : Finset (IrreducibleBasis.{u,v} G)) (b : S) :
    ∃ r : ℂ[G], algebraTrace b.val r ≠ 0 ∧ ∀ a ∈ S, a ≠ b.val → algebraTrace a r = 0 := by
  let M := fun a : S => (representative a.val).representation.asModule
  let : ∀ a, IsSimpleModule ℂ[G] (M a) := fun a => rep_simple a.val
  obtain ⟨r,hr⟩ := PositiveTraceForms.exists_isotypic_action (A := ℂ[G]) M b
  have ht (a : S) : algebraTrace a.val r =
      LinearMap.trace ℂ (M a) (PositiveTraceForms.act (M a) r) := by
    rw [← LinearMap.trace_conj' _ (representative a.val).representation.asModuleEquiv]
    rfl
  refine ⟨r, ?_, ?_⟩
  · rw [ht, hr, ite_eq_left ⟨LinearEquiv.refl _ _⟩, LinearMap.trace_id]
    have := IsSimpleModule.nontrivial ℂ[G] (M b)
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℂ) (M := M b)).ne'
  · intro a ha hab
    rw [ht ⟨a,ha⟩, hr, ite_eq_right (fun h => hab (rep_eq h.some)), map_zero]

private theorem trace_expansion (x : IrreducibleLattice.{u,v} G) (g : G) :
    weilExactTrace g (realizeExact G x) =
      ∑ b ∈ x.support, (x b : ℂ) * algebraTrace b (MonoidAlgebra.of ℂ G g) := by
  have hx : (∑ b ∈ x.support, x b • generator b) = x := by
    simpa only [generator, Finsupp.smul_single_one] using
      (show (∑ b ∈ x.support, Finsupp.single b (x b)) = x from x.sum_single)
  conv => lhs; rw [← hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_zsmul, map_zsmul, trace_generator, zsmul_eq_mul, algebraTrace,
    Representation.asAlgebraHom_of]
  rfl

private theorem algebraTrace_zero (x : IrreducibleLattice.{u,v} G)
    (h : ∀ g, weilExactTrace g (realizeExact G x) = 0) (r : ℂ[G]) :
    ∑ b ∈ x.support, (x b : ℂ) * algebraTrace b r = 0 := by
  induction r using MonoidAlgebra.induction_on with
  | of g => exact (trace_expansion x g).symm.trans (h g)
  | add r s hr hs =>
    simp only [algebraTrace, map_add, mul_add, Finset.sum_add_distrib] at *
    rw [hr, hs, add_zero]
  | smul c r hr =>
    simp only [algebraTrace, map_smul, mul_smul_comm, ← Finset.smul_sum] at *
    rw [hr, smul_zero]

/-- The trace character determines every integral multiplicity. -/
theorem weilExactTrace_separates (x : IrreducibleLattice.{u,v} G)
    (h : ∀ g, weilExactTrace g (realizeExact G x) = 0) : x = 0 := by
  ext b
  by_contra hne
  have hb : b ∈ x.support := Finsupp.mem_support_iff.mpr hne
  obtain ⟨r,hr,hs⟩ := isolate x.support ⟨b,hb⟩
  have hz := algebraTrace_zero x h r
  rw [Finset.sum_eq_single_of_mem b hb (fun a ha hab => by
    rw [hs a ha hab, mul_zero])] at hz
  exact hne (Int.cast_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hr))

/-- A trace decomposition on all group elements gives the multiset of all
Jordan–Hölder factors, with repetitions in the index multiset retained. -/
theorem weilConstituents_of_trace {ι : Type*} (A : ContinuousObjects.{u,v} G)
    (M : Multiset ι) (B : ι → ContinuousObjects.{u,v} G)
    (h : ∀ g, A.val.representation.character g =
      (M.map fun i => (B i).val.representation.character g).sum) :
    weilConstituents A = M.bind (fun i => weilConstituents (B i)) := by
  have he : coefficients A = (M.map fun i => coefficients (B i)).sum := by
    apply sub_eq_zero.mp
    apply weilExactTrace_separates
    intro g
    rw [map_sub, map_sub, weilExactTrace_coefficients, map_multiset_sum, map_multiset_sum,
      Multiset.map_map, Multiset.map_map, sub_eq_zero, h]
    simp only [Function.comp_apply, weilExactTrace_coefficients]
  ext b
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count, he, Multiset.count_bind]
  clear h he
  induction M using Multiset.induction_on with
  | empty => simp
  | cons i M ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply,
      Multiset.map_cons, Multiset.sum_cons, Nat.cast_add, weilConstituents_count, ih]

open LocalKind
variable [IsTopologicalGroup G] {n : ℕ}

/-- Restriction of a trace decomposition to the infinitesimal diagonal. -/
theorem diagonalWeil_constituents_of_trace (ν : WeilNorm G) {ι : Type*} {d : ι → ℕ}
    (A : ARep nonarchimedean G n) (M : Multiset ι) (B : ∀ i, ARep nonarchimedean G (d i))
    (h : ∀ g, Matrix.trace (diagonalWeil A ν g).val =
      (M.map fun i => Matrix.trace (diagonalWeil (B i) ν g).val).sum) :
    matrixConstituents (diagonalWeil A ν) =
      M.bind (fun i => matrixConstituents (diagonalWeil (B i) ν)) := by
  simp only [diagonalWeil_constituents]
  apply weilConstituents_of_trace
  intro g
  have hg := h g
  simp only [← Matrix.trace_toLin'_eq] at hg
  exact hg

end Langlands.Endoscopy.Parameter
