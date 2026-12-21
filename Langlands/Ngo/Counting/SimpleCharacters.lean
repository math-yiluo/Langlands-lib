import Langlands.Ngo.Counting.DenseTrace
import Mathlib.RepresentationTheory.Irreducible

/-! # Independence of simple characters on a dense set -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Ngo.Counting

open LinearMap
open scoped MonoidAlgebra

universe u v w

section
variable {I : Type*} [Fintype I] (k : Type*) [Field k] {R : Type*} [Ring R] [Algebra k R]
    (V : I → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, Module k (V i)] [∀ i, IsScalarTower k R (V i)]
    [∀ i, FiniteDimensional k (V i)] [∀ i, IsSimpleModule R (V i)]

include k

/-- The action contains each coordinate projection on a finite product of
pairwise inequivalent finite dimensional simple modules. -/
theorem exists_coordinate_action [DecidableEq I]
    (h : ∀ i j, (V i ≃ₗ[R] V j) → i = j) (i : I) :
    ∃ r : R, ∀ j (x : V j), r • x = if j = i then x else 0 := by
  let J := ∀ j, V j
  let p : Module.End R J := (LinearMap.single R V i).comp (LinearMap.proj i)
  have hd (T : Module.End R J) (j l : I) (x : V j) (hn : j ≠ l) :
      T (Pi.single j x) l = 0 := by
    let f : V j →ₗ[R] V l := (LinearMap.proj l).comp (T.comp (LinearMap.single R V j))
    have hf : f = 0 := (LinearMap.bijective_or_eq_zero f).resolve_left
      (fun hb => hn (h j l (LinearEquiv.ofBijective f hb)))
    exact DFunLike.congr_fun hf x
  have hc (T : Module.End R J) : Commute p T := by
    apply LinearMap.pi_ext
    intro j x
    change Pi.single i (T (Pi.single j x) i) = T (Pi.single i (Pi.single j x i))
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same]
      funext l
      by_cases hl : l = i
      · subst l; rw [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hl, hd T i l x (Ne.symm hl)]
    · rw [hd T j i x hj, Pi.single_eq_of_ne (Ne.symm hj), Pi.single_zero, map_zero]
  let P : Module.End (Module.End R J) J :=
    { toFun := p
      map_add' := p.map_add
      map_smul' := fun T x => DFunLike.congr_fun (hc T).eq x }
  let : Module.Finite (Module.End R J) J := Module.Finite.of_restrictScalars_finite k _ _
  obtain ⟨r, hr⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective P
  refine ⟨r, fun j x => ?_⟩
  have he := congrFun (DFunLike.congr_fun hr (Pi.single j x)) j
  change r • (Pi.single j x j) = (Pi.single i (Pi.single j x i)) j at he
  by_cases hj : j = i
  · subst j; simpa using he
  · simpa [hj] using he

end

variable {I : Type*} [Fintype I] {k : Type u} [Field k] {G : Type v} [Group G]
    (A : I → FiniteRepresentation.{u,v,w} k G)

omit [Fintype I] in
private theorem equiv_of_modules {i j : I}
    (e : (A i).representation.asModule ≃ₗ[k[G]] (A j).representation.asModule) :
    Nonempty (FiniteRepresentation.Equiv (A i) (A j)) := by
  let ρ := (A i).representation
  let σ := (A j).representation
  let f := ρ.asModuleEquiv.symm.trans ((e.restrictScalars k).trans σ.asModuleEquiv)
  refine ⟨Representation.Equiv.mk f fun g => LinearMap.ext fun x => ?_⟩
  change σ.asModuleEquiv (e (ρ.asModuleEquiv.symm (ρ g x))) =
    σ g (σ.asModuleEquiv (e (ρ.asModuleEquiv.symm x)))
  rw [ρ.asModuleEquiv_symm_map_rho, e.map_smul, σ.asModuleEquiv_map_smul, σ.asAlgebraHom_of]

/-- Finite character separation over a field of characteristic zero. -/
theorem simple_character_sum [CharZero k]
    (hir : ∀ i, Representation.IsIrreducible (A i).representation)
    (hin : ∀ i j, FiniteRepresentation.Equiv (A i) (A j) → i = j)
    (c : I → k) (h : ∀ g, ∑ i, c i * (A i).representation.character g = 0) :
    ∀ i, c i = 0 := by
  classical
  let V := fun i => (A i).representation.asModule
  have hs : ∀ i, IsSimpleModule k[G] (V i) := fun i =>
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp (hir i)
  have ht (r : k[G]) : ∑ i, c i * LinearMap.trace k (A i) ((A i).representation.asAlgebraHom r) = 0 := by
    induction r using MonoidAlgebra.induction_on with
    | of g => simpa only [Representation.asAlgebraHom_of, Representation.character] using h g
    | add x y hx hy => simp only [map_add, mul_add, Finset.sum_add_distrib, hx, hy, add_zero]
    | smul a x hx =>
      simp only [map_smul, smul_eq_mul, mul_left_comm (c _) a, ← Finset.mul_sum, hx, mul_zero]
  intro i
  obtain ⟨r, hr⟩ := exists_coordinate_action k (R := k[G]) V
    (fun j l e => hin j l (equiv_of_modules A e).some) i
  have he (j : I) : LinearMap.trace k (A j) ((A j).representation.asAlgebraHom r) =
      if j = i then (Module.finrank k (V j) : k) else 0 := by
    have he' : Module.toModuleEnd k (V j) r = if j = i then LinearMap.id else 0 := by
      ext x
      rw [apply_ite (fun f : Module.End k (V j) => f x)]
      exact hr j x
    have ht' : LinearMap.trace k (V j) (Module.toModuleEnd k (V j) r) =
        LinearMap.trace k (A j) ((A j).representation.asAlgebraHom r) := by
      rw [← LinearMap.trace_conj' _ (A j).representation.asModuleEquiv]
      congr 1
    rw [← ht', he']
    split <;> simp
  have h0 := ht r
  simp only [he, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
  have := IsSimpleModule.nontrivial k[G] (V i)
  exact (mul_eq_zero.mp h0).resolve_right (by exact_mod_cast (Module.finrank_pos (R := k) (M := V i)).ne')

/-- Character of an integral formal sum of representations. -/
def characterSum (c : I → ℤ) (g : G) : k := ∑ i, c i • (A i).representation.character g

theorem simple_character_sum_dense [CharZero k] [TopologicalSpace k] [IsTopologicalRing k]
    [T2Space k] [TopologicalSpace G] (hc : ∀ i, ContinuousAction (A i))
    (hir : ∀ i, Representation.IsIrreducible (A i).representation)
    (hin : ∀ i j, FiniteRepresentation.Equiv (A i) (A j) → i = j)
    (c : I → ℤ) {s : Set G} (hd : Dense s) (h : ∀ g ∈ s, characterSum A c g = 0) :
    ∀ i, c i = 0 := by
  have hcont : Continuous (characterSum A c) := by
    unfold characterSum
    exact continuous_finsetSum _ fun i _ => ((hc i).continuous_character _).const_smul (c i)
  have he : characterSum A c = fun _ => 0 := hcont.ext_on hd continuous_const h
  have hall : ∀ g, ∑ i, (c i : k) * (A i).representation.character g = 0 := by
    intro g
    simpa only [characterSum, zsmul_eq_mul] using congrFun he g
  intro i
  exact_mod_cast simple_character_sum A hir hin (fun j => (c j : k)) hall i

end Langlands.Ngo.Counting
