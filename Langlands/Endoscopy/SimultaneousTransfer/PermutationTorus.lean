import Langlands.Endoscopy.SimultaneousTransfer.ComponentLifts
import Langlands.GroupScheme.Torus.WeilRestrictionSeparable
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange
import Langlands.GroupScheme.Torus.LatticeBaseInvariants
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

noncomputable section
open CategoryTheory AlgebraicGeometry Representation
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme LocalDuality

universe u v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

section Lattice
variable {Γ : Type u} [Group Γ] {M : Type v} [AddCommGroup M]

/-- A representation which is an equivariant direct summand of a module
with a basis permuted by the group. -/
def IsPermutationSummand (ρ : Representation ℤ Γ M) : Prop :=
  ∃ (N : Type v) (_ : AddCommGroup N) (τ : Representation ℤ Γ N)
    (I : Type v) (b : Module.Basis I ℤ N) (j : M →ₗ[ℤ] N) (p : N →ₗ[ℤ] M),
    Function.LeftInverse p j ∧ (∀ σ x, j (ρ σ x) = τ σ (j x)) ∧
      (∀ σ x, p (τ σ x) = ρ σ (p x)) ∧ ∀ σ i, ∃ k, τ σ (b i) = b k

variable {ρ : Representation ℤ Γ M}

theorem IsPermutationSummand.of_basis {I : Type v} (b : Module.Basis I ℤ M)
    (h : ∀ σ i, ∃ k, ρ σ (b i) = b k) : IsPermutationSummand ρ :=
  ⟨M, inferInstance, ρ, I, b, LinearMap.id, LinearMap.id, fun _ => rfl,
    fun _ _ => rfl, fun _ _ => rfl, h⟩

/-- Tagging a basis vector by the class of its projection gives a section
of the evaluation map from the free module on the coinvariants. -/
theorem IsPermutationSummand.torsionFree (h : IsPermutationSummand ρ) :
    Module.IsTorsionFree ℤ (Coinvariants ρ) := by
  classical
  obtain ⟨N, _, τ, I, b, j, p, hp, hj, ht, hb⟩ := h
  let q := Coinvariants.mk ρ
  let f : N →ₗ[ℤ] (Coinvariants ρ →₀ ℤ) :=
    b.constr ℤ (fun i => Finsupp.single (q (p (b i))) 1)
  have hf (σ : Γ) : f.comp (τ σ) = f := by
    apply b.ext
    intro i
    obtain ⟨k, hk⟩ := hb σ i
    rw [LinearMap.comp_apply, hk]
    simp only [f, Module.Basis.constr_basis]
    rw [← hk, ht, Coinvariants.mk_self_apply]
  have hg (σ : Γ) : (f.comp j).comp (ρ σ) = f.comp j := by
    ext x : 1
    simp only [LinearMap.comp_apply, hj]
    exact LinearMap.congr_fun (hf σ) _
  let g := Coinvariants.lift ρ (f.comp j) hg
  let l := Finsupp.linearCombination ℤ (id : Coinvariants ρ → Coinvariants ρ)
  have hl : l.comp f = q.comp p := by
    apply b.ext
    intro i
    simp [l, f]
  have hg' : Function.LeftInverse l g := by
    intro x
    obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective ρ x
    change (l.comp f) (j y) = q y
    rw [hl, LinearMap.comp_apply, hp y]
  exact Function.Injective.moduleIsTorsionFree g hg'.injective (map_smul g)

end Lattice

variable {F : Type u} [Field F] [CharZero F]
local notation "K" => AlgebraicClosure F
variable (T : CommGroupScheme (Spec (CommRingCat.of F)))
local notation "ρ" => torusAction F K T

omit [CharZero F] in
theorem permutationSummand_split (hT : IsSplitTorus T.toGrp) : IsPermutationSummand ρ := by
  have := (IsSplitTorus.free_finite_cocharacterLattice
    (A := (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (hT.baseChange (algebraBaseMap F K))).1
  apply IsPermutationSummand.of_basis (Module.Free.chooseBasis ℤ _)
  intro σ i
  refine ⟨i, ?_⟩
  have h : ∀ x, ρ σ x = x := by
    intro x
    obtain ⟨y, rfl⟩ := (hT.cocharacterLattice_baseChange_bijective (algebraBaseMap F K) T).2 x
    exact cocharacterLattice.galoisRepresentation_baseChange F K T σ y
  exact h _

open Langlands.Algebra.SeparableTensor WeilGm in
theorem permutationSummand_weilGm (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] :
    IsPermutationSummand (torusAction F K (WeilGm.commGroupScheme (CommRingCat.of F) E)) := by
  classical
  let hs : ∀ x : E, ((minpoly F x).map (algebraMap F K)).Splits := fun _ => IsAlgClosed.splits _
  let e := (separableEmbeddingCocharacterEquiv F E K hs).toIntLinearEquiv
    (modM := inferInstance) (modM₂ := inferInstance)
  apply IsPermutationSummand.of_basis ((Pi.basisFun ℤ (E →ₐ[F] K)).map e.symm)
  intro σ i
  refine ⟨embeddingPermutation F E K σ i, ?_⟩
  apply e.injective
  rw [Module.Basis.map_apply, Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
  refine (separableEmbeddingCocharacterEquiv_galoisRepresentation F E K hs σ _).trans ?_
  change embeddingPermutationRepresentation F E K σ (e (e.symm _)) = _
  rw [LinearEquiv.apply_symm_apply, Pi.basisFun_apply, Pi.basisFun_apply]
  funext k
  change (Pi.single i 1 : (E →ₐ[F] K) → ℤ) ((embeddingPermutation F E K σ).symm k) = _
  simp only [Pi.single_apply, Equiv.symm_apply_eq]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem torusH1_subsingleton (hT : IsTorus T.toGrp)
    (h : Module.IsTorsionFree ℤ (Coinvariants ρ)) : Subsingleton (TorusH1 F K T) := by
  obtain ⟨d, _⟩ := (torusDuality F K T hT).1.2.2.1.exists
  have hz : ∀ x : TorusClasses F K T, x = 1 := by
    intro x
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    exact (Submodule.isTorsionFree_iff_torsion_eq_bot.mp h).le x.toAdd.property
  exact ⟨fun x y => d.injective ((hz _).trans (hz _).symm)⟩

/-- The component tests are absent exactly for tori with trivial first cohomology. -/
theorem dualTests_empty_iff (hT : IsTorus T.toGrp) :
    dualTests T hT = ∅ ↔ Subsingleton (TorusH1 F K T) := by
  let : Module.Finite ℤ (cocharacterLattice
      ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)) :=
    (IsSplitTorus.free_finite_cocharacterLattice
    (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure T hT)).2
  obtain ⟨e, _⟩ := (torusDuality F K T hT).1.2.2.2.exists
  constructor
  · intro he
    have ht (c : LocalDuality.Components ρ) : c = 1 := by
      apply Subgroup.mem_bot.mp
      apply component_mem_of_primaryLifts ρ
      intro s hs
      exact (Set.notMem_empty s (he ▸ (show s ∈ dualTests T hT from hs))).elim
    have := (torusDuality F K T hT).1.1
    have : NeZero (Monoid.exponent (TorusH1 F K T)) :=
      ⟨Monoid.exponent_ne_zero_of_finite⟩
    have hz (a : TorusH1 F K T) : a = 1 := by
      by_contra ha
      obtain ⟨ψ, hψ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity
        (TorusH1 F K T) ℂ ha
      obtain ⟨c, rfl⟩ := e.surjective ψ
      rw [ht c, map_one] at hψ
      exact hψ rfl
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩
  · intro h
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro s hs
    obtain ⟨hp, ho⟩ := dualTests_order T hT hs
    have hc : component ρ s = 1 := by
      apply e.injective
      apply MonoidHom.ext
      intro x
      rw [h.elim x 1, map_one, map_one]
    exact hp.ne_one (ho.symm.trans (orderOf_eq_one_iff.mpr hc))

theorem dualTests_empty_of_permutation (hT : IsTorus T.toGrp)
    (h : IsPermutationSummand ρ) : dualTests T hT = ∅ :=
  (dualTests_empty_iff T hT).mpr (torusH1_subsingleton T hT h.torsionFree)

end Langlands.Endoscopy.SimultaneousTransfer
