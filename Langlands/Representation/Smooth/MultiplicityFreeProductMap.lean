import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Projection
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.RingTheory.Length

/-! # Maps into finite products of inequivalent irreducible representations -/

noncomputable section

open scoped MonoidAlgebra

namespace Langlands

universe uR uI uV uW uG

private theorem surjective_pi_of_inequivalent_simple
    {R : Type uR} [Ring R] {ι : Type uI} [Fintype ι]
    {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    [∀ i, IsSimpleModule R (V i)] {W : Type uW} [AddCommGroup W] [Module R W]
    (hne : ∀ i j, i ≠ j → IsEmpty (V i ≃ₗ[R] V j))
    (f : ∀ i, W →ₗ[R] V i) (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (LinearMap.pi f) := by
  classical
  let range := LinearMap.range (LinearMap.pi f)
  obtain ⟨S, hS⟩ := exists_isCompl range
  let p := S.projection range hS.symm
  have hblock (i j : ι) (hij : i ≠ j) (v : V i) : p (Pi.single i v) j = 0 := by
    let F : V i →ₗ[R] V j := (LinearMap.proj j).comp (p.comp (LinearMap.single R V i))
    have hF : F = 0 := F.bijective_or_eq_zero.resolve_left
      (fun h => (hne i j hij).false (LinearEquiv.ofBijective F h))
    exact DFunLike.congr_fun hF v
  have hdiag (x : ∀ i, V i) (i : ι) : p x i = p (Pi.single i (x i)) i := by
    calc
      p x i = ∑ j, p (Pi.single j (x j)) i := by
        let q : (∀ j, V j) →ₗ[R] V i := (LinearMap.proj i).comp p
        change q x = ∑ j, q (Pi.single j (x j))
        rw [← map_sum q, LinearMap.sum_single_apply V x]
      _ = p (Pi.single i (x i)) i :=
        Finset.sum_eq_single i (fun j _ hji => hblock j i hji (x j))
          (fun hi => False.elim (hi (Finset.mem_univ i)))
  intro x
  have hp : p x = 0 := by
    funext i
    obtain ⟨w, hw⟩ := hf i (x i)
    have hzero : p (LinearMap.pi f w) = 0 :=
      (Submodule.projection_apply_eq_zero_iff hS.symm).mpr (LinearMap.mem_range_self _ w)
    calc
      p x i = p (Pi.single i (x i)) i := hdiag x i
      _ = p (Pi.single i (LinearMap.pi f w i)) i := congrArg (fun y => p (Pi.single i y) i) hw.symm
      _ = p (LinearMap.pi f w) i := (hdiag _ i).symm
      _ = 0 := congrFun hzero i
  exact (Submodule.projection_apply_eq_zero_iff hS.symm).mp hp

variable {G : Type uG} [Monoid G] {ι : Type uI} [Fintype ι]
  {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (σ : Representation ℂ G W) (ρ : ∀ i, Representation ℂ G (V i))

/-- Nonzero coordinate intertwiners into a finite family of inequivalent irreducibles give
a surjection to their product. An upper bound of one composition factor per index makes
the map bijective. -/
def MultiplicityFreeProductMapStatement : Prop :=
  (∀ i, (ρ i).IsIrreducible) →
  (∀ i j, i ≠ j → IsEmpty ((ρ i).Equiv (ρ j))) →
  ∀ (f : ∀ i, σ.IntertwiningMap (ρ i)), (∀ i, f i ≠ 0) →
    Function.Surjective (fun w i => f i w) ∧
      (Module.length ℂ[G] σ.asModule ≤ Fintype.card ι →
        Function.Bijective (fun w i => f i w))

/-- Over the monoid algebra the target is semisimple, and any projection to a complement
of the image has zero off-diagonal blocks. Additivity of length then detects the kernel. -/
theorem multiplicityFreeProductMap : MultiplicityFreeProductMapStatement σ ρ := by
  intro hirr hne f hf
  let (i : ι) : (ρ i).IsIrreducible := hirr i
  let f₀ (i : ι) := Representation.IntertwiningMap.equivLinearMapAsModule σ (ρ i) (f i)
  have hne₀ (i j : ι) (hij : i ≠ j) : IsEmpty ((ρ i).asModule ≃ₗ[ℂ[G]] (ρ j).asModule) := by
    refine ⟨fun e => ?_⟩
    let F := (Representation.IntertwiningMap.equivLinearMapAsModule (ρ i) (ρ j)).symm
      e.toLinearMap
    exact (hne i j hij).false (F.ofBijective e.bijective)
  have hf₀ (i : ι) : Function.Surjective (f₀ i) :=
    (Representation.IsIrreducible.surjective_or_eq_zero (f i)).resolve_right (hf i)
  let F := LinearMap.pi f₀
  have hF : Function.Surjective F := surjective_pi_of_inequivalent_simple hne₀ f₀ hf₀
  refine ⟨hF, fun hlen => ⟨?_, hF⟩⟩
  have htarget : Module.length ℂ[G] (∀ i, (ρ i).asModule) = Fintype.card ι := by
    rw [Module.length_pi_of_fintype]
    simp [Module.length_eq_one]
  have hadd := Module.length_eq_add_of_exact F.ker.subtype F
    (Submodule.injective_subtype _) hF (LinearMap.exact_subtype_ker_map F)
  have hker : Module.length ℂ[G] F.ker = 0 := by
    apply nonpos_iff_eq_zero.mp
    apply (ENat.add_le_add_iff_right (by simp : (Fintype.card ι : ℕ∞) ≠ ⊤)).mp
    rw [zero_add, ← htarget, ← hadd]
    exact hlen.trans_eq htarget.symm
  have hsub : Subsingleton F.ker := Module.length_eq_zero_iff.mp hker
  change Function.Injective F
  exact (injective_iff_map_eq_zero F).mpr fun x hx =>
    congrArg Subtype.val (hsub.elim (⟨x, hx⟩ : F.ker) 0)

end Langlands
