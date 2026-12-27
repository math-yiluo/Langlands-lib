import Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit

/-! Exact interpolation in finite dimensional subspaces of irreducible models. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 1200000

open scoped Classical
open Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit

universe u v
variable {G : Type u} [Group G] [TopologicalSpace G]
    {X T : Type*} [AddCommGroup T] [Module ℂ T]
    (r : X → UnitaryClass.{u,v} G)
    (V : ∀ a, Submodule ℂ (Space r a)) [∀ a, FiniteDimensional ℂ (V a)]
    (R : ∀ a, T →ₗ[ℂ] Module.End ℂ (V a))

/-- On a finite set of labels, each group element acts after compression
like a common test. The test can depend on the set. -/
def Translates (s : Finset X) : Prop :=
  ∀ g : G, ∃ f : T, ∀ a ∈ s, ∀ x : V a,
    R a f x = (V a).orthogonalProjectionOnto (action (r a).model g x.val)

private def extend (a : X) (A : Module.End ℂ (V a)) : Space r a →L[ℂ] Space r a :=
  (V a).subtypeL.comp ((LinearMap.toContinuousLinearMap A).comp (V a).orthogonalProjectionOnto)

private theorem extend_apply (a : X) (A : Module.End ℂ (V a)) (x : V a) :
    (V a).orthogonalProjectionOnto (extend r V a A x.val) = A x := by
  simp [extend, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

variable {r V R} {s : Finset X}

namespace Translates

theorem interpolate (H : Translates r V R s) (hr : Function.Injective r)
    (A : ∀ a, Module.End ℂ (V a)) : ∃ f : T, ∀ a ∈ s, R a f = A a := by
  let ι := Σ a : ↥s, Fin (Module.finrank ℂ (V a.val))
  let l (i : ι) := i.1.val
  let b (a : X) := Module.finBasis ℂ (V a)
  let v (i : ι) : V (l i) := b (l i) i.2
  let x : Tuple r l := WithLp.toLp 2 (fun i => (v i).val)
  let q : Tuple r l →L[ℂ] (∀ i : ι, V (l i)) := ContinuousLinearMap.pi fun i =>
    (V (l i)).orthogonalProjectionOnto.comp (PiLp.proj 2 (fun j => Space r (l j)) i)
  let test : T →ₗ[ℂ] (∀ i : ι, V (l i)) := LinearMap.pi fun i =>
    (LinearMap.applyₗ (v i)).comp (R (l i))
  have ho (g : G) : q (joint r l g x) ∈ LinearMap.range test := by
    obtain ⟨f,hf⟩ := H g
    exact ⟨f, funext fun i => hf (l i) i.1.property (v i)⟩
  obtain ⟨f,hf⟩ := observe r l hr x (fun a => extend r V a (A a)) q (LinearMap.range test) ho
  refine ⟨f, fun a ha => (b a).ext fun j => ?_⟩
  let i : ι := ⟨⟨a,ha⟩,j⟩
  exact (congrFun hf i).trans (extend_apply r V a (A a) (b a j))

theorem full {a : X} (H : Translates r V R {a}) (hr : Function.Injective r) :
    Function.Surjective (R a) := by
  intro B
  obtain ⟨f,hf⟩ := H.interpolate hr (Pi.single a B)
  exact ⟨f, (hf a (Finset.mem_singleton_self a)).trans (Pi.single_eq_same _ _)⟩

theorem distinct {a b : X} (H : Translates r V R {a,b}) (hr : Function.Injective r)
    (ha : 0 < Module.finrank ℂ (V a)) (he : LinearMap.ker (R a) = LinearMap.ker (R b)) :
    a = b := by
  by_contra h
  obtain ⟨f,hf⟩ := H.interpolate hr (Pi.single a (1 : Module.End ℂ (V a)))
  have hfa : R a f = 1 := by simpa using hf a (by simp)
  have hfb : R b f = 0 := (hf b (by simp)).trans (Pi.single_eq_of_ne (Ne.symm h) _)
  have hz : f ∈ LinearMap.ker (R a) := by rw [he, LinearMap.mem_ker, hfb]
  have : Nontrivial (V a) := Module.nontrivial_of_finrank_pos ha
  exact one_ne_zero (hfa.symm.trans (LinearMap.mem_ker.mp hz))

end Translates
end Langlands.Stabilization.Ordinary.Spectral.UnitaryOrbit
