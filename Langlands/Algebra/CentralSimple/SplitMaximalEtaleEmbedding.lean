import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.GroupWithZero.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Maximal split étale algebras in an endomorphism algebra -/

noncomputable section

universe u v w

open scoped BigOperators

namespace Langlands.CentralSimple

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]
  [FiniteDimensional k V] {I : Type w} [Fintype I]

private theorem exists_coordinate_basis (f : (I → k) →ₐ[k] Module.End k V)
    (hf : Function.Injective f) (hI : Fintype.card I = Module.finrank k V) :
    ∃ b : Module.Basis I k V, ∀ a i, f a (b i) = a i • b i := by
  classical
  let e (i : I) : I → k := Pi.single i 1
  have he (i : I) : f (e i) ≠ 0 := by
    intro h
    have hs : e i = 0 := hf (h.trans (map_zero f).symm)
    exact (one_ne_zero : (1 : k) ≠ 0) (by simpa [e] using congrFun hs i)
  have hv (i : I) : ∃ x : V, f (e i) x ≠ 0 := by
    by_contra! hz
    exact he i (LinearMap.ext fun x => hz x)
  choose x hx using hv
  let v (i : I) := f (e i) (x i)
  have hdiag (a : I → k) (i : I) : f a (v i) = a i • v i := by
    change (f a * f (e i)) (x i) = a i • f (e i) (x i)
    rw [← map_mul]
    have h : a * e i = a i • e i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [e]
      · simp [e, Pi.single_eq_of_ne hj]
    rw [h, map_smul, LinearMap.smul_apply]
  have hli : LinearIndependent k v := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have h := congrArg (f (e i)) hc
    have hs : ∑ j, c j • (e i j • v j) = 0 := by
      simpa only [map_sum, map_smul, hdiag, map_zero] using h
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [e, Pi.single_eq_of_ne hj])
      (by simp), show e i i = 1 from Pi.single_eq_same _ _, one_smul] at hs
    exact (smul_eq_zero.mp hs).resolve_right (hx i)
  let b := basisOfLinearIndependentOfCardEqFinrank' v hli hI
  have hb (i : I) : b i = v i :=
    congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' v hli hI) i
  exact ⟨b, fun a i => by rw [hb]; exact hdiag a i⟩

open scoped Classical in
omit [FiniteDimensional k V] in
private theorem coordinateProjection_apply
    (f : (I → k) →ₐ[k] Module.End k V) (b : Module.Basis I k V)
    (hb : ∀ a i, f a (b i) = a i • b i) (i : I) (x : V) :
    f (Pi.single i (1 : k)) x = b.repr x i • b i := by
  classical
  calc
    f (Pi.single i (1 : k)) x = ∑ j, b.repr x j • f (Pi.single i (1 : k)) (b j) := by
      simpa only [map_sum, map_smul] using congrArg (f (Pi.single i (1 : k))) (b.sum_repr x).symm
    _ = b.repr x i • b i := by
      simp only [hb]
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (by simp),
        Pi.single_eq_same, one_smul]

/-- A maximal split étale embedding in a split endomorphism algebra is
conjugate to every other such embedding and equals its own centralizer. -/
theorem splitMaximalEtaleEmbedding_conjugacy_and_selfCentralizer
    (hI : Fintype.card I = Module.finrank k V)
    (f g : (I → k) →ₐ[k] Module.End k V) (hf : Function.Injective f) (hg : Function.Injective g) :
    (∃ u : (Module.End k V)ˣ, ∀ y, g y = u * f y * ↑u⁻¹) ∧
      ∀ x, (∀ y, x * f y = f y * x) → ∃ y, f y = x := by
  classical
  obtain ⟨b, hb⟩ := exists_coordinate_basis f hf hI
  obtain ⟨c, hc⟩ := exists_coordinate_basis g hg hI
  let s := b.repr.trans c.repr.symm
  let u := LinearMap.GeneralLinearGroup.ofLinearEquiv s
  have hs (i : I) : s (b i) = c i := by simp [s]
  constructor
  · refine ⟨u, fun a => ?_⟩
    have h : g a * u.val = u.val * f a := by
      apply b.ext
      intro i
      change g a (s (b i)) = s (f a (b i))
      rw [hb, hs, hc, map_smul, hs]
    calc
      g a = (g a * u.val) * ↑u⁻¹ := by simp [mul_assoc]
      _ = u * f a * ↑u⁻¹ := congrArg (· * ↑u⁻¹) h
  · intro x hx
    refine ⟨fun i => b.repr (x (b i)) i, ?_⟩
    apply b.ext
    intro i
    rw [hb]
    have h := congrArg (fun a : Module.End k V => a (b i)) (hx (Pi.single i 1))
    change x (f (Pi.single i 1) (b i)) = f (Pi.single i 1) (x (b i)) at h
    rw [hb, Pi.single_eq_same, one_smul, coordinateProjection_apply f b hb] at h
    exact h.symm

/-- Maximal split étale embeddings in an endomorphism algebra are conjugate
and have self-centralizing images. -/
def SplitMaximalEtaleEmbeddingStatement : Prop :=
  ∀ (k : Type u) [Field k] (V : Type v) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (I : Type w) [Fintype I],
    Fintype.card I = Module.finrank k V →
    ∀ f g : (I → k) →ₐ[k] Module.End k V, Function.Injective f → Function.Injective g →
      (∃ u : (Module.End k V)ˣ, ∀ y, g y = u * f y * ↑u⁻¹) ∧
        ∀ x, (∀ y, x * f y = f y * x) → ∃ y, f y = x

theorem splitMaximalEtaleEmbedding : SplitMaximalEtaleEmbeddingStatement.{u, v, w} := by
  intro k _ V _ _ _ I _ hI f g hf hg
  exact splitMaximalEtaleEmbedding_conjugacy_and_selfCentralizer hI f g hf hg

end Langlands.CentralSimple
