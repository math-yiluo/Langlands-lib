import Langlands.Stabilization.Descent.DescentIdentity

/-! # Proof of the singleton identity fibre and its contribution -/

namespace Langlands.Stabilization.Descent

open Global StableParameters GeometricCoefficients DescentIdentity
open scoped Classical

namespace DescentIdentity

variable {F : Type} [Field F] {C D : Coordinates F}

private lemma full (x : Origin C) : C.central x.p.mu = ⊤ := by
  rw [← x.torus, C.generated]
  simpa [x.ordinary] using x.generate

private lemma equal_at_origin (x : Origin C) (p : Pair C) (h : p.mu = x.p.mu) :
    p.classOf = x.p.classOf := by
  apply Quot.sound
  refine ⟨1, by simpa using h, fun σ => ?_⟩
  refine ⟨x.p.omega σ * (p.omega σ)⁻¹, by rw [full x]; trivial, ?_⟩
  simp

/-- The predicate of having the distinguished torus coordinate descends
through the relation defining `Stab`. -/
private def atOrigin (x : Origin C) : Stab C → Prop :=
  Quot.lift (fun p : Pair C => p.mu = x.p.mu) (by
    rintro p q ⟨w, hw, _⟩
    apply propext
    constructor
    · intro he
      rw [← hw, he, x.fixed]
    · intro he
      exact (C.act w).injective (hw.trans (he.trans (x.fixed w).symm)))

private lemma singleton (x : Origin C) (y : Origin D) (f : Change C D)
    (he : f.IsEndoscopic) (hf : f.torus x.p.mu = y.p.mu) :
    {z | f.onStab z = y.p.classOf} = {x.p.classOf} := by
  ext z
  constructor
  · refine Quot.inductionOn z ?_
    intro p hp
    change (f.onPair p).classOf = y.p.classOf at hp
    have hy : atOrigin y (f.onPair p).classOf := hp.symm ▸ (show atOrigin y y.p.classOf from rfl)
    exact equal_at_origin x p (he.2.1 ((show f.torus p.mu = y.p.mu from hy).trans hf.symm))
  · rintro (rfl : z = x.p.classOf)
    exact equal_at_origin y (f.onPair x.p) hf

end DescentIdentity

theorem descentIdentity : DescentIdentityStatement := by
  intro F _ _
  refine ⟨fun _ _ x y f he hf => ⟨full x, full y, singleton x y f he hf⟩, ?_⟩
  intro V E
  have hx := fun j => singleton (E.lower j).toOrigin E.source.toOrigin (E.params.norm E.i j)
    (E.params.endoscopic E.i j) (E.preserves j)
  refine ⟨hx, ?_⟩
  rw [Expansion.endoscopic, System.Parameters.AE, Fintype.sum_sum_type]
  simp only [Pi.add_apply, System.Parameters.transferred]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [System.Parameters.term, hx j]
    erw [finsum_mem_singleton (f := E.params.SA (E.system.child E.i j))]
    rfl
  · by_cases h : E.input.X.QuasiSplitInner
    · let a : {_x : Unit // E.input.X.QuasiSplitInner} := ⟨(), h⟩
      rw [dite_eq_left h, Fintype.sum_subsingleton _ a]
      simp [Expansion.coefficient, Expansion.transfer]
    · let : IsEmpty {_x : Unit // E.input.X.QuasiSplitInner} := ⟨fun a => h a.property⟩
      rw [dite_eq_right h, Fintype.sum_empty]
      rfl

end Langlands.Stabilization.Descent
