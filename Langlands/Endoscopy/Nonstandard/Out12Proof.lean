import Langlands.Endoscopy.Nonstandard.PairedRootData
import Mathlib.RingTheory.Flat.Basic

/-! # Faithfulness of simultaneous automorphisms on rational characters -/

namespace Langlands.Endoscopy.Nonstandard.Isogeny

private theorem image_preserved {X Y : Type*} {s : Set X} {u : X → X} {v : Y → Y}
    (f : X → Y) (comm : ∀ x, v (f x) = f (u x)) (hs : u '' s = s) :
    v '' (f '' s) = f '' s := by
  calc
    _ = f '' (u '' s) := by simp only [Set.image_image, comm]
    _ = _ := by rw [hs]

private theorem lattice_preserved {D : BasedDatum} (a : D.datum.Aut) :
    a.weightEquiv.baseChange ℤ ℚ _ _ '' Set.range (ratMap D.X) = Set.range (ratMap D.X) := by
  rw [← Set.image_univ]
  exact image_preserved (ratMap D.X) (fun _ => rfl)
    (Set.image_univ_of_surjective a.weightEquiv.surjective)

private theorem roots_preserved {D : BasedDatum} (a : D.datum.Aut) {s : Set D.I}
    (hs : a.indexEquiv '' s = s) :
    a.weightEquiv.baseChange ℤ ℚ _ _ '' D.roots s = D.roots s := by
  refine image_preserved (ratMap D.X ∘ D.datum.root) (fun i => ?_) hs
  exact congrArg (ratMap D.X) (a.toHom.root_weightMap_apply D.datum D.datum i)

private theorem eq_of_rational_weight {D : BasedDatum} {a b : D.datum.Aut}
    (h : a.weightEquiv.baseChange ℤ ℚ _ _ = b.weightEquiv.baseChange ℤ ℚ _ _) : a = b := by
  apply RootPairing.Equiv.weightHom_injective D.datum
  apply LinearEquiv.ext
  intro x
  apply Module.Flat.tensorProduct_mk_injective ℤ D.X ℚ
  exact DFunLike.congr_fun h (ratMap D.X x)

/-- The first rational character action of a compatible pair belongs to `out12`
and determines both integral automorphisms. -/
theorem out12_faithful (A B : BasedDatum) (ψ : Isogeny A B) : Out12Statement A B ψ := by
  intro a b h
  obtain ⟨ha, hb, comm, _⟩ := h
  constructor
  · exact ⟨lattice_preserved a,
      roots_preserved a (Set.image_univ_of_surjective a.indexEquiv.surjective),
      roots_preserved a ha,
      image_preserved ψ.pull comm (lattice_preserved b),
      image_preserved ψ.pull comm
        (roots_preserved b (Set.image_univ_of_surjective b.indexEquiv.surjective)),
      image_preserved ψ.pull comm (roots_preserved b hb)⟩
  · intro a' b' h' heq
    refine ⟨eq_of_rational_weight heq, eq_of_rational_weight ?_⟩
    apply LinearEquiv.ext
    intro x
    apply ψ.pull.injective
    rw [← h'.2.2.1 x, heq, comm]

end Langlands.Endoscopy.Nonstandard.Isogeny
