import Langlands.Stabilization.Geometric.StableLeviTests

/-! # Composition of changes of stable Levi labels -/

noncomputable section

open Langlands.Global
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.StableLeviLabel

variable {F : Type u} [Field F] [NumberField F] {S : Finset (Place F)}
    {D E J : StableLeviLabel.{u,v,w,r} F S}

namespace TestChange

/-- The normalization factors of two successive test changes multiply. -/
def trans (T : D.TestChange E) (U : E.TestChange J) : D.TestChange J where
  matchTest f h k := ∃ g a b, T.matchTest f g a ∧ U.matchTest g h b ∧ k = b * a
  total h := by
    obtain ⟨g, b, hb⟩ := U.total h
    obtain ⟨f, a, ha⟩ := T.total g
    exact ⟨f, b * a, g, a, b, ha, hb, rfl⟩
  ordinary := T.ordinary.trans U.ordinary
  extended := T.extended.trans U.extended
  selected := by rw [Equiv.trans_apply, T.selected, U.selected]
  orbital f h k hk i := by
    obtain ⟨g, a, b, ha, hb, rfl⟩ := hk
    rw [mul_assoc, T.orbital f g a ha, U.orbital g h b hb]
    rfl
  endoscopic f h k hk i := by
    obtain ⟨g, a, b, ha, hb, rfl⟩ := hk
    rw [mul_assoc, T.endoscopic f g a ha, U.endoscopic g h b hb]
    rfl
  elliptic f h k hk := by
    obtain ⟨g, a, b, ha, hb, rfl⟩ := hk
    rw [mul_assoc, T.elliptic f g a ha, U.elliptic g h b hb]

def Auxiliaries.trans {T : D.TestChange E} {U : E.TestChange J}
    (P : T.Auxiliaries) (Q : U.Auxiliaries) : (T.trans U).Auxiliaries where
  index := P.index.trans Q.index
  image a j := (P.image a j).trans (Q.image (P.index a) (T.extended j))
  elliptic a := (P.elliptic a).trans (Q.elliptic (P.index a))
  admissible a := (P.admissible a).trans (Q.admissible (P.index a))
  weight a := (P.weight a).trans (Q.weight (P.index a))

/-- A reverse change uses only scale-one matches, provided they cover
the original source. -/
def reverse (T : D.TestChange E) (h : ∀ f, ∃ g, T.matchTest f g 1) : E.TestChange D where
  matchTest g f k := T.matchTest f g 1 ∧ k = 1
  total f := ⟨(h f).choose, 1, (h f).choose_spec, rfl⟩
  ordinary := T.ordinary.symm
  extended := T.extended.symm
  selected := T.extended.symm_apply_eq.mpr T.selected.symm
  orbital g f k hk i := by
    obtain ⟨hf, rfl⟩ := hk
    simpa using (T.orbital f g 1 hf (T.ordinary.symm i)).symm
  endoscopic g f k hk i := by
    obtain ⟨hf, rfl⟩ := hk
    simpa using (T.endoscopic f g 1 hf (T.extended.symm i)).symm
  elliptic g f k hk := by
    obtain ⟨hf, rfl⟩ := hk
    simpa using (T.elliptic f g 1 hf).symm

def Auxiliaries.reverse {T : D.TestChange E} (P : T.Auxiliaries)
    (h : ∀ f, ∃ g, T.matchTest f g 1) : (T.reverse h).Auxiliaries where
  index := P.index.symm
  image a j := by
    have hj := P.image (P.index.symm a) (T.extended.symm j)
    rw [P.index.apply_symm_apply, T.extended.apply_symm_apply] at hj
    exact hj.symm
  elliptic a := by simpa using (P.elliptic (P.index.symm a)).symm
  admissible a := by
    have ha := P.admissible (P.index.symm a)
    rw [P.index.apply_symm_apply] at ha
    exact ha.symm
  weight a := by simpa using (P.weight (P.index.symm a)).symm

end TestChange

variable {M : CoefficientSystem.{u,v,w,r} F} {R : M.Resolved}

/-- Concatenating comparisons in one resolved system uses the same
lower families at the intermediate label. -/
theorem Related.trans (h : Related R D E) (k : Related R E J) : Related R D J := by
  induction h generalizing J with
  | same => exact k
  | @paired D E hd he T P children ih =>
    cases k with
    | same => exact .paired hd he T P children
    | paired _ hj U Q next =>
      refine .paired hd hj (T.trans U) (P.trans Q) ?_
      intro x hx
      exact ih x hx (next (P.fibre x) ((P.relevant x).mp hx))

/-- Reversing a change with a common family of proper labels requires
no new induction on lower coefficient comparisons. -/
theorem related_reverse (hd : D.B ∈ R.cases) (he : E.B ∈ R.cases)
    (T : D.TestChange E) (P : T.Auxiliaries)
    (h : ∀ f, ∃ g, T.matchTest f g 1)
    (children : ∀ x (hx : D.Relevant x),
      D.child (R.lowerFamilies hd) x hx =
        E.child (R.lowerFamilies he) (P.fibre x) ((P.relevant x).mp hx)) :
    Related R E D := by
  refine .paired he hd (T.reverse h) (P.reverse h) ?_
  intro y hy
  have hxy : (P.reverse h).fibre y = P.fibre.symm y := rfl
  have hx := ((P.reverse h).relevant y).mp hy
  have h' : P.fibre ((P.reverse h).fibre y) = y := by rw [hxy, Equiv.apply_symm_apply]
  have heq := children _ hx
  have hc : E.child (R.lowerFamilies he) (P.fibre ((P.reverse h).fibre y))
      ((P.relevant _).mp hx) = E.child (R.lowerFamilies he) y hy := by
    congr 1
  rw [heq.trans hc]
  exact .same (R.auxiliary_mem he y.val.1.1)

end Langlands.Stabilization.Geometric.StableLeviLabel
