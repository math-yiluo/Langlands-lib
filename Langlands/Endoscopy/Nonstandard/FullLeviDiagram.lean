import Langlands.Endoscopy.Weighted.PairedLocalMass
import Langlands.Endoscopy.Weighted.PairedLocalMeasures

/-! # The induced diagram of the full Levi subset -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.FullLevi

open Nonstandard RootInduction CentralProjection

universe a b c

variable {D : BasedDatum.{a,b,c}} {Γ : Type*} [Group Γ] {σ : Γ →* D.datum.Aut}

/-- The identity identification of a based root datum with itself, as a
restriction of parameters from a Levi subset to the same Levi subset. -/
def identityRestriction (σ : Γ →* D.datum.Aut) (S : Set D.I) : ParameterRestriction σ σ S S where
  e := LinearEquiv.refl ℤ D.X
  root i := ⟨i, rfl⟩
  forward w hw := ⟨w, hw, fun _ => rfl⟩
  backward v hv := ⟨v, hv, fun _ => rfl⟩
  action _ := ⟨1, (leviWeyl D S).one_mem, fun _ => rfl⟩

omit [Group Γ] in
/-- Every node above the full root set is the full root set. -/
theorem node_univ (R : Node (Set.univ : Set D.I)) : R.val = Set.univ :=
  Set.eq_univ_of_univ_subset R.property

omit [Group Γ] in
instance : Subsingleton (Node (Set.univ : Set D.I)) :=
  ⟨fun R R' => Subtype.ext ((node_univ R).trans (node_univ R').symm)⟩

/-- At the full root set every node carries the original datum, with the
identity restriction. -/
def fullDatum (h : IsLevi D σ Set.univ) (R : Node (Set.univ : Set D.I)) : InducedDatum σ R where
  H := D
  η := σ
  T := Set.univ
  restrict := identityRestriction σ Set.univ
  index :=
    { toFun := fun i => ⟨i, by rw [node_univ R]; trivial⟩
      invFun := fun j => j.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  root _ := rfl
  pairing _ _ := rfl
  action _ _ := rfl
  roots _ := Iff.rfl
  levi := h

/-- The induced diagram of the trivial induction at the full root set. -/
def fullDiagram (h : IsLevi D σ Set.univ) : InducedDiagram (trivial h) :=
  fun i => fullDatum h i.val

/-- The full row has no proper induced parameters. -/
instance isEmpty_proper (h : IsLevi D σ Set.univ) :
    IsEmpty ((trivial h).tower.proper (full h)) := by
  refine ⟨fun s => ?_⟩
  have hd := (trivial h).tower.decrease (full h) s
  have he : (trivial h).tower.child (full h) s = full h :=
    Subtype.ext (Subsingleton.elim _ _)
  rw [he] at hd
  exact lt_irrefl _ hd

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

/-- At the full Levi subset the positive stable value is the positive value of
the single row. -/
theorem positiveStable_eq_row (h : IsLevi D σ Set.univ) (L : StableLieFamily h π e)
    (p : RegularParameter π σ Set.univ) :
    L.positiveStable p = L.positiveRow p (full h) :=
  (trivial h).tower.stable_leaf _ _

/-- The identity restriction does not change a parameter. -/
theorem identityRestriction_map (p : RegularParameter π σ Set.univ) :
    (identityRestriction σ Set.univ).map p = p := by
  obtain ⟨X, hX⟩ := toralOrbit_surjective Set.univ p.val
  exact Subtype.ext (((identityRestriction σ Set.univ).map_rep hX).symm.trans hX)

end Langlands.Endoscopy.Weighted.FullLevi
