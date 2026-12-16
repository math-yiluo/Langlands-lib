import Langlands.Endoscopy.Nonstandard.DualCenterCoefficient

/-! # Orbit coordinates on the fixed dual Levi center -/

namespace Langlands.Endoscopy.Nonstandard.DualCenterData

/-- Each omitted orbit contributes one free coordinate, read at any of its labels. -/
theorem orbitCoordinates {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) : OrbitCoordinatesStatement D := by
  classical
  choose rep hrep using D.onto
  let read (z : D.fixedCenter) (u : ↥(D.leviᶜ)) := z.val (rep u.val)
  have read_apply (z : D.fixedCenter) (i : I) (h : D.orbit i ∉ D.levi) :
      read z ⟨D.orbit i, h⟩ = z.val i := by
    obtain ⟨γ, hγ⟩ := (D.same i (rep (D.orbit i))).mp (hrep _).symm
    change z.val (rep (D.orbit i)) = z.val i
    rw [← hγ]
    exact z.property.1 γ i
  let fill (t : ↥(D.leviᶜ) → ℂˣ) (u : Ω) := if h : u ∈ D.levi then 1 else t ⟨u, h⟩
  let extend (t : ↥(D.leviᶜ) → ℂˣ) : D.fixedCenter :=
    ⟨fun i => fill t (D.orbit i),
      fun γ i => congrArg (fill t) ((D.same i (D.act γ i)).mpr ⟨γ, rfl⟩).symm,
      fun i h => dite_eq_left h⟩
  refine ⟨{ toFun := read
            invFun := extend
            left_inv := ?_
            right_inv := ?_
            map_mul' := fun _ _ => rfl }, read_apply⟩
  · intro z
    apply Subtype.ext
    funext i
    change fill (read z) (D.orbit i) = z.val i
    unfold fill
    split
    next h => exact (z.property.2 i h).symm
    next h => exact read_apply z i h
  · intro t
    funext u
    change fill t (D.orbit (rep u.val)) = t u
    rw [hrep]
    exact dite_eq_right u.property

end Langlands.Endoscopy.Nonstandard.DualCenterData
