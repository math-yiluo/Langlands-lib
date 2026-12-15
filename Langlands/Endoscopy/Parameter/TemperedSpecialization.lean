import Langlands.Endoscopy.Parameter.TemperedSpecializationStatement

namespace Langlands.Endoscopy.Parameter

universe u

variable {k : LocalKind} {W : Type u} [Group W] {N : ℕ}

open MvPolynomial

/-- Set the Arthur variables equal to the entries of the identity matrix. -/
theorem AlgebraicA.restrictHom {ψ : AHom k W N} (h : AlgebraicA ψ) :
    AlgebraicL (restrictHom ψ) := by
  let f : Bool × Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℂ :=
    fun x => if x.1 then C (entries 1 x.2) else X x.2
  intro i j
  obtain ⟨p, hp⟩ := h i j
  refine ⟨eval₂ C f p, fun d => ?_⟩
  have he : eval (entries d) ∘ f = jointEntries d 1 := by
    funext ⟨b, x⟩
    cases b <;> simp [f, jointEntries]
  rw [← eval_assoc, he]
  exact hp d 1

/-- Use only the Deligne variables in the joint polynomial. -/
theorem AlgebraicL.inflateHom {φ : LHom k W N} (h : AlgebraicL φ) :
    AlgebraicA (inflateHom φ) := by
  intro i j
  obtain ⟨p, hp⟩ := h i j
  refine ⟨rename (fun x => (false, x)) p, fun d a => ?_⟩
  rw [eval_rename]
  exact hp d

/-- Restriction and inflation identify the two notions of temperedness
at the level of representatives, with the prescribed Weil norm. -/
theorem temperedSpecialization (k : LocalKind) (W : Type u) [Group W]
    [TopologicalSpace W] [IsTopologicalGroup W] (N : ℕ) (ν : WeilNorm W) :
    TemperedSpecializationStatement k W N ν := by
  constructor
  · intro ψ ht
    obtain ⟨⟨hs, hc, ha⟩, hb⟩ := ψ.property
    refine ⟨?_, ⟨hs, hc, ha.restrictHom⟩, hb⟩
    apply MonoidHom.ext
    intro x
    let a := ν.diagonal (weilProj k W x)
    change ψ.val (x, a) = ψ.val (x, 1)
    have hx : (x, a) = (x, (1 : SL₂)) * (1, a) := by simp
    rw [hx, map_mul, ht a, mul_one]
  · intro φ ht
    obtain ⟨hs, hc, ha⟩ := φ.property
    refine ⟨⟨⟨hs, hc, ha.inflateHom⟩, ht⟩, ?_, rfl⟩
    exact fun _ => map_one φ.val

end Langlands.Endoscopy.Parameter
