import Langlands.Representation.RealReductive.VoganLieAcyclic

/-! # Flags from triangular bracket coordinates -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
universe u i
variable {L : Type u} [LieRing L] [LieAlgebra ℂ L] {J : Type i}
  {A B E : LieSubalgebra ℂ L} {l m : List (Module.Dual ℂ L)}

/-- Concatenation keeps the order of the quotient characters. -/
theorem Flag.trans (f : Flag A B l) (g : Flag B E m) : Flag A E (l ++ m) := by
  induction f with
  | nil => exact g
  | cons D _ ih => exact Flag.cons D (ih g)

/-- Coordinates to remove in weakly decreasing order of height. In the bracket
formula for a given coordinate the only possible error terms involve inputs
with nonzero coordinates of strictly greater height. -/
structure TriangularCoordinates (E : LieSubalgebra ℂ L) (s : List J) (h : J → ℝ)
    (y : J → L) (d α : J → Module.Dual ℂ L) : Prop where
  distinct : s.Nodup
  ordered : s.Pairwise fun a b => h b ≤ h a
  mem : ∀ i ∈ s, y i ∈ E
  self : ∀ i ∈ s, d i (y i) = 1
  other : ∀ i ∈ s, ∀ k ∈ s, k ≠ i → d k (y i) = 0
  vanish : ∀ i ∈ s, α i (y i) = 0
  character : ∀ i ∈ s, ∀ x ∈ E, ∀ z ∈ E, α i ⁅x,z⁆ = 0
  bracket : ∀ i ∈ s, ∀ x ∈ E, ∀ z ∈ E,
    (∀ k ∈ s, h i < h k → d k x = 0 ∧ d k z = 0) →
      d i ⁅x,z⁆ = α i x * d i z - α i z * d i x

variable {s : List J} {h : J → ℝ} {y : J → L} {d α : J → Module.Dual ℂ L}

/-- Starting from the joint kernel, adjoin the lines in reverse removal order. -/
theorem TriangularCoordinates.flag (T : TriangularCoordinates E s h y d α) :
    ∃ A : LieSubalgebra ℂ L, (∀ x, x ∈ A ↔ x ∈ E ∧ ∀ i ∈ s, d i x = 0) ∧
      Flag A E (s.reverse.map α) := by
  induction s generalizing E with
  | nil => exact ⟨E,by simp,Flag.nil E⟩
  | cons i s ih =>
    have hi := List.mem_cons_self (a := i) (l := s)
    have hs : ∀ k ∈ s, k ∈ i :: s := fun _ hk => List.mem_cons_of_mem i hk
    obtain ⟨hni,hnd⟩ := List.nodup_cons.mp T.distinct
    obtain ⟨hmax,hord⟩ := List.pairwise_cons.mp T.ordered
    have hb (x : L) (hx : x ∈ E) (z : L) (hz : z ∈ E) :
        d i ⁅x,z⁆ = α i x * d i z - α i z * d i x := by
      apply T.bracket i hi x hx z hz
      intro k hk hk'
      rcases List.mem_cons.mp hk with rfl | hk
      · exact (lt_irrefl _ hk').elim
      · exact (not_lt_of_ge (hmax k hk) hk').elim
    let B : LieSubalgebra ℂ L :=
      { toSubmodule := E.toSubmodule ⊓ LinearMap.ker (d i)
        lie_mem' := by
          intro x z hx hz
          refine ⟨E.lie_mem hx.1 hz.1,?_⟩
          change d i ⁅x,z⁆ = 0
          rw [hb x hx.1 z hz.1,show d i z = 0 from hz.2,show d i x = 0 from hx.2]
          simp }
    have hB (x : L) : x ∈ B ↔ x ∈ E ∧ d i x = 0 := Iff.rfl
    let D : VoganLieStep B E :=
      ⟨fun _ hx => hx.1,y i,T.mem i hi,d i,T.self i hi,
       fun x hx => (hB x).trans (and_iff_right hx),α i,T.vanish i hi,hb,T.character i hi⟩
    have T' : TriangularCoordinates B s h y d α := by
      refine ⟨hnd,hord,?_,fun k hk => T.self k (hs k hk),
        fun k hk a ha => T.other k (hs k hk) a (hs a ha),
        fun k hk => T.vanish k (hs k hk),
        fun k hk x hx z hz => T.character k (hs k hk) x hx.1 z hz.1,?_⟩
      · intro k hk
        exact ⟨T.mem k (hs k hk),T.other k (hs k hk) i hi (fun he => hni (he.symm ▸ hk))⟩
      · intro k hk x hx z hz hd
        apply T.bracket k (hs k hk) x hx.1 z hz.1
        intro a ha ha'
        rcases List.mem_cons.mp ha with rfl | ha
        · exact ⟨hx.2,hz.2⟩
        · exact hd a ha ha'
    obtain ⟨A,hA,f⟩ := ih T'
    refine ⟨A,?_,?_⟩
    · intro x
      simp only [hA,hB,List.forall_mem_cons,and_assoc]
    · rw [List.reverse_cons,List.map_append]
      exact f.trans (Flag.cons D (Flag.nil E))

end Langlands.RealReductive.VoganLieResolution
