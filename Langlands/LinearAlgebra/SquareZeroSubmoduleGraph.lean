import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Ideal.Operations

/-! # Graphs of summands over a square-zero ideal -/

noncomputable section

open scoped Pointwise

namespace Langlands.LinearAlgebra.SquareZeroSubmoduleGraph

variable {R P Q : Type*} [CommRing R]
  [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
  (I : Ideal R)

/-- Complemented submodules whose reduction is the first factor. -/
abbrev Lifts := {M : Submodule R (P × Q) // IsComplemented M ∧
  M ⊔ I • ⊤ = (0 : P →ₗ[R] Q).graph ⊔ I • ⊤}

private theorem smul_top_le_of_range {X Y : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (f : X →ₗ[R] Y) {N : Submodule R Y}
    (hf : LinearMap.range f ≤ N) : (I • (⊤ : Submodule R X)).map f ≤ I • N := by
  rw [Submodule.map_smul'', Submodule.map_top]
  exact Submodule.smul_le.mpr fun _ hr _ hx => Submodule.smul_mem_smul hr (hf hx)

private theorem snd_mem_ideal (M : Lifts (P := P) (Q := Q) I) (x : M.1) :
    x.1.2 ∈ I • (⊤ : Submodule R Q) := by
  have hxM : x.1 ∈ M.1 ⊔ I • ⊤ := Submodule.mem_sup_left x.2
  have hx : x.1 ∈ (0 : P →ₗ[R] Q).graph ⊔ I • ⊤ :=
    (congrArg (fun N : Submodule R (P × Q) => x.1 ∈ N) M.2.2).mp hxM
  obtain ⟨y, hy, z, hz, h⟩ := Submodule.mem_sup.mp hx
  have hy0 : y.2 = 0 := by simpa only [LinearMap.mem_graph_iff, LinearMap.zero_apply] using hy
  have hz' : z.2 ∈ I • (⊤ : Submodule R Q) :=
    smul_top_le_of_range I (LinearMap.snd R P Q) le_top (Submodule.mem_map_of_mem hz)
  have he : x.1.2 = z.2 := by
    simpa only [Prod.snd_add, hy0, zero_add] using (congrArg Prod.snd h).symm
  exact he.symm ▸ hz'

private abbrev firstProjection (M : Submodule R (P × Q)) : M →ₗ[R] P :=
  (LinearMap.fst R P Q).comp M.subtype

/-- Projection to the first factor is an isomorphism for each lifted summand. -/
def project (hI : I * I = ⊥) (M : Lifts (P := P) (Q := Q) I) : M.1 ≃ₗ[R] P := by
  let p := firstProjection M.1
  refine LinearEquiv.ofBijective p ⟨?_, ?_⟩
  · apply LinearMap.ker_eq_bot.mp
    refine le_antisymm (fun x hx => ?_) bot_le
    have hx₁ : x.1.1 = 0 := hx
    have hx₂ := snd_mem_ideal I M x
    have hxI : x.1 ∈ I • (⊤ : Submodule R (P × Q)) := by
      have he : LinearMap.inr R P Q x.1.2 = x.1 := Prod.ext hx₁.symm rfl
      rw [← he]
      exact smul_top_le_of_range I (LinearMap.inr R P Q) le_top (Submodule.mem_map_of_mem hx₂)
    obtain ⟨N, hN⟩ := M.2.1
    let r := M.1.projectionOnto N hN
    have hxr : r x.1 ∈ I • (⊤ : Submodule R M.1) :=
      smul_top_le_of_range I r le_top (Submodule.mem_map_of_mem hxI)
    rw [Submodule.projectionOnto_apply_left] at hxr
    let s := (LinearMap.snd R P Q).comp M.1.subtype
    have hs : LinearMap.range s ≤ I • (⊤ : Submodule R Q) := by
      rintro _ ⟨y, rfl⟩
      exact snd_mem_ideal I M y
    have hxs := smul_top_le_of_range I s hs (Submodule.mem_map_of_mem hxr)
    rw [← Submodule.mul_smul, hI, Submodule.bot_smul] at hxs
    exact (Submodule.mem_bot R).2 (Subtype.ext (Prod.ext hx₁ ((Submodule.mem_bot R).1 hxs)))
  · apply LinearMap.range_eq_top.mp
    have hsurj : LinearMap.range p ⊔ I • ⊤ = ⊤ := by
      apply top_unique
      intro x _
      have hx : (x, (0 : Q)) ∈ (0 : P →ₗ[R] Q).graph ⊔ I • ⊤ :=
        Submodule.mem_sup_left (by simp)
      rw [← M.2.2] at hx
      obtain ⟨y, hy, z, hz, hzsum⟩ := Submodule.mem_sup.mp hx
      rw [Submodule.mem_sup]
      exact ⟨y.1, ⟨⟨y, hy⟩, rfl⟩, z.1,
        smul_top_le_of_range I (LinearMap.fst R P Q) le_top (Submodule.mem_map_of_mem hz),
        congrArg Prod.fst hzsum⟩
    calc
      LinearMap.range p = LinearMap.range p ⊔ I • LinearMap.range p :=
        (sup_eq_left.mpr Submodule.smul_le_right).symm
      _ = LinearMap.range p ⊔ I • ⊤ := by
        conv_rhs => rw [← hsurj, Submodule.smul_sup, ← Submodule.mul_smul, hI,
          Submodule.bot_smul, sup_bot_eq]
      _ = ⊤ := hsurj

/-- The linear map with values in the ideal times the second factor. -/
def graphMap (hI : I * I = ⊥) (M : Lifts (P := P) (Q := Q) I) :
    P →ₗ[R] ↥(I • (⊤ : Submodule R Q)) :=
  (((LinearMap.snd R P Q).comp M.1.subtype).comp (project I hI M).symm.toLinearMap).codRestrict
    _ (fun x => snd_mem_ideal I M ((project I hI M).symm x))

@[simp]
theorem project_apply (hI : I * I = ⊥) (M : Lifts (P := P) (Q := Q) I) (x : M.1) :
    project I hI M x = x.1.1 := rfl

/-- The graph constructed from an ideal-valued map is a lifted summand. -/
def liftOfMap (f : P →ₗ[R] ↥(I • (⊤ : Submodule R Q))) : Lifts (P := P) (Q := Q) I := by
  let g : P →ₗ[R] Q := (Submodule.subtype (I • (⊤ : Submodule R Q))).comp f
  refine ⟨g.graph, ?_, ?_⟩
  · let r : (P × Q) →ₗ[R] g.graph := ((LinearMap.id.prod g).comp (LinearMap.fst R P Q)).codRestrict
      _ (fun _ => rfl)
    exact ⟨LinearMap.ker r, LinearMap.isCompl_of_proj (fun x => by
      apply Subtype.ext
      exact Prod.ext rfl ((LinearMap.mem_graph_iff g x.1).mp x.2).symm)⟩
  · have hf (x : P) : (0, g x) ∈ I • (⊤ : Submodule R (P × Q)) :=
      smul_top_le_of_range I (LinearMap.inr R P Q) le_top (Submodule.mem_map_of_mem (f x).2)
    apply le_antisymm
    · refine sup_le ?_ le_sup_right
      intro x hx
      have hy : (x.1, (0 : Q)) ∈ (0 : P →ₗ[R] Q).graph := by simp
      have hx' := (LinearMap.mem_graph_iff g x).mp hx
      exact Submodule.mem_sup.mpr
        ⟨_, hy, _, hf x.1, Prod.ext (add_zero _) (by simpa using hx'.symm)⟩
    · refine sup_le ?_ le_sup_right
      intro x hx
      have hx' : x.2 = 0 := (LinearMap.mem_graph_iff _ _).mp hx
      exact Submodule.mem_sup.mpr ⟨(x.1, g x.1), rfl, -(0, g x.1), Submodule.neg_mem _ (hf x.1),
        Prod.ext (by simp) (by simp [hx'])⟩

/-- A summand reducing to the first factor is the graph of a unique map into the
square-zero ideal times the second factor. -/
def equiv (hI : I * I = ⊥) : Lifts (P := P) (Q := Q) I ≃
    (P →ₗ[R] ↥(I • (⊤ : Submodule R Q))) where
  toFun := graphMap I hI
  invFun := liftOfMap I
  left_inv M := by
    apply Subtype.ext
    ext x
    change x.2 = ((project I hI M).symm x.1).1.2 ↔ x ∈ M.1
    constructor
    · intro hx
      have he : ((project I hI M).symm x.1).1 = x :=
        Prod.ext ((project I hI M).apply_symm_apply x.1) hx.symm
      rw [← he]
      exact ((project I hI M).symm x.1).2
    · intro hx
      have he : (project I hI M).symm x.1 = ⟨x, hx⟩ :=
        (project I hI M).symm_apply_apply ⟨x, hx⟩
      rw [he]
  right_inv f := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    let y := (project I hI (liftOfMap I f)).symm x
    change y.1.2 = (f x).1
    have hy : y.1.2 = (f y.1.1).1 := y.2
    rw [hy, show y.1.1 = x from (project I hI (liftOfMap I f)).apply_symm_apply x]

end Langlands.LinearAlgebra.SquareZeroSubmoduleGraph
