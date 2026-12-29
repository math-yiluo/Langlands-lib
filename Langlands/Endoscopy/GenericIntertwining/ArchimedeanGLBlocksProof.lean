import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLBlocks
import Langlands.Endoscopy.GenericIntertwining.ClassicalCentralBlocksProof
import Langlands.Representation.Archimedean.GLCentralNegOne

/-! # Proof of the archimedean general linear block tests

`archimedeanGLBlocks` proves `ArchimedeanGLBlocksStatement`. Each vector of
`ArchimedeanGLBlocks.generators` is the image of a vector of a Hilbert representation of
`GL_s(ℝ)` or `GL_s(ℂ)` on which `-1` acts by the determinant of the standard Weil parameter
(`Block.neg_one_eq_of_isTopologicallyIrreducible`, `Block.neg_one_eq_of_dense`), so the
element `m` acts on the span by the value of `τ`. The lemma `centralBlocks_subgroup`
extends the generation argument of `classicalCentralBlocks` to a subgroup. -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits CentralBlocks Aubert.General
open Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open Langlands.RealReductive
open scoped Classical Matrix.Norms.Operator

-- As in `Langlands.Representation.Archimedean.GeneralLinear`, the charts on units need
-- reduction through the normed-ring instances of matrices.
set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

universe v b l g d

/-! ## Signed block tests on a subgroup -/

section Subgroup

variable {k : Kind} {n : ℕ} {L : Levi k n} {K : Type l} [Field K] {G : Type g} [Group G]
  [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}

/-- The signed block tests of `ClassicalCentralBlocksStatement` apply to representations of
arbitrary subgroups `H` of `G` (for instance a zero Levi subgroup). If every nonzero signed
block cocharacter at `t` is realized by an element of `H` acting by the value of `τ`, then
every split central cocharacter at `t` lies in `H` and acts by the value of `τ`. -/
theorem centralBlocks_subgroup {B : Type b} [Field B] [Algebra B K] (h : U.Realizes L D B)
    (t : Bˣ) (τ : Lattice n →+ Additive ℂˣ) (H : Subgroup G) {V : Type d} [AddCommGroup V]
    [Module ℂ V] (σ : Representation ℂ H V)
    (hblock : ∀ i : Fin n, coord L i ≠ 0 → ∃ m : H,
      U.read (m : G) = torus k K (block L i) (Units.map (algebraMap B K).toMonoidHom t) ∧
      ∀ v, σ m v = ((τ (block L i)).toMul : ℂ) • v) :
    ∀ y : L.splitCenter, ∃ hy : ((Frame.eval h y t : D.M) : G) ∈ H,
      ∀ v, σ ⟨_, hy⟩ v = ((τ y.val).toMul : ℂ) • v := by
  have h0 : Frame.eval h 0 t = 1 := map_zero (evaluation h t)
  let S : AddSubgroup L.splitCenter := {
    carrier := {y | ∃ hy : ((Frame.eval h y t : D.M) : G) ∈ H,
      ∀ v, σ ⟨_, hy⟩ v = ((τ y.val).toMul : ℂ) • v}
    zero_mem' := by
      have hm : ((Frame.eval h 0 t : D.M) : G) ∈ H := by rw [h0]; exact H.one_mem
      refine ⟨hm, fun v => ?_⟩
      have h1 : (⟨_, hm⟩ : H) = 1 := Subtype.ext (by simp [h0])
      rw [h1]
      simp
    add_mem' := by
      rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
      have he : ((Frame.eval h (y + z) t : D.M) : G) =
          ((Frame.eval h y t : D.M) : G) * ((Frame.eval h z t : D.M) : G) := by
        rw [eval_add, Subgroup.coe_mul]
      have hm : ((Frame.eval h (y + z) t : D.M) : G) ∈ H := he ▸ H.mul_mem hy hz
      refine ⟨hm, fun v => ?_⟩
      have h1 : (⟨_, hm⟩ : H) = ⟨_, hy⟩ * ⟨_, hz⟩ := Subtype.ext he
      rw [h1, map_mul, Module.End.mul_apply, hz', map_smul, hy',
        AddSubgroup.coe_add, map_add, toMul_add, Units.val_mul, mul_smul, smul_comm]
    neg_mem' := by
      rintro y ⟨hy, hy'⟩
      have he : Frame.eval h (-y) t * Frame.eval h y t = 1 := by
        rw [← eval_add, neg_add_cancel, h0]
      have he' : ((Frame.eval h (-y) t : D.M) : G) = ((Frame.eval h y t : D.M) : G)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← Subgroup.coe_mul, he, Subgroup.coe_one]
      have hm : ((Frame.eval h (-y) t : D.M) : G) ∈ H := he' ▸ H.inv_mem hy
      refine ⟨hm, fun v => ?_⟩
      have h1 : (⟨_, hm⟩ : H) * ⟨_, hy⟩ = 1 := Subtype.ext (by
        rw [Subgroup.coe_mul, he', inv_mul_cancel, Subgroup.coe_one])
      have hv := congrArg (fun m => σ m v) h1
      simp only [map_mul, Module.End.mul_apply, hy', map_smul, map_one,
        Module.End.one_apply] at hv
      rw [AddSubgroup.coe_neg, map_neg, toMul_neg, Units.val_inv_eq_inv_val]
      exact (eq_inv_smul_iff₀ (Units.ne_zero _)).mpr hv }
  have hs : L.splitCenter ≤ S.map L.splitCenter.subtype := by
    apply generate
    intro i
    let y : L.splitCenter := ⟨block L i, block_mem L i⟩
    refine ⟨y, ?_, rfl⟩
    by_cases hi : coord L i = 0
    · have hy : y = 0 := Subtype.ext (by ext j; simp [y, block, hi])
      rw [hy]
      exact S.zero_mem
    obtain ⟨m, hm, hσ⟩ := hblock i hi
    have he : ((Frame.eval h y t : D.M) : G) = (m : G) :=
      h.1.1 (((Frame.represents_eval h y).1 t).trans hm.symm)
    refine ⟨he ▸ m.2, fun v => ?_⟩
    have h1 : (⟨_, he ▸ m.2⟩ : H) = m := Subtype.ext he
    rw [h1]
    exact hσ v
  intro y
  obtain ⟨z, hz, he⟩ := hs y.property
  have hzy : z = y := Subtype.ext he
  exact hzy ▸ hz

end Subgroup

/-! ## The action on the span of the generators -/

namespace ArchimedeanGLBlocks

variable {M : Type g} [Group M] {V : Type d} [AddCommGroup V] [Module ℂ V] {n : ℕ}

/-- A scalar by which an involution acts on a nonzero space squares to one. -/
theorem mul_self_eq_one_of_forall_smul {Γ : Type*} [Group Γ] {W : Type*} [AddCommGroup W]
    [Module ℂ W] [Nontrivial W] {ρ : Representation ℂ Γ W} {z : Γ} (hz : z * z = 1) {c : ℂ}
    (hc : ∀ w, ρ z w = c • w) : c * c = 1 := by
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have h : (c * c) • w = (1 : ℂ) • w := by
    rw [mul_smul, ← hc, ← hc, one_smul, ← Module.End.mul_apply, ← map_mul, hz, map_one,
      Module.End.one_apply]
  exact smul_left_injective ℂ hw h

/-- A value of `τ` on `y` or `-y` equal to a scalar squaring to one is its value on `y`. -/
theorem toMul_eq_of_or {τ : Lattice n →+ Additive ℂˣ} {y : Lattice n} {c : ℂ}
    (hcc : c * c = 1)
    (h : ((τ y).toMul : ℂ) = c ∨ ((τ (-y)).toMul : ℂ) = c) : ((τ y).toMul : ℂ) = c := by
  rcases h with h | h
  · exact h
  · rw [map_neg, toMul_neg, Units.val_inv_eq_inv_val] at h
    rw [← inv_inv ((τ y).toMul : ℂ), h, inv_eq_of_mul_eq_one_right hcc]

/-- On a vector coming from a real general linear block, `m` acts by the value of `τ` on `y`. -/
theorem realGenerators_action {π : Representation ℂ M V} {m : M}
    {τ : Lattice n →+ Additive ℂˣ} {y : Lattice n} {z : V}
    (hz : z ∈ realGenerators.{v, g, d} π m τ y) : π m z = ((τ y).toMul : ℂ) • z := by
  obtain ⟨s, H, hH, ι, χ, σ, bl, ds, f, x, hι, hχ, hirr, hds, heq, htop, hτ, hf, rfl⟩ := hz
  have hgk := Block.gkRep_neg_one_of_realLanglandsParameter hirr hds
  have hact : σ.action (-1) =
      ((realModel ds).val.determinantCharacter RealWeil.j : ℂ) • 1 := by
    rcases htop with htop | htop
    · exact Block.neg_one_eq_of_isTopologicallyIrreducible hirr.1 hgk heq htop
    · exact Block.neg_one_eq_of_dense hgk heq htop
  have hcc : ((realModel ds).val.determinantCharacter RealWeil.j : ℂ) *
      ((realModel ds).val.determinantCharacter RealWeil.j : ℂ) = 1 := by
    have := hirr.1
    exact mul_self_eq_one_of_forall_smul (ρ := bl.gkRep) (by rw [neg_one_mul, neg_neg]) hgk
  rw [← hι, hf, hχ, Units.val_one, one_smul, toMul_eq_of_or hcc hτ]
  change f (σ.action (-1) x) = _
  rw [hact, smul_apply, one_apply_eq_self, map_smul]

/-- On a vector coming from a complex general linear block, `m` acts by the value of `τ` on
`y`. -/
theorem complexGenerators_action {π : Representation ℂ M V} {m : M}
    {τ : Lattice n →+ Additive ℂˣ} {y : Lattice n} {z : V}
    (hz : z ∈ complexGenerators.{v, g, d} π m τ y) : π m z = ((τ y).toMul : ℂ) • z := by
  obtain ⟨s, H, hH, ι, χ, σ, bl, ds, f, x, hι, hχ, hirr, hds, heq, htop, hτ, hf, rfl⟩ := hz
  have hgk := Block.gkRep_neg_one_of_complexLanglandsParameter hirr hds
  have hact : σ.action (-1) =
      ((complexModel ds).val.determinantCharacter (-1) : ℂ) • 1 := by
    rcases htop with htop | htop
    · exact Block.neg_one_eq_of_isTopologicallyIrreducible hirr.1 hgk heq htop
    · exact Block.neg_one_eq_of_dense hgk heq htop
  have hcc : ((complexModel ds).val.determinantCharacter (-1) : ℂ) *
      ((complexModel ds).val.determinantCharacter (-1) : ℂ) = 1 := by
    have := hirr.1
    exact mul_self_eq_one_of_forall_smul (ρ := bl.gkRep) (by rw [neg_one_mul, neg_neg]) hgk
  rw [← hι, hf, hχ, Units.val_one, one_smul, toMul_eq_of_or hcc hτ]
  change f (σ.action (-1) x) = _
  rw [hact, smul_apply, one_apply_eq_self, map_smul]

/-- If the generators span, `m` acts by the value of `τ` on `y`. -/
theorem block_action (π : Representation ℂ M V) (m : M) {τ : Lattice n →+ Additive ℂˣ}
    {y : Lattice n} (h : Submodule.span ℂ (generators.{v, g, d} π m τ y) = ⊤) (z : V) :
    π m z = ((τ y).toMul : ℂ) • z := by
  let S : Submodule ℂ V := LinearMap.ker (π m - ((τ y).toMul : ℂ) • LinearMap.id)
  have hmem : ∀ z, z ∈ S ↔ π m z = ((τ y).toMul : ℂ) • z := by
    intro z
    simp [S, sub_eq_zero]
  have hle : Submodule.span ℂ (generators.{v, g, d} π m τ y) ≤ S := by
    rw [Submodule.span_le]
    rintro z (hz | hz)
    · exact (hmem z).2 (realGenerators_action hz)
    · exact (hmem z).2 (complexGenerators_action hz)
  rw [h] at hle
  exact (hmem z).1 (hle Submodule.mem_top)

end ArchimedeanGLBlocks

/-- `ArchimedeanGLBlocksStatement` holds. -/
theorem archimedeanGLBlocks : ArchimedeanGLBlocksStatement.{v, b, l, g, d} := by
  intro k n L B _ K _ _ G _ _ U D h τ H V _ _ σ hblock
  refine centralBlocks_subgroup h (-1) τ H σ fun i hi => ?_
  obtain ⟨m, hm, hs⟩ := hblock i hi
  exact ⟨m, hm, ArchimedeanGLBlocks.block_action σ m hs⟩

/-- The case of a representation of the Levi subgroup itself, in the form of the conclusion
of `ClassicalCentralBlocksStatement`. -/
theorem archimedeanGLBlocks_levi {k : Kind} {n : ℕ} (L : Levi k n)
    {B : Type b} [Field B] {K : Type l} [Field K] [Algebra B K]
    {G : Type g} [Group G] [TopologicalSpace G] {U : Frame k n K G} {D : Parabolic G}
    (h : U.Realizes L D B) (τ : Lattice n →+ Additive ℂˣ)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    (hblock : ∀ i : Fin n, coord L i ≠ 0 → ∃ m : D.M,
      U.read (m : G) = torus k K (block L i) (Units.map (algebraMap B K).toMonoidHom (-1)) ∧
      Submodule.span ℂ (ArchimedeanGLBlocks.generators.{v, g, d} π m τ (block L i)) = ⊤)
    (y : L.splitCenter) (x : V) :
    π (Frame.eval h y (-1)) x = ((τ y.val).toMul : ℂ) • x := by
  refine (classicalCentralBlocks L).2.2 h (-1) τ π (fun i hi => ?_) y x
  obtain ⟨m, hm, hs⟩ := hblock i hi
  exact ⟨m, hm, ArchimedeanGLBlocks.block_action π m hs⟩

end Langlands.Endoscopy.GenericIntertwining
