import Langlands.Representation.RealReductive.CentralizerRealReductiveProof

/-! # The real reductive groups `Z_G(A)` and `M`

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` and a parabolic pair `P` of `R`
with split component `𝔞 = P.splitPart`, this module equips the centralizer
`Z_G(A) = P.leviSubgroup` and the group `M = P.zeroLeviSubgroup` with the structure of linear real
reductive groups:

* `ParabolicPair.leviGroup : RealReductiveGroup 𝔸 P.leviSubgroup`, with hull
  `Z_H(A) = P.leviHull` and equations `P.leviHullEquations`;
* `ParabolicPair.zeroLevi : RealReductiveGroup 𝔸 P.zeroLeviSubgroup`, with hull the
  character-square hull `H_M = P.zeroLeviHull b` and equations `P.zeroLeviHullEquations b` for a
  chosen integral weight basis `b` of `𝔞`.

Both use the restriction of `R.toUnits` and the involution `R.dagger` of `R`. Their fields come
from parts (i) and (ii) of `CentralizerRealReductiveStatement`, proved by
`centralizerRealReductive` (Wallach 1988, 2.2.4 and 2.2.6–2.2.7, printed pp. 49–51).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-! ## The real reductive group `Z_G(A)` -/

/-- **The real reductive group `Z_G(A)`** (Wallach 1988, 2.2.4, printed p. 49): the centralizer
`P.leviSubgroup` of the split component, realized in `𝔸ˣ` by the restriction of `R.toUnits`,
with the involution `R.dagger`, the hull `Z_H(A) = P.leviHull` (the units of the hull of `R`
commuting with `𝔞`) and its equations `P.leviHullEquations`. The remaining fields are part (i) of
`CentralizerRealReductiveStatement`. -/
def leviGroup : RealReductiveGroup 𝔸 P.leviSubgroup := by
  have h := (centralizerRealReductive 𝔸 G R P).1
  exact
    { dagger := R.dagger
      dagger_isPositive := R.dagger_isPositive
      toUnits := R.toUnits.comp P.leviSubgroup.subtype
      isEmbedding := R.isEmbedding.comp Topology.IsEmbedding.subtypeVal
      equations := P.leviHullEquations
      equations_le := h.1
      hull := P.leviHull
      mem_hull := h.2.1
      dagger_mem_hull := h.2.2.1
      range_le := by
        rintro _ ⟨g, rfl⟩
        exact (h.2.2.2.1 (g : G)).mp g.property
      isOpen_range := by
        rw [Subgroup.coe_subgroupOf, MonoidHom.range_comp, Subgroup.range_subtype,
          Subgroup.coe_map]
        exact h.2.2.2.2.1
      dagger_mem_range := fun g => by
        obtain ⟨g', hg', hdagger⟩ := h.2.2.2.2.2 (g : G) g.property
        exact ⟨⟨g', hg'⟩, hdagger⟩ }

@[simp] theorem leviGroup_toUnits_apply (g : P.leviSubgroup) :
    P.leviGroup.toUnits g = R.toUnits (g : G) :=
  rfl

@[simp] theorem leviGroup_dagger : P.leviGroup.dagger = R.dagger :=
  rfl

@[simp] theorem leviGroup_hull : P.leviGroup.hull = P.leviHull :=
  rfl

@[simp] theorem leviGroup_equations : P.leviGroup.equations = P.leviHullEquations :=
  rfl

/-- The maximal compact subgroup of `Z_G(A)` is `K ∩ Z_G(A)`: an element is fixed by the Cartan
involution of `Z_G(A)` if and only if it is fixed by that of `G`, both being `u ↦ (u†)⁻¹` on the
image in `𝔸ˣ`. -/
theorem leviGroup_maximalCompact :
    P.leviGroup.maximalCompact = R.maximalCompact.subgroupOf P.leviSubgroup := by
  ext g
  change g ∈ P.leviGroup.maximalCompact ↔ (g : G) ∈ R.maximalCompact
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self,
    RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, leviGroup_dagger,
    leviGroup_toUnits_apply]

/-! ## The real reductive group `M` -/

/-- **The real reductive group `M`** (Wallach 1988, 2.2.6–2.2.7, printed pp. 50–51): the group
`P.zeroLeviSubgroup`, realized in `𝔸ˣ` by the restriction of `R.toUnits`, with the involution
`R.dagger`. An integral weight basis `b` of `𝔞` is chosen by part (ii) of
`CentralizerRealReductiveStatement`; the hull is the character-square hull
`H_M = P.zeroLeviHull b` and the equations are `P.zeroLeviHullEquations b`. The remaining fields
are part (ii) of the statement for that basis. -/
def zeroLevi : RealReductiveGroup 𝔸 P.zeroLeviSubgroup := by
  have h := (centralizerRealReductive 𝔸 G R P).2.1
  let d := h.1.choose
  let b : Module.Basis (Fin d) ℝ P.splitPart := h.1.choose_spec.choose
  have hb : P.IsIntegralWeightBasis b := h.1.choose_spec.choose_spec
  have hHull := h.2 d b hb
  let hull : Subgroup 𝔸ˣ :=
    { carrier := P.zeroLeviHull b
      one_mem' := hHull.2.2.1
      mul_mem' := fun hu hv => hHull.2.2.2.1 _ hu _ hv
      inv_mem' := fun hu => hHull.2.2.2.2.1 _ hu }
  exact
    { dagger := R.dagger
      dagger_isPositive := R.dagger_isPositive
      toUnits := R.toUnits.comp P.zeroLeviSubgroup.subtype
      isEmbedding := R.isEmbedding.comp Topology.IsEmbedding.subtypeVal
      equations := P.zeroLeviHullEquations b
      equations_le := hHull.1
      hull := hull
      mem_hull := hHull.2.1
      dagger_mem_hull := hHull.2.2.2.2.2.1
      range_le := by
        rintro _ ⟨g, rfl⟩
        exact (hHull.2.2.2.2.2.2.1 (g : G)).mp g.property
      isOpen_range := by
        rw [Subgroup.coe_subgroupOf, MonoidHom.range_comp, Subgroup.range_subtype,
          Subgroup.coe_map]
        exact hHull.2.2.2.2.2.2.2.1
      dagger_mem_range := fun g => by
        obtain ⟨g', hg', hdagger⟩ := hHull.2.2.2.2.2.2.2.2 (g : G) g.property
        exact ⟨⟨g', hg'⟩, hdagger⟩ }

@[simp] theorem zeroLevi_toUnits_apply (g : P.zeroLeviSubgroup) :
    P.zeroLevi.toUnits g = R.toUnits (g : G) :=
  rfl

@[simp] theorem zeroLevi_dagger : P.zeroLevi.dagger = R.dagger :=
  rfl

/-- The hull and the equations of `P.zeroLevi` are the character-square hull `P.zeroLeviHull b`
and its equations `P.zeroLeviHullEquations b` for an integral weight basis `b` of `𝔞`. -/
theorem exists_zeroLevi_hull :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) ℝ P.splitPart), P.IsIntegralWeightBasis b ∧
      (P.zeroLevi.hull : Set 𝔸ˣ) = P.zeroLeviHull b ∧
        P.zeroLevi.equations = P.zeroLeviHullEquations b :=
  have h := (centralizerRealReductive 𝔸 G R P).2.1.1
  ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec, rfl, rfl⟩

/-- The maximal compact subgroup of `M` is `K ∩ M`: an element is fixed by the Cartan involution
of `M` if and only if it is fixed by that of `G`, both being `u ↦ (u†)⁻¹` on the image in
`𝔸ˣ`. -/
theorem zeroLevi_maximalCompact :
    P.zeroLevi.maximalCompact = R.maximalCompact.subgroupOf P.zeroLeviSubgroup := by
  ext g
  change g ∈ P.zeroLevi.maximalCompact ↔ (g : G) ∈ R.maximalCompact
  rw [RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self,
    RealReductiveGroup.mem_maximalCompact_iff_dagger_mul_self, zeroLevi_dagger,
    zeroLevi_toUnits_apply]

end ParabolicPair

end Langlands.RealReductive
