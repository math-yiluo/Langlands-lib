import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.UnitConjugation.CharacteristicHoweRestriction
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupInvariantDistribution
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Topology.Algebra.Constructions

/-!
# Howe finiteness for characteristic conic vanishing under a large subgroup of units

For a finite-dimensional semisimple normed algebra `A` over a nonarchimedean local field `F` of
characteristic zero and a subgroup `Γ` of `Aˣ`, `SubgroupCharacteristicConicFiniteness Γ F` is
the assertion `CharacteristicConicFiniteness F` of
`Langlands.HarmonicAnalysis.UnitConjugation.CharacteristicHoweRestriction` with the
conjugation-invariant distributions replaced by the distributions invariant under conjugation by
`Γ`. The proposition `LocalAlgebraSubgroupCharacteristicConicFinitenessStatement` asserts it for
every open subgroup `Γ` of finite index containing the commutator subgroup of `Aˣ`: Howe's
finiteness theorem in Harish-Chandra's form (Harish-Chandra 1999, §11–§13) for the connected
reductive group `SL₁(A) × Z(A)ˣ`, whose Lie algebra is identified with `A` in characteristic
zero. See the paired Markdown. The
statement is not proved here.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set Function

section Vanishing

variable {A : Type*} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  (Γ : Subgroup Aˣ) (L : AddSubgroup A) (hLo : IsOpen (L : Set A)) (hLc : IsCompact (L : Set A))

/-- The distributions invariant under conjugation by `Γ` that vanish at the indicators of the
cosets of `L` with center in `B`. For `Γ = ⊤` this is `vanishingOnLatticeCosets L hLo hLc B`. -/
def subgroupVanishingOnLatticeCosets (B : Set A) : Submodule ℂ (Distribution A) :=
  subgroupConjugationInvariant Γ ⊓ ⨅ x : B, LinearMap.ker (Module.Dual.eval ℂ (SchwartzBruhat A)
    (latticeCosetTest L hLo hLc x.val))

@[simp]
theorem mem_subgroupVanishingOnLatticeCosets (B : Set A) (T : Distribution A) :
    T ∈ subgroupVanishingOnLatticeCosets Γ L hLo hLc B ↔
      IsSubgroupConjugationInvariant Γ T ∧ ∀ x ∈ B, T (latticeCosetTest L hLo hLc x) = 0 := by
  change (IsSubgroupConjugationInvariant Γ T ∧ T ∈ ⨅ x : B, LinearMap.ker _) ↔ _
  rw [Submodule.mem_iInf]
  exact and_congr_right fun _ => ⟨fun h x hx => h ⟨x, hx⟩, fun h x => h x x.property⟩

theorem subgroupVanishingOnLatticeCosets_top (B : Set A) :
    subgroupVanishingOnLatticeCosets (⊤ : Subgroup Aˣ) L hLo hLc B =
      vanishingOnLatticeCosets L hLo hLc B := by
  ext T
  rw [mem_subgroupVanishingOnLatticeCosets, mem_vanishingOnLatticeCosets,
    isSubgroupConjugationInvariant_top_iff]

end Vanishing

section Finiteness

variable {A : Type*} [NormedRing A]

/-- Finite dimensionality, on arbitrarily large compact open lattices, of the restrictions of the
`Γ`-invariant distributions with conic vanishing, for a single positive cone parameter: the
assertion `CharacteristicConicFiniteness F` with invariance under `Aˣ` replaced by invariance
under `Γ`. -/
def SubgroupCharacteristicConicFiniteness (Γ : Subgroup Aˣ) (F : Type*) [NontriviallyNormedField F]
    [NormedAlgebra F A] [FiniteDimensional F A] : Prop :=
  ∃ δ > (0 : ℝ), ∀ (L : AddSubgroup A), IsOpen (L : Set A) → IsCompact (L : Set A) →
    ∃ (M : AddSubgroup A) (hMo : IsOpen (M : Set A)) (hMc : IsCompact (M : Set A)), L ≤ M ∧
      ∀ b > (0 : ℝ),
        let B := {x : A | b < ‖x‖ ∧ x ∉ characteristicCone F δ}
        FiniteDimensional ℂ
          ((subgroupVanishingOnLatticeCosets Γ M hMo hMc B).map (restrictToLatticeTests M))

/-- For the whole unit group the assertion is `CharacteristicConicFiniteness F`. -/
theorem subgroupCharacteristicConicFiniteness_top_iff (F : Type*) [NontriviallyNormedField F]
    [NormedAlgebra F A] [FiniteDimensional F A] :
    SubgroupCharacteristicConicFiniteness (⊤ : Subgroup Aˣ) F ↔
      CharacteristicConicFiniteness (A := A) F := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun L hLo hLc => ?_⟩
    obtain ⟨M, hMo, hMc, hLM, hfin⟩ := h L hLo hLc
    refine ⟨M, hMo, hMc, hLM, fun b hb => ?_⟩
    show FiniteDimensional ℂ ((vanishingOnLatticeCosets M hMo hMc
      {x : A | b < ‖x‖ ∧ x ∉ characteristicCone F δ}).map (restrictToLatticeTests M))
    rw [← subgroupVanishingOnLatticeCosets_top]
    exact hfin b hb
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun L hLo hLc => ?_⟩
    obtain ⟨M, hMo, hMc, hLM, hfin⟩ := h L hLo hLc
    refine ⟨M, hMo, hMc, hLM, fun b hb => ?_⟩
    show FiniteDimensional ℂ ((subgroupVanishingOnLatticeCosets ⊤ M hMo hMc
      {x : A | b < ‖x‖ ∧ x ∉ characteristicCone F δ}).map (restrictToLatticeTests M))
    rw [subgroupVanishingOnLatticeCosets_top]
    exact hfin b hb

end Finiteness

end Langlands.HarmonicAnalysis.UnitConjugation

namespace Langlands.HarmonicAnalysis

open UnitConjugation

/-- **Howe's finiteness theorem in characteristic conic form, for a subgroup of units containing
the commutators.** For every nonarchimedean local field `F` of characteristic zero (with the
normed field structure `LocalGalois.localNormedField F`), every finite-dimensional semisimple
ultrametric normed `F`-algebra `A` and every open subgroup `Γ` of finite index in `Aˣ` containing
the commutator subgroup of `Aˣ`, there is `δ > 0` such that every compact open additive subgroup
`L` of `A` lies in a compact open additive subgroup `M` with the following property: for every
`b > 0`, the `Γ`-invariant distributions vanishing at the indicators of the cosets `x + M` with
`‖x‖ > b` and `x` outside the characteristic cone of parameter `δ` restrict to a
finite-dimensional space of linear forms on the `M`-invariant test functions. -/
def LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F],
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
      [IsSemisimpleRing A] [IsUltrametricDist A],
      ∀ (Γ : Subgroup Aˣ), IsOpen (Γ : Set Aˣ) → Γ.FiniteIndex → commutator Aˣ ≤ Γ →
        SubgroupCharacteristicConicFiniteness Γ F

/-- The case `Γ = Aˣ`: conic finiteness for the conjugation-invariant distributions, the second
component of `LocalAlgebraCharacteristicHoweDataStatement`. -/
theorem LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.characteristicConicFiniteness.{u, v}
    (h : LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, v})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] :
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ (A : Type v) [NormedRing A] [NormedAlgebra F A] [FiniteDimensional F A]
      [IsSemisimpleRing A] [IsUltrametricDist A], CharacteristicConicFiniteness (A := A) F := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  intro A _ _ _ _ _
  exact (subgroupCharacteristicConicFiniteness_top_iff F).1
    (h F A ⊤ (by rw [Subgroup.coe_top]; exact isOpen_univ) inferInstance le_top)

end Langlands.HarmonicAnalysis
