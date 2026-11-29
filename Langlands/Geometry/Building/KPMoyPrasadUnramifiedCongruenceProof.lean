import Langlands.BruhatTits.IntegralModels.MinimalCongruentCell
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedModelStatements
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockModels

/-! # KP Proposition 8.5.16 at constant depth over the maximal unramified integers

The congruence subgroups of a smooth model `M` of `H` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` are the
groups `G(K)ᵐᶜ_{x,r+n}`: a point congruent to the identity lies in the ordered open cell of `M`
with factors congruent to the identity, and conversely every element of `G(K)ᵐᶜ_{x,r+n}` is an
ordered product of elements of the factor sets at depth `r + n`, which are the congruence
subgroups of the factor models. The block models of multipliable roots enter through
`MultipliableRootBlockModelStatement`, proved by `multipliableRootBlockModel` (module
`MultipliableRootBlockModels`), and `unramifiedMoyPrasadCongruence` is the unconditional form.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H)

/-- The indivisible roots positive on `ν` admit an injective enumeration by relative roots. -/
theorem exists_indivisiblePositiveRoots_injective_enumeration (ν : cocharacterLattice B.S) :
    ∃ (n : ℕ) (a : Fin n → relativeRoots B.i), Function.Injective a ∧
      Set.range (fun j => (a j : characterLattice B.S)) =
        RelativeRoot.indivisiblePositiveRoots B.i ν := by
  classical
  have := B.isConnectedReductive.smooth
  have : Finite (relativeRoots B.i) :=
    (B.isMaximalSplitTorus.isSplitSubtorus.1.finite_relativeRoots B.i).to_subtype
  let T : Set (relativeRoots B.i) :=
    {a | (a : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i ν}
  let : Fintype T := Fintype.ofFinite T
  let e : Fin (Fintype.card T) ≃ T := (Fintype.equivFin T).symm
  refine ⟨Fintype.card T, fun j => (e j : relativeRoots B.i), ?_, ?_⟩
  · intro j k hjk
    exact e.injective (Subtype.ext hjk)
  · ext b
    constructor
    · rintro ⟨j, rfl⟩
      exact (e j).property
    · intro hb
      let t : T := ⟨⟨b, hb.1.1⟩, hb⟩
      exact ⟨e.symm t, by simp only [Equiv.apply_symm_apply]; rfl⟩

end MaximalUnramified.BuildingData

set_option maxHeartbeats 1600000 in
/-- **KP Proposition 8.5.16 at constant depth, given the multipliable root blocks.** -/
theorem unramifiedMoyPrasadCongruence_of_multipliableBlocks
    (hmult : MultipliableRootBlockModelStatement.{u}) :
    UnramifiedMoyPrasadCongruenceStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r M hM hpts n
  obtain ⟨E, hrep, N₀, -, hN₀pts, A, hA⟩ := exists_minimalCongruentDepthZeroCell B hT x
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
  obtain ⟨nneg, aneg, hanegi, haneg⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration (-ν)
  obtain ⟨npos, apos, haposi, hapos⟩ :=
    B.exists_indivisiblePositiveRoots_injective_enumeration ν
  have hcell := hA ν hν nneg npos aneg apos hanegi haneg haposi hapos
  obtain ⟨N, φ, hN, hopen⟩ := A.exists_minimalCongruentCell hT hrep hmult hN₀pts ν hν aneg apos
    haneg hapos hcell r M hM hpts
  apply le_antisymm
  · intro g hg
    obtain ⟨z, hz, rfl⟩ := IntegralModel.exists_congruenceFactors_of_isOpenImmersion φ hopen n hg
    refine (B.minimalCongruentMoyPrasad hT x (r + ((n : ℕ) : ℝ≥0))).list_prod_mem
      fun h hh => ?_
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hh
    have hmem : rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))
        ((N j).integralPointMap (z j)) ∈ B.minimalCongruentFactorSet hT x
          (r + ((n : ℕ) : ℝ≥0)) (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j) := by
      rw [← (hN j).2.2.2 n]
      exact ⟨_, ⟨z j, hz j, rfl⟩, rfl⟩
    exact minimalCongruentFactorSet_subset B hT x _ _ hmem
  · intro g hg
    have hpos : 0 < r + ((n : ℕ) : ℝ≥0) :=
      add_pos_of_nonneg_of_pos (zero_le : (0 : ℝ≥0) ≤ r) (by exact_mod_cast n.pos)
    obtain ⟨p, hp, hprod⟩ := B.minimalCongruentMoyPrasad_exists_orderedFactors hT x
      (r + ((n : ℕ) : ℝ≥0)) hpos ν hν aneg apos haneg hapos hg
    have hlift : ∀ j, ∃ z : (N j).integralSections, z ∈ (N j).congruenceKernelAt n ∧
        rationalPoints.map
          (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))
          ((N j).integralPointMap z) = p j := by
      intro j
      have h1 := hp j
      rw [← (hN j).2.2.2 n] at h1
      obtain ⟨_, ⟨z, hz, rfl⟩, hzp⟩ := h1
      exact ⟨z, hz, hzp⟩
    choose z hz hzp using hlift
    have hmem := IntegralModel.orderedProduct_mem_congruenceSubgroupAt φ n z hz
    rw [← hprod]
    have hl : (List.ofFn fun j => rationalPoints.map
        (A.genericMap (TorusRootModelFamilyData.orderedIntegralIndex aneg apos j))
        ((N j).integralPointMap (z j))) = List.ofFn p :=
      congrArg List.ofFn (funext hzp)
    rw [← hl]
    exact hmem

/-- **KP Proposition 8.5.16 at constant depth over the maximal unramified integers.** For a
smooth model `M` of `H` over `fixedFieldIntegers F` with `M(𝒪) = G(K)ᵐᶜ_{x,r}` and `n ≥ 1`, the
`n`-th congruence subgroup of `M` is `G(K)ᵐᶜ_{x,r+n}`. The block models of multipliable roots
are `multipliableRootBlockModel`. -/
theorem unramifiedMoyPrasadCongruence : UnramifiedMoyPrasadCongruenceStatement.{u} :=
  unramifiedMoyPrasadCongruence_of_multipliableBlocks multipliableRootBlockModel

end Langlands.Geometry.Building
