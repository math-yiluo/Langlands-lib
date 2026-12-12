import Langlands.Algebra.BaseChangeEigenvectors
import Langlands.Algebra.HarishChandra.ScalarShiftComplexification
import Langlands.Representation.RealReductive.Vogan.ThetaParabolic
import Langlands.Representation.RealReductive.TorusCentralizerStatement
import Langlands.Representation.RealReductive.SplitComponentProduct

/-! # The real centralizer of a compact Lie algebra element -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open scoped TensorProduct
open Langlands.Algebra
open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (Z : R.realKAlgebra)

namespace RealReductiveGroup

private abbrev compactGenerator (Z : R.realKAlgebra) : A := (Z : R.lieAlgebra)

/-- The subgroup commuting with the ambient image of the compact generator. -/
def compactGeneratorCentralizer : Subgroup G :=
  (R.hullCentralizer {compactGenerator R Z}).comap R.toUnits

theorem mem_compactGeneratorCentralizer (g : G) :
    g ∈ R.compactGeneratorCentralizer Z ↔ Commute (R.toUnits g : A) (compactGenerator R Z) := by
  change R.toUnits g ∈ R.hullCentralizer {compactGenerator R Z} ↔ _
  simp [mem_hullCentralizer, R.toUnits_mem_hull]

private theorem mem_generatorHull (u : Aˣ) :
    u ∈ R.hullCentralizer {compactGenerator R Z} ↔
      u ∈ R.hull ∧ Commute (u : A) (compactGenerator R Z) := by
  rw [mem_hullCentralizer]
  simp

private theorem dagger_mem_generatorHull {u : Aˣ}
    (hu : u ∈ R.hullCentralizer {compactGenerator R Z}) :
    R.dagger.units u ∈ R.hullCentralizer {compactGenerator R Z} := by
  obtain ⟨hu, hc⟩ := (mem_generatorHull R Z u).mp hu
  refine (mem_generatorHull R Z _).mpr ⟨R.dagger_mem_hull u hu, ?_⟩
  have h := congrArg R.dagger hc.eq
  rw [R.dagger.apply_mul, R.dagger.apply_mul, R.mem_realKAlgebra.mp Z.property,
    neg_mul, mul_neg, neg_inj] at h
  exact h.symm

/-- The compact centralizer with its inherited real reductive structure. -/
def compactGeneratorCentralizerGroup : RealReductiveGroup A (R.compactGeneratorCentralizer Z) where
  dagger := R.dagger
  dagger_isPositive := R.dagger_isPositive
  toUnits := R.toUnits.comp (R.compactGeneratorCentralizer Z).subtype
  isEmbedding := R.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  equations := R.equations ∪ commutatorEquations (compactGenerator R Z)
  equations_le := by
    rintro p (hp | ⟨ℓ, rfl⟩)
    · exact R.equations_le hp
    · exact dual_mem_polynomialFunctions
        (ℓ.comp (LinearMap.mulRight ℝ (compactGenerator R Z) -
          LinearMap.mulLeft ℝ (compactGenerator R Z)))
  hull := R.hullCentralizer {compactGenerator R Z}
  mem_hull u := by
    rw [mem_generatorHull]
    constructor
    · rintro ⟨hu, hc⟩ p (hp | ⟨ℓ, rfl⟩)
      · exact (R.mem_hull u).mp hu p hp
      · change ℓ ((u : A) * compactGenerator R Z - compactGenerator R Z * (u : A)) = 0
        rw [hc.eq, sub_self, map_zero]
    · intro h
      refine ⟨(R.mem_hull u).mpr fun p hp => h p (Or.inl hp), ?_⟩
      apply sub_eq_zero.mp
      apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
      intro ℓ
      exact h _ (Or.inr ⟨ℓ, rfl⟩)
  dagger_mem_hull _ := dagger_mem_generatorHull R Z
  range_le := by rintro _ ⟨g, rfl⟩; exact g.property
  isOpen_range := by
    let C := R.hullCentralizer {compactGenerator R Z}
    let S := R.compactGeneratorCentralizer Z
    let inclusion (u : C) : R.hull := ⟨u, u.property.1⟩
    have hRange :
        (Subtype.val ⁻¹' (Set.range (R.toUnits ∘ (Subtype.val : S → G))) : Set C) =
          inclusion ⁻¹' (R.toUnits.range.subgroupOf R.hull : Set R.hull) := by
      ext u
      change (∃ g : S, R.toUnits g = (u : Aˣ)) ↔ ∃ g : G, R.toUnits g = (u : Aˣ)
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨g, hg⟩
      · rintro ⟨g, hg⟩
        exact ⟨⟨g, show R.toUnits g ∈ C from hg.symm ▸ u.property⟩, hg⟩
    change IsOpen (Subtype.val ⁻¹' (Set.range (R.toUnits ∘ (Subtype.val : S → G))) : Set C)
    rw [hRange]
    exact R.isOpen_range.preimage (continuous_subtype_val.subtype_mk _)
  dagger_mem_range g := by
    obtain ⟨g', hg'⟩ := R.dagger_mem_range g
    have hgC : g' ∈ R.compactGeneratorCentralizer Z := by
      change R.toUnits g' ∈ R.hullCentralizer {compactGenerator R Z}
      rw [hg']
      exact dagger_mem_generatorHull R Z g.property
    exact ⟨⟨g', hgC⟩, hg'⟩

theorem mem_compactGeneratorCentralizer_lieAlgebra {X : A} :
    X ∈ (R.compactGeneratorCentralizerGroup Z).lieAlgebra ↔
      X ∈ R.lieAlgebra ∧ Commute X (compactGenerator R Z) := by
  let := moduleNormedRing A
  let := moduleNormedAlgebra A
  have := moduleNormedRing_completeSpace A
  rw [(R.compactGeneratorCentralizerGroup Z).mem_lieAlgebra, R.mem_lieAlgebra]
  constructor
  · intro h
    refine ⟨fun t => ?_, ?_⟩
    · obtain ⟨g, hg⟩ := h t
      exact ⟨g, hg⟩
    · have hExp (t : ℝ) : Commute (NormedSpace.exp (t • X)) (compactGenerator R Z) := by
        obtain ⟨g, hg⟩ := h t
        change (R.toUnits (g : G) : A) = NormedSpace.exp (t • X) at hg
        rw [← hg]
        exact (R.mem_compactGeneratorCentralizer Z g).mp g.property
      have hd : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
        simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
      have hl := hd.mul_const (compactGenerator R Z)
      rw [show (fun t : ℝ => NormedSpace.exp (t • X) * compactGenerator R Z) =
        (fun t : ℝ => compactGenerator R Z * NormedSpace.exp (t • X)) from
          funext fun t => (hExp t).eq] at hl
      exact hl.unique (hd.const_mul (compactGenerator R Z))
  · rintro ⟨h, hc⟩ t
    obtain ⟨g, hg⟩ := h t
    have hgC : g ∈ R.compactGeneratorCentralizer Z :=
      (R.mem_compactGeneratorCentralizer Z g).mpr (hg.symm ▸ (hc.smul_left t).exp_left)
    exact ⟨⟨g, hgC⟩, hg⟩

/-- The centralizer as an actual real reductive subgroup of the ambient group. -/
def compactGeneratorCentralizerSubgroup :
    RealReductiveSubgroup R (R.compactGeneratorCentralizer Z) where
  group := R.compactGeneratorCentralizerGroup Z
  toUnits_eq := rfl
  dagger_eq := rfl
  lie_le _ h := ((R.mem_compactGeneratorCentralizer_lieAlgebra Z).mp h).1

theorem compactGeneratorCentralizer_range :
    LinearMap.range (R.compactGeneratorCentralizerSubgroup Z).lieInclusion.toLinearMap =
      LinearMap.ker (LieAlgebra.ad ℝ R.lieAlgebra (Z : R.lieAlgebra)) := by
  ext X
  rw [LinearMap.mem_range, LinearMap.mem_ker, LieAlgebra.ad_apply]
  have hCommute : ⁅(Z : R.lieAlgebra), X⁆ = 0 ↔ Commute (X : A) (compactGenerator R Z) := by
    rw [Subtype.ext_iff]
    change compactGenerator R Z * (X : A) - (X : A) * compactGenerator R Z = 0 ↔ _
    exact sub_eq_zero.trans ⟨Eq.symm, Eq.symm⟩
  rw [hCommute]
  constructor
  · rintro ⟨X, rfl⟩
    exact ((R.mem_compactGeneratorCentralizer_lieAlgebra Z).mp X.property).2
  · intro hX
    exact ⟨⟨X, (R.mem_compactGeneratorCentralizer_lieAlgebra Z).mpr ⟨X.property, hX⟩⟩, rfl⟩

end RealReductiveGroup

/-- The Lie algebra of the complexified compact centralizer is the kernel of the
adjoint action of the complexified generator. -/
def CompactGeneratorCentralizerStatement : Prop :=
  ∀ (A : Type u) [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] (G : Type v) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) (Z : R.realKAlgebra),
      LinearMap.range (R.compactGeneratorCentralizerSubgroup Z).complexInclusion.toLinearMap =
        LinearMap.ker (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)))

theorem compactGeneratorCentralizer : CompactGeneratorCentralizerStatement.{u, v} := by
  intro A _ _ _ _ _ G _ _ _ R Z
  change LinearMap.range ((R.compactGeneratorCentralizerSubgroup Z).lieInclusion.toLinearMap.baseChange ℂ) = _
  rw [show LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)) =
    (LieAlgebra.ad ℝ R.lieAlgebra (Z : R.lieAlgebra)).baseChange ℂ from
      LinearMap.ext (HarishChandra.ad_one_tmul_apply (Z : R.lieAlgebra)),
    BaseChangeEigenvectors.ker_baseChange,
    BaseChangeEigenvectors.range_baseChange_eq (R.compactGeneratorCentralizer_range Z)]

end Langlands.RealReductive
