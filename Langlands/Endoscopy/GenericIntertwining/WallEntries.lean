import Langlands.Endoscopy.GenericIntertwining.WallStep
import Langlands.Endoscopy.GenericIntertwining.IntegralLevi
import Langlands.GroupScheme.Dynamic.OppositeCellContraction

/-! # Integral entry charts for the chosen wall lift -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable HarmonicAnalysis

universe u

namespace RootEntries

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] {m : ℕ}

/-- Use the same ring of integers in each scalar position, with arbitrary scalar Haar measure. -/
def integral (μ₀ : AdditiveHaarMeasure k) (n : Root m → ℕ) : RootEntries m k where
  scalar := μ₀
  count := n
  test _ _ := 𝒪[k]
  compact _ _ := IsNonarchimedeanLocalField.isCompact_closedBall k 1
  isOpen _ _ := (ValuativeRel.valuation k).isOpen_integer
  nonempty _ _ := ⟨0, (𝒪[k]).zero_mem⟩

omit [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] in
theorem integer_set : (𝒪[k] : Set k) = Set.range (algebraMap ↥𝒪[k] k) := by
  ext x
  exact ⟨fun h => ⟨⟨x,h⟩, rfl⟩, fun ⟨y, hy⟩ => hy ▸ y.property⟩

end RootEntries

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G} {m : ℕ}

/-- The cocharacters on the chosen torus lift through a common commutative
integral group. Agreement of the levels is needed only on their radicals. -/
structure CompactModel.IntegralLift (C : CompactModel i) where
  M : IntegralModel ↥𝒪[k] k G
  smooth : Smooth M.group.X.hom
  torus : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[k]))
  inclusion : torus.toGrp ⟶ M.group
  extendsOn : ∀ χ, OnTorus i χ → ∃ t : (Gm (Spec (CommRingCat.of ↥𝒪[k]))).toGrp ⟶ torus.toGrp,
    M.genericCocharacter (t ≫ inclusion) = χ
  level : ∀ χ, OnTorus i χ → ∀ x ∈ radical χ, x ∈ C.K ↔ x ∈ M.integralPoints

namespace WallData.ChosenLift

variable {Z : WallData i m} (b : ChosenLift Z)

/-- The level on the actual inversion subgroup of the wall lift. -/
abbrev levelSet : Set (complement b.w) :=
  {x | ((x : (datum b.ξ).N) : Γ) ∈ Z.model.K}

omit [LocallyOfFiniteType G.X.hom] in
/-- The homogeneous chart on the inner radical transfers to the inversion
subgroup, preserving the embedded point and hence the level test. -/
theorem nonempty_chart (T : Z.model.IntegralLift) :
    Nonempty (IntegralChart k (complement b.w) b.levelSet) := by
  have : Smooth T.M.group.X.hom := T.smooth
  obtain ⟨ν, hν⟩ := T.extendsOn Z.larger ⟨_, rfl⟩
  obtain ⟨χ, hχ⟩ := T.extendsOn b.ξ b.torus
  have h := IntegralChart.nonempty_centralizer T.M (ν ≫ T.inclusion) (χ ≫ T.inclusion)
    (Dynamic.range_comp_le_centralizer_comp T.inclusion χ ν)
  rw [hν, hχ] at h
  obtain ⟨q⟩ := h
  exact ⟨q.transport (innerTransport b.mem b.target).symm
    (fun x => T.level b.ξ b.torus x.val.val x.property)⟩

/-- Choose one chart before counting the scalar positions in the wall. -/
def integralChart (T : Z.model.IntegralLift) : IntegralChart k (complement b.w) b.levelSet :=
  Classical.choice (b.nonempty_chart T)

variable [MeasurableSpace k] [BorelSpace k]

/-- A compatible count at the single crossed label suffices to supply the
entry chart used in `ChosenLift.step`. -/
def entries (T : Z.model.IntegralLift) (μ₀ : AdditiveHaarMeasure k) (n : Root m → ℕ)
    (hn : n Z.label = (b.integralChart T).n) :
    EntryChart (RootEntries.integral μ₀ n) {Z.label} b.w Z.model.K := by
  let C := RootEntries.integral μ₀ n
  let q := b.integralChart T
  let I : Finset (Root m) := {Z.label}
  have hc : Fintype.card (C.Slot I) = Fintype.card (Fin q.n) := by
    rw [Fintype.card_sigma, Fintype.card_fin]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort (f := fun r => C.count r)]
    simp only [I, Finset.sum_singleton]
    exact hn
  let σ := Fintype.equivOfCardEq hc
  exact ⟨q.triangular C I σ, q.triangular_level C I σ (fun _ => RootEntries.integer_set)⟩

end WallData.ChosenLift
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining
