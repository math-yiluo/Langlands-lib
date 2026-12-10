import Langlands.Representation.RealReductive.CompactCartan
import Langlands.Representation.RealReductive.ZeroReductiveWeylDiscriminant

/-! # Cartan subalgebras after removing the split centre -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem mem_cartan_of_mem_lieSplitComponent (hh : R.IsCartanSubalgebra h)
    {X : R.lieAlgebra} (hX : X ∈ R.lieSplitComponent) : X ∈ h := by
  rw [← hh.self_normalizing]
  apply (h.mem_normalizer_iff X).mpr
  intro Y _
  have hBracket : ⁅X, Y⁆ = 0 :=
    Subtype.ext (sub_eq_zero.mpr (R.commute_of_mem_lieSplitComponent hX Y).eq)
  rw [hBracket]
  exact h.zero_mem

/-- In an elliptic Cartan, the symmetric part of the Cartan is the central split Lie algebra. -/
theorem lieSplitComponent_eq_cartan_inf_pSpace (hh : R.IsEllipticCartan h) :
    R.lieSplitComponent = h.toSubmodule ⊓ R.pSpace := by
  apply Submodule.eq_of_le_of_finrank_le
  · intro X hX
    exact ⟨R.mem_cartan_of_mem_lieSplitComponent hh.1.1 hX, (R.mem_lieSplitComponent.mp hX).1⟩
  · exact Nat.sub_eq_zero_iff_le.mp hh.2

/-- Intersect a Lie subalgebra with `⁰𝔤`, viewed as a Lie subalgebra of `⁰𝔤`. -/
def zeroCartanSubalgebra (hI : R.IsInnerType) (h : LieSubalgebra ℝ R.lieAlgebra) :
    LieSubalgebra ℝ (R.zeroReductive hI).lieAlgebra :=
  h.comap (R.zeroLieInclusion hI)

/-- The inclusion from the Cartan in `⁰𝔤` into the Cartan in `𝔤`. -/
def zeroCartanInclusion (hI : R.IsInnerType) (h : LieSubalgebra ℝ R.lieAlgebra) :
    R.zeroCartanSubalgebra hI h →ₗ⁅ℝ⁆ h where
  toFun X := ⟨R.zeroLieInclusion hI X, X.property⟩
  map_add' X Y := Subtype.ext ((R.zeroLieInclusion hI).map_add X Y)
  map_smul' t X := Subtype.ext ((R.zeroLieInclusion hI).map_smul t X)
  map_lie' {_ _} := Subtype.ext ((R.zeroLieInclusion hI).map_lie _ _)

private theorem lieZeroProjection_mem_zeroCartanSubalgebra (hI : R.IsInnerType)
    (hh : R.IsCartanSubalgebra h) {Y : R.lieAlgebra} (hY : Y ∈ h) :
    R.lieZeroProjection hI Y ∈ R.zeroCartanSubalgebra hI h := by
  change R.zeroLieInclusion hI (R.lieZeroProjection hI Y) ∈ h
  rw [eq_sub_of_add_eq (R.zeroLieInclusion_lieZeroProjection_add hI Y)]
  exact h.sub_mem hY (R.mem_cartan_of_mem_lieSplitComponent hh (R.lieSplitProjection Y).property)

/-- The intersection of a Cartan with `⁰𝔤` is a Cartan subalgebra there. -/
theorem isCartanSubalgebra_zeroCartanSubalgebra (hI : R.IsInnerType)
    (hh : R.IsCartanSubalgebra h) :
    (R.zeroReductive hI).IsCartanSubalgebra (R.zeroCartanSubalgebra hI h) := by
  let : LieRing.IsNilpotent h := hh.nilpotent
  constructor
  · have hinj : Function.Injective (R.zeroCartanInclusion hI h) :=
      fun _ _ he => Subtype.ext (R.zeroLieInclusion_injective hI (congrArg Subtype.val he))
    exact hinj.lieAlgebra_isNilpotent
  · apply le_antisymm ?_ (LieSubalgebra.le_normalizer _)
    intro X hX
    change R.zeroLieInclusion hI X ∈ h
    rw [← hh.self_normalizing]
    apply (h.mem_normalizer_iff _).mpr
    intro Y hY
    have hbracket :=
      ((R.zeroCartanSubalgebra hI h).mem_normalizer_iff X).mp hX _
        (R.lieZeroProjection_mem_zeroCartanSubalgebra hI hh hY)
    change R.zeroLieInclusion hI ⁅X, R.lieZeroProjection hI Y⁆ ∈ h at hbracket
    rw [(R.zeroLieInclusion hI).map_lie] at hbracket
    have hsplit : ⁅R.zeroLieInclusion hI X, (R.lieSplitProjection Y : R.lieAlgebra)⁆ = 0 :=
      Subtype.ext (sub_eq_zero.mpr
        (R.commute_of_mem_lieSplitComponent (R.lieSplitProjection Y).property
          (R.zeroLieInclusion hI X)).symm.eq)
    rw [← R.zeroLieInclusion_lieZeroProjection_add hI Y, lie_add, hsplit, add_zero]
    exact hbracket

/-- An elliptic Cartan in `𝔤` becomes a compact Cartan in `⁰𝔤`. -/
theorem isCompactCartan_zeroCartanSubalgebra (hI : R.IsInnerType) (hh : R.IsEllipticCartan h) :
    (R.zeroReductive hI).IsCompactCartan (R.zeroCartanSubalgebra hI h) := by
  refine ⟨R.isCartanSubalgebra_zeroCartanSubalgebra hI hh.1.1, ?_⟩
  intro X hX
  let S := R.zeroReductive hI
  let Y := R.zeroLieInclusion hI X
  have hY : Y ∈ h := hX
  have hθ : R.lieCartan Y ∈ h := by
    change R.lieCartan Y ∈ h.toSubmodule
    rw [← hh.1.2]
    exact ⟨Y, hY, rfl⟩
  have hdagger : R.zeroLieInclusion hI (S.daggerLie X) = -R.lieCartan Y := by
    apply Subtype.ext
    change R.dagger (X : A) = -((R.lieCartan Y : R.lieAlgebra) : A)
    rw [R.coe_lieCartan, neg_neg]
    rfl
  let Z := R.zeroLieInclusion hI (X + S.daggerLie X)
  have hZh : Z ∈ h := by
    dsimp only [Z]
    rw [map_add, hdagger]
    exact h.add_mem hY (h.neg_mem hθ)
  have hZp : Z ∈ R.pSpace := by
    apply R.mem_pSpace.mpr
    change R.dagger ((X : A) + R.dagger (X : A)) = (X : A) + R.dagger (X : A)
    rw [R.dagger.apply_add, R.dagger.apply_apply, add_comm]
  have hZ0 := R.eq_zero_of_mem_lieSplitComponent_of_mem_lieZeroGroup hI
    (show Z ∈ R.lieSplitComponent from R.lieSplitComponent_eq_cartan_inf_pSpace hh ▸ ⟨hZh, hZp⟩)
    (R.zeroLieInclusion_mem_lieZeroGroup hI (X + S.daggerLie X))
  have hsum : (X : A) + R.dagger (X : A) = 0 :=
    congrArg (fun Z : R.lieAlgebra => (Z : A)) hZ0
  apply S.mem_realKAlgebra.mpr
  exact eq_neg_of_add_eq_zero_right hsum

private theorem zeroLieInclusion_adjoint (hI : R.IsInnerType) (g : R.zeroGroup)
    (X : (R.zeroReductive hI).lieAlgebra) :
    R.zeroLieInclusion hI ((R.zeroReductive hI).adjoint g X) =
      R.adjoint (g : G) (R.zeroLieInclusion hI X) := by
  apply Subtype.ext
  simp only [coe_zeroLieInclusion, coe_adjoint_apply, zeroReductive_toUnits_apply]

/-- The compact Cartan subgroup in `⁰G` is the part of the original Cartan subgroup lying in
the identity component of `⁰G`. -/
theorem compactCartanSubgroup_zeroCartanSubalgebra (hI : R.IsInnerType)
    (hh : R.IsCartanSubalgebra h) :
    (R.zeroReductive hI).compactCartanSubgroup (R.zeroCartanSubalgebra hI h) =
      R.cartanSubgroup h ⊓ Subgroup.connectedComponentOfOne R.zeroGroup := by
  ext g
  rw [(R.zeroReductive hI).mem_compactCartanSubgroup, Subgroup.mem_inf, R.mem_cartanSubgroup]
  constructor
  · rintro ⟨hcomponent, hAd⟩
    refine ⟨fun X hX => ?_, hcomponent⟩
    have hZero := congrArg (R.zeroLieInclusion hI) <|
      hAd (R.lieZeroProjection hI X) (R.lieZeroProjection_mem_zeroCartanSubalgebra hI hh hX)
    rw [R.zeroLieInclusion_adjoint] at hZero
    rw [← R.zeroLieInclusion_lieZeroProjection_add hI X, map_add, hZero,
      R.adjoint_eq_self_of_mem_lieSplitComponent hI (g : G) (R.lieSplitProjection X).property]
  · rintro ⟨hAd, hcomponent⟩
    refine ⟨hcomponent, fun X hX => R.zeroLieInclusion_injective hI ?_⟩
    rw [R.zeroLieInclusion_adjoint]
    exact hAd _ hX

end Langlands.RealReductive.RealReductiveGroup
