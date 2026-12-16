import Langlands.Global.HermitianNullDiagonal
import Langlands.Global.HermitianRadicalReduction
import Langlands.Global.LeftCosetDyadicCover

/-! # Finite additive domains for null-vector translations -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel


open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal
open LeftCosetSpace

/-- A measurable choice of representatives for rational translations,
with positive finite mass. -/
structure IsFiniteAddTransversal {G : Type*} [AddGroup G] [MeasurableSpace G]
    (Γ : AddSubgroup G) (μ : Measure G) (U : Set G) : Prop where
  measurable : MeasurableSet U
  unique : ∀ x : G, ∃! γ : Γ, (γ : G) + x ∈ U
  finite : μ U ≠ ∞
  positive : μ U ≠ 0

theorem exists_finiteAddTransversal_of_compact {G : Type*} [AddGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (Γ : AddSubgroup G) (hΓ : IsDiscrete (Γ : Set G))
    (μ : Measure G) [μ.IsAddHaarMeasure] {C : Set G} (hC : IsCompact C)
    (hc : ∀ x : G, ∃ γ : Γ, (γ : G) + x ∈ C) : ∃ U, IsFiniteAddTransversal Γ μ U := by
  let : MeasurableSpace (Multiplicative G) := ‹MeasurableSpace G›
  let : BorelSpace (Multiplicative G) := ‹BorelSpace G›
  let : SecondCountableTopology (Multiplicative G) := ‹SecondCountableTopology G›
  let : T2Space (Multiplicative G) := ‹T2Space G›
  let ν : Measure (Multiplicative G) := μ
  let : ν.IsHaarMeasure :=
    { toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts μ)
      toIsOpenPosMeasure := inferInstanceAs (IsOpenPosMeasure μ)
      map_mul_left_eq_self := IsAddLeftInvariant.map_add_left_eq_self (μ := μ) }
  have hd : IsDiscrete (Γ.toSubgroup : Set (Multiplicative G)) := hΓ
  have hh : HasDyadicCover Γ.toSubgroup := hasDyadicCover_of_compact Γ.toSubgroup
    (C := C) hC hc
  have := countable_of_isDiscrete _ hd
  let U := fundamentalDomain (H := Multiplicative G) Γ.toSubgroup hd
  have hpos := (isFundamentalDomain Γ.toSubgroup hd ν).measure_ne_zero (NeZero.ne ν)
  exact ⟨U,measurableSet_fundamentalDomain Γ.toSubgroup hd,
    fundamentalDomain_unique _ hd,(hh.finite_mass _ hd ν).1,hpos⟩

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
local notation "P" => (A × Bf)
local notation "J" => adelicFrameSkew σ
local notation "Λ" => AddMonoidHom.range (frameShiftDiagonal (B := B))
local notation "Ω" => AddMonoidHom.range (frameSkewDiagonal σ)

theorem isDiscrete_frameShiftDiagonal : IsDiscrete (Λ : Set P) := by
  rw [SetLike.isDiscrete_iff_discreteTopology]
  have := discrete_frameLattice (B := B)
  let f : P → Z := fun z => ((z.1,0,0),(z.2,0,0))
  have hf : Continuous f := by unfold f; fun_prop
  have hm (γ : Λ) : f γ.val ∈ frameLattice B := by
    obtain ⟨_,x,rfl⟩ := γ
    exact ⟨(x,0,0),by simp [frameDiagonal,frameExtension]; rfl⟩
  apply DiscreteTopology.of_continuous_injective (f := fun γ : Λ => (⟨_,hm γ⟩ : frameLattice B))
  · exact (hf.comp continuous_subtype_val).subtype_mk _
  · intro x y h
    exact Subtype.ext (Prod.ext (congrArg (fun z => z.val.1.1) h)
      (congrArg (fun z => z.val.2.1) h))

theorem isDiscrete_frameSkewDiagonal : IsDiscrete (Ω : Set J) := by
  rw [SetLike.isDiscrete_iff_discreteTopology]
  have := SetLike.isDiscrete_iff_discreteTopology.mp (isDiscrete_frameShiftDiagonal (B := B))
  let f : J → P := fun z => (z.1.val,z.2.val)
  have hf : Continuous f := by unfold f; fun_prop
  have hm (γ : Ω) : f γ.val ∈ Λ := by
    obtain ⟨_,x,rfl⟩ := γ
    exact ⟨x.val,rfl⟩
  apply DiscreteTopology.of_continuous_injective (f := fun γ : Ω => (⟨_,hm γ⟩ : Λ))
  · exact (hf.comp continuous_subtype_val).subtype_mk _
  · intro x y h
    exact Subtype.ext (Prod.ext (Subtype.ext (congrArg (fun z => z.val.1) h))
      (Subtype.ext (congrArg (fun z => z.val.2) h)))

theorem exists_frameShiftTransversal (μ : Measure P) [μ.IsAddHaarMeasure] :
    ∃ U, IsFiniteAddTransversal Λ μ U := by
  obtain ⟨C,D,hC,hD,h⟩ := hasCompactAdditiveReduction (B := B)
  apply exists_finiteAddTransversal_of_compact Λ isDiscrete_frameShiftDiagonal μ (hC.prod hD)
  intro x
  obtain ⟨z,hz,hz'⟩ := h x.1 x.2
  refine ⟨⟨frameShiftDiagonal z,z,rfl⟩,?_⟩
  rw [add_comm]
  exact ⟨hz,hz'⟩

theorem exists_frameSkewTransversal (μ : Measure J) [μ.IsAddHaarMeasure] :
    ∃ U, IsFiniteAddTransversal Ω μ U := by
  have := secondCountable_adelicFrameSkew σ
  have := borel_adelicFrameSkew σ
  obtain ⟨C,D,hC,hD,h⟩ := compact_radical_middle σ 0
    (isCompact_singleton (x := (0:A))) (isCompact_singleton (x := (0:Bf)))
  have hc := (isClosed_frameSkew S).isClosedEmbedding_subtypeVal.isCompact_preimage hC
  have hd := (isClosed_frameSkew W).isClosedEmbedding_subtypeVal.isCompact_preimage hD
  apply exists_finiteAddTransversal_of_compact Ω (isDiscrete_frameSkewDiagonal σ) μ (hc.prod hd)
  intro x
  have hr : S x.1.val = -x.1.val := x.1.property
  have hf : W x.2.val = -x.2.val := x.2.property
  obtain ⟨z,hz,hu,hv⟩ := h 0 x.1.val 0 x.2.val rfl rfl (by simp [hr]) (by simp [hf])
  let s : frameSkew σ := ⟨z,hz⟩
  refine ⟨⟨frameSkewDiagonal σ s,s,rfl⟩,?_⟩
  rw [add_comm]
  exact ⟨hu,hv⟩

end Langlands.Global.WeilSiegel
