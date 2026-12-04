import Langlands.Automorphic.DivisionMemberLocalComponentProof
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaData
import Langlands.TraceFormula.RestrictedTensor.RankOneOccurrenceCoefficients

/-! # The finite local coefficients used in the global zeta product -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj InnerProductSpace TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Automorphic.DivisionHeckeClass

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GodementJacquet Langlands.GodementJacquet.SimpleAlgebra
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization
open Langlands.TraceFormula.RestrictedTensor

variable {F A : Type} [Field F] [NumberField F] [Ring A] [Algebra F A] [FiniteDimensional F A]
  (p : FinitePlace F)

local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "Gp" => PlaceGroupPoints F G (Sum.inr p)
local notation "B" => FiniteCompletion F p ⊗[F] A
local notation "L₂" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)

private local instance algebraTop : TopologicalSpace B := moduleTopology (FiniteCompletion F p) B
private local instance algebraModuleTop : IsModuleTopology (FiniteCompletion F p) B := ⟨rfl⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- The local rank-one coefficient, read through the unit chart and extended by zero to
the whole scalar-extended algebra. -/
def memberRankOneZetaCoefficient (ρ : Representation ℂ Gp V) (ψ : Module.Dual ℂ V)
    (w : V) (x : B) : ℂ := by
  classical
  exact if hx : IsUnit x then ψ (ρ ((placeUnitChart p).symm hx.unit) w) else 0

variable (ρ : Representation ℂ
    (PlaceGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (Sum.inr p)) V)
  (ψ : Module.Dual ℂ V) (w : V)

theorem memberRankOneZetaCoefficient_nonunit {x : B} (hx : ¬IsUnit x) :
    memberRankOneZetaCoefficient p ρ ψ w x = 0 := by
  simp only [memberRankOneZetaCoefficient, dite_eq_right hx]

theorem memberRankOneZetaCoefficient_unit (u : Bˣ) :
    memberRankOneZetaCoefficient p ρ ψ w u.val = ψ (ρ ((placeUnitChart p).symm u) w) := by
  rw [memberRankOneZetaCoefficient, dite_eq_left u.isUnit, IsUnit.unit_of_val_units u.isUnit]

/-- The continuous chart from local points to units of the scalar-extended algebra. -/
abbrev memberZetaUnitChart : Gp ≃ₜ* Bˣ :=
  FiniteAlgebraUnits.PlaceChart.placeChart A p (AlgEquiv.refl : B ≃ₐ[FiniteCompletion F p] B)

private theorem mem_biSmooth_of_rankOne (hψw : ψ w = 1)
    (hRank : IsSmoothFiniteRank ρ (ψ.smulRight w)) :
    (fun g : Gp => ψ (ρ g w)) ∈ biSmoothMatrixCoefficients ρ := by
  obtain ⟨J, _, hw, hψ⟩ := exists_rankOne_fixed_pair (ρ := ρ) ψ w hψw hRank
  have hψ' : IsSmoothVector ρ.dual ψ := by
    refine ⟨J, ?_⟩
    change ∀ g : J.toSubgroup, ρ.dual g.val ψ = ψ
    intro g
    change ψ.comp (ρ g.val⁻¹) = ψ
    exact hψ g.val⁻¹ (J.inv_mem g.property)
  exact Submodule.subset_span ⟨⟨ψ, hψ'⟩, ⟨w, J, hw⟩, rfl⟩

/-- The extended coefficient belongs to the smooth coefficient space of the local
unit-group model and equals one on an open neighborhood of identity. -/
theorem memberRankOneZetaCoefficient_local (hψw : ψ w = 1)
    (hRank : IsSmoothFiniteRank ρ (ψ.smulRight w)) :
    let c := memberZetaUnitChart (A := A) p
    let f := memberRankOneZetaCoefficient p ρ ψ w
    f ∈ simpleCoefficients (ρ.comp c.symm.toMonoidHom) ∧
      ∀ᶠ u : Bˣ in 𝓝 1, f u.val = 1 := by
  let c := memberZetaUnitChart (A := A) p
  let f := memberRankOneZetaCoefficient p ρ ψ w
  have hf (u : Bˣ) : f u.val = ψ (ρ (c.symm u) w) := by
    simp only [f, c, memberZetaUnitChart, memberRankOneZetaCoefficient_unit, placeChart_refl_symm_apply]
  refine ⟨⟨?_, fun _ hx => memberRankOneZetaCoefficient_nonunit p ρ ψ w hx⟩, ?_⟩
  · have h := biSmoothMatrixCoefficients_comp ρ c.symm
      (mem_biSmooth_of_rankOne p ρ ψ w hψw hRank)
    exact (funext hf).symm ▸ h
  · obtain ⟨J, _, hw, _⟩ := exists_rankOne_fixed_pair (ρ := ρ) ψ w hψw hRank
    have hJ : ∀ᶠ u : Bˣ in 𝓝 1, c.symm u ∈ J :=
      (J.isOpen.preimage c.symm.continuous).mem_nhds (by simp)
    filter_upwards [hJ] with u hu
    have hfix : ρ (c.symm u) w = w := hw ⟨c.symm u, hu⟩
    exact (hf u).trans ((congrArg ψ hfix).trans hψw)

/-- An occurrence in the Hilbert summand makes the same local rank-one function a member
coefficient, with two vectors in the summand that are smooth at the place. -/
def DivisionMemberRankOneZetaCoefficientStatement (hG : IsConnectedReductive G) : Prop :=
  ∀ (T : Submodule ℂ L₂) [CompleteSpace T],
    ∀ hT : Langlands.Analysis.IsIrreducibleSubrepresentation
        (RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG) T,
      IsAdmissible ρ → ρ.IsIrreducible → ψ w = 1 → IsSmoothFiniteRank ρ (ψ.smulRight w) →
      ∀ j : V →ₗ[ℂ] T, j ≠ 0 →
        (∀ g v, j (ρ g v) = restrictAction (Rb F G hG) T hT.2.2.1
          (ofPlace F G (.inr p) g) (j v)) →
        memberRankOneZetaCoefficient p ρ ψ w ∈ memberCoefficients hG p T

local notation:max "RG" hG:max => RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2000000 in
/-- The Riesz realization of the rank-one coefficient, stated with the right regular
representation on `L²` itself. -/
private theorem exists_rankOne_vectors (hG : IsConnectedReductive G) (T : Submodule ℂ L₂)
    [CompleteSpace T]
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation (RG hG) T)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hψw : ψ w = 1)
    (hRank : IsSmoothFiniteRank ρ (ψ.smulRight w)) (j : V →ₗ[ℂ] T) (hj₀ : j ≠ 0)
    (hj : ∀ g v, j (ρ g v) = restrictAction (Rb F G hG) T hT.2.2.1
      (ofPlace F G (.inr p) g) (j v)) :
    ∃ (J : OpenSubgroup Gp) (y : T),
      (∀ g ∈ J, RG hG (ofPlace F G (Sum.inr p) g) (y : L₂) = (y : L₂) ∧
        RG hG (ofPlace F G (Sum.inr p) g) ((j w : T) : L₂) = ((j w : T) : L₂)) ∧
      ∀ g, ψ (ρ g w) = inner ℂ (y : L₂) (RG hG (ofPlace F G (Sum.inr p) g) ((j w : T) : L₂)) := by
  let π := restrictAction (αq F G hG p) T fun g x hx => hT.2.2.1 (ofPlace F G (Sum.inr p) g) x hx
  have hπval (g : Gp) (v : T) : ((π g v : T) : L₂) = RG hG (ofPlace F G (Sum.inr p) g) (v : L₂) :=
    canonicalL2BoundedRightAction_apply hG _ _
  have hπ (g : Gp) (x : T) : ‖π g x‖ = ‖x‖ := norm_Rb F G hG _ (x : L₂)
  have hRbval (a : AdelicGroupPoints F G) (v : T) :
      ((restrictAction (Rb F G hG) T hT.2.2.1 a v : T) : L₂) = Rb F G hG a (v : L₂) := rfl
  have hπb (g : Gp) (v : T) :
      ((π g v : T) : L₂) = Rb F G hG (ofPlace F G (Sum.inr p) g) (v : L₂) := rfl
  have hjπ : ∀ g v, j (ρ g v) = π g (j v) := fun g v =>
    Subtype.ext (((congrArg Subtype.val (hj g v)).trans (hRbval _ _)).trans (hπb g (j v)).symm)
  have hjinj := injective_of_isIrreducible π ρ hirr j hjπ hj₀
  obtain ⟨J, y, _, hfixed, hcoef⟩ := rankOneOccurrenceCoefficientRealization
    («μ» := (Measure.haar : Measure Gp)) (π := π) hρ j hjinj hjπ hπ ψ w hψw hRank
  refine ⟨J, y, fun g hg => ⟨(hπval g y).symm.trans (congrArg Subtype.val (hfixed g hg).1),
    (hπval g (j w)).symm.trans (congrArg Subtype.val (hfixed g hg).2)⟩, fun g => ?_⟩
  rw [hcoef g, Submodule.coe_inner, hπval]

-- Keep the unit group scheme opaque, so that unification compares its arguments.
set_option allowUnsafeReducibility true in
attribute [local irreducible] FiniteAlgebraUnits.groupScheme

private local instance rankOneUnitsAffine {k₀ C₀ : Type} [Field k₀] [Ring C₀] [Algebra k₀ C₀]
    {n : ℕ} (b : Module.Basis (Fin n) k₀ C₀) :
    IsAffine (FiniteAlgebraUnits.groupScheme b).X.left :=
  FiniteAlgebraUnits.groupScheme_isAffine b

private local instance rankOneUnitsSmooth {k₀ C₀ : Type} [Field k₀] [Ring C₀] [Algebra k₀ C₀]
    {n : ℕ} (b : Module.Basis (Fin n) k₀ C₀) :
    Smooth (FiniteAlgebraUnits.groupScheme b).X.hom :=
  FiniteAlgebraUnits.groupScheme_smooth b

/-- A vector fixed by the right translations of an open subgroup at the place is smooth there. -/
private theorem isPlaceSmooth_of_fixed (hG : IsConnectedReductive G) (J : OpenSubgroup Gp)
    (v : L₂) (h : ∀ g ∈ J, RG hG (ofPlace F G (Sum.inr p) g) v = v) : IsPlaceSmooth hG p v :=
  ⟨J.toSubgroup, J.isOpen, h⟩

/-- The extended rank-one function is the place coefficient of two vectors realizing it. -/
private theorem memberRankOneZetaCoefficient_eq_placeCoefficient (hG : IsConnectedReductive G)
    (y z : L₂) (hcoef : ∀ g, ψ (ρ g w) = inner ℂ y (RG hG (ofPlace F G (Sum.inr p) g) z)) :
    memberRankOneZetaCoefficient p ρ ψ w = placeCoefficient hG p y z := by
  funext x
  by_cases hx : IsUnit x
  · rw [memberRankOneZetaCoefficient, dite_eq_left hx, placeCoefficient_of_isUnit hG p y z hx]
    exact hcoef _
  · rw [memberRankOneZetaCoefficient_nonunit p ρ ψ w hx]
    unfold placeCoefficient
    rw [dite_eq_right hx]

/-- Membership in the member coefficients from two smooth vectors of the summand. -/
private theorem mem_memberCoefficients_of (hG : IsConnectedReductive G) (T : Submodule ℂ L₂)
    {f : B → ℂ} (y z : L₂) (hy : y ∈ T) (hz : z ∈ T) (hys : IsPlaceSmooth hG p y)
    (hzs : IsPlaceSmooth hG p z) (h : f = placeCoefficient hG p y z) :
    f ∈ memberCoefficients hG p T :=
  ⟨y, hy, z, hz, hys, hzs, h⟩

/-- The rank-one function is a member coefficient of an occurring summand. -/
private theorem memberRankOneZetaCoefficient_mem (hG : IsConnectedReductive G)
    (T : Submodule ℂ L₂) [CompleteSpace T]
    (hT : Langlands.Analysis.IsIrreducibleSubrepresentation (RG hG) T)
    (hρ : IsAdmissible ρ) (hirr : ρ.IsIrreducible) (hψw : ψ w = 1)
    (hRank : IsSmoothFiniteRank ρ (ψ.smulRight w)) (j : V →ₗ[ℂ] T) (hj₀ : j ≠ 0)
    (hj : ∀ g v, j (ρ g v) = restrictAction (Rb F G hG) T hT.2.2.1
      (ofPlace F G (.inr p) g) (j v)) :
    memberRankOneZetaCoefficient p ρ ψ w ∈ memberCoefficients hG p T := by
  obtain ⟨J, y, hfixed, hcoef⟩ :=
    exists_rankOne_vectors p ρ ψ w hG T hT hρ hirr hψw hRank j hj₀ hj
  exact mem_memberCoefficients_of p hG T _ _ y.property (j w).property
    (isPlaceSmooth_of_fixed p hG J _ fun g hg => (hfixed g hg).1)
    (isPlaceSmooth_of_fixed p hG J _ fun g hg => (hfixed g hg).2)
    (memberRankOneZetaCoefficient_eq_placeCoefficient p ρ ψ w hG _ _ hcoef)

/-- Apply Riesz realization on the finite-dimensional fixed space of the occurrence. -/
theorem divisionMemberRankOneZetaCoefficient (hG : IsConnectedReductive G) :
    DivisionMemberRankOneZetaCoefficientStatement p ρ ψ w hG :=
  fun T _ hT hρ hirr hψw hRank j hj₀ hj =>
    memberRankOneZetaCoefficient_mem p ρ ψ w hG T hT hρ hirr hψw hRank j hj₀ hj

end Langlands.Automorphic.DivisionHeckeClass
