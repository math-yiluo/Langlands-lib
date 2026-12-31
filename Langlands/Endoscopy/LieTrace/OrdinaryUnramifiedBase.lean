import Langlands.Endoscopy.Weighted.UnitBaseTransfer
import Langlands.Endoscopy.LieTrace.OrdinaryModelNormalization

/-! # An unramified toral point suffices for regular base normalization -/

noncomputable section
namespace Langlands.Endoscopy
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.GeometricLie
open Nonstandard LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  Weighted.GeometricLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 13000

namespace Weighted
universe u v w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum} {S : Set D.I}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {Z : ToralPoint D (SeparableClosure F)}
    {b : RegularParameter π ρ S}
local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F Ω

/-- Unramified toral coordinates, integral on the entire character lattice
and units at every ambient root. -/
structure ToralPoint.UnramifiedRegular (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (Z : ToralPoint D (SeparableClosure F)) : Prop where
  unramified : ∀ χ, Z χ ∈ inertiaFixedField F
  integral : ∀ χ, 0 ≤ LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z χ)
  unit : ∀ i, LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z (D.datum.root i)) = 0

theorem ToralPoint.UnramifiedRegular.regular (h : ToralPoint.UnramifiedRegular F Z) :
    ToralRegular Z := by
  intro i hi
  have hu := h.unit i
  rw [hi, AddValuation.map_zero] at hu
  simp at hu

namespace LocalLieFamily
variable (U : LocalLieFamily C e)

/-- Unramifiedness of the point itself permits descent of the integral orbit
without a hypothesis on the characteristic of the ground field. -/
theorem integralOrbit_of_unramifiedRegular (h : U.Integral) (A : C.ToralModel)
    (hz : toralOrbit S Z = b.val) (hr : ToralPoint.UnramifiedRegular F Z) :
    RationalLie.IntegralOrbit A.levi (U.y b) ∧ lieDiscriminantFactor F (U.y b) = 1 := by
  have hu : ∀ i ∈ S, ν (Z (D.datum.root i)) = 0 := fun i _ => hr.unit i
  obtain ⟨x, hx, hi, hd⟩ := U.pinned_diagonalizer hz hu hr.unramified
  obtain ⟨g, hg, hg'⟩ := exists_unramified_integral_defects A.levi hi fun σ =>
    U.unitSteps_le h A (hd σ)
  have hdiag : C.Diagonalizes (U.y b) Z (towerPoint Ω C.M g) := hg.symm ▸ hx
  have h₀ := hx.unit_discriminant hr.regular hu
  refine ⟨A.integralOrbit_of_unramified hr.regular h₀
    ⟨g, hdiag, A.diagonal_mem hdiag hr.integral, hg'⟩, ?_⟩
  rw [lieDiscriminantFactor, LocalField.residueNormalizedAbsoluteValue_of_ord_eq F
    (n := 0) (by simpa using h₀), neg_zero, zpow_zero, Real.sqrt_one]

end LocalLieFamily
end Weighted

namespace LieTrace
open GroupScheme.Lie LocalDuality TransferFactor LieKernel OrdinaryContext
open scoped LieKernel.Instances

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H}
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F]

namespace OrdinaryContext.RowModels

open Nonstandard Nonstandard.PrescribedDiagrams.Realization Langlands.Ngo.PointedDatum

variable {Γ : Type} [Group Γ] [Finite Γ] [TopologicalSpace Γ]
  {ρG : Γ →* basedAutomorphisms (pinningDatum C.pinS).datum (pinningDatum C.pinS).base}
  {d : Langlands.Ngo.PointedDatum (pinningDatum C.pinS) ρG}
  {π : UnramifiedQuotient F Γ} {φ : SeparableClosure F ≃ₐ[F] K}
  {hd : RealizesPointed (C := C) d π φ} {hp : C.HasPinnedDualGroups}
  {M : IntegralModel ↥𝒪[F] F G} {N : IntegralModel ↥𝒪[F] F H}
  {hM : IsReductive M.group} {hN : IsReductive N.group}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters (pinningDatum C.pinS)}
  {es : Unit → V ≃ₗ[ℝ] RealCocharacters d.H}
  (R : RowModels hd hp hM hN e es)

local notation "Ω" => SeparableClosure F

/-- An equivariant unramified point with unit root values supplies a
parameter for normalization, even when the parameter action is twisted. -/
theorem regularBase_of_unramified {Z : ToralPoint (pinningDatum C.pinS) (SeparableClosure F)}
    (hr : ToralPoint.UnramifiedRegular F Z)
    (hf : ∀ (σ : Gal(Ω/F)) χ, σ (Z χ) = Z ((d.parameterAction (π.proj σ)).weightEquiv χ)) :
    R.RegularBase := by
  have hfixed (σ : Gal(Ω/F)) : (toralOrbit d.rootSet Z).IsFixedBy
      (d.parameterAction (π.proj σ)).weightEquiv (galoisValues σ) := by
    have hfix : (toralOrbit (D := d.H) Set.univ Z).IsFixedBy
        (d.endoscopicAction (π.proj σ)).weightEquiv (galoisValues σ) := by
      refine isFixedBy_toralOrbit_of (fun w hw => conj_mem_leviWeyl _
        (Set.image_univ_of_surjective (Equiv.surjective _)) hw) ?_
      rw [d.endoscopic_weight]
      refine congrArg (toralOrbit (D := d.H) Set.univ) (LinearMap.ext fun χ => ?_)
      change σ (Z ((d.parameterAction (π.proj σ)).weightEquiv.symm χ)) = Z χ
      rw [hf, LinearEquiv.apply_symm_apply]
    rw [d.endoscopic_weight] at hfix
    intro W hW
    exact d.restriction.orbit_eq_iff.mp (hfix W (d.restriction.orbit_eq_iff.mpr hW))
  let c : RegularParameter π d.parameterAction d.rootSet :=
    ⟨toralOrbit d.rootSet Z, ⟨Z, rfl, hr.regular⟩, hfixed⟩
  let b := d.ambientImage c
  have hz : toralOrbit Set.univ Z = b.val := d.ambientImage_projects c Z rfl
  have hi : R.U.Integral := R.good.1.integral
  obtain ⟨A⟩ := R.ambient.levi.exists_toralModel hi.pinning
  obtain ⟨ho, hd⟩ := R.U.integralOrbit_of_unramifiedRegular hi A hz hr
  obtain ⟨g, hg⟩ := ho.exists_mem
  have hg' : Lie.targetMapLinear R.ambient.levi.i F (g • R.U.y b) ∈
      RationalLie.lattice R.ambient.levi.B :=
    (A.inclusion.mem_lieLattice_iff A.closed
      ((GenericLie.equiv ↥𝒪[F] R.ambient.levi.M).symm (g • R.U.y b))).mp hg
  rw [target_smul] at hg'
  refine ⟨c, rationalPoints.map R.ambient.levi.i g, hg', ?_⟩
  have he : R.U.ambientBase (d.ambientImage c) = R.U.y b := FullLevi.targetMapLinear_id (R.U.y b)
  rw [he]
  exact hd

end OrdinaryContext.RowModels
end LieTrace
end Langlands.Endoscopy
