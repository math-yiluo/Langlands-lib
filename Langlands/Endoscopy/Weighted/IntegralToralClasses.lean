import Langlands.Endoscopy.Weighted.IntegralDiagonalization
import Langlands.Endoscopy.Weighted.TransverseRootConstruction
import Langlands.Endoscopy.Weighted.ToralClasses

/-! # Integral toral conjugation of all Levi representatives -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open RationalLie GeometricLie InvariantFrame
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {D : BasedDatum} {S : Set D.I} {Γ : Type v} [Group Γ] [Finite Γ]
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {C : LocalLevi π ρ S}
    {Z : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F
local notation "ordK" => LocalField.algebraicExtensionAddValuation F K

namespace LocalLevi
attribute [local instance] Facet.affineBaseChange
variable {x : Space C.M} {m : Points (SeparableClosure F) C.M}

/-- A geometric diagonalization computes the rational Levi discriminant
as the product over the absolute Levi roots. -/
theorem Diagonalizes.discriminant (h : C.Diagonalizes x Z m) (hr : ToralRegular Z) :
    algebraMap F K (lieDiscriminant F x) = Z.productOn S := by
  obtain ⟨ξ, ht, he⟩ := h
  refine Eq.trans (discriminant_extend C.M K x).symm ?_
  refine Eq.trans (discriminant_adjoint C.M K m (extend K C.M x).val).symm ?_
  rw [he]
  refine Eq.trans (congrArg (lieDiscriminant K)
    (Lie.kernelBaseChangeLinearEquiv_target F K K C.P.inclusion (Additive.ofMul ξ)).symm) ?_
  refine Eq.trans (LeviDiscriminant.lieDiscriminant_lieEquiv (Lie.kernelBaseChangeLieEquiv F K C.M)
    (toralVector C.P.toSplitPinning ξ)) ?_
  let p := C.P.toSplitPinning
  let := Fintype.ofFinite p.rootIndex
  let := Fintype.ofFinite S
  refine (discriminant_toral _ p ht (C.L.regular hr)).trans ?_
  change C.L.coordinates Z (∏ j, toralLinear K (p.rootDatum.root j)) =
    ∏ j : S, Z (D.datum.root j.val)
  rw [map_prod]
  refine Fintype.prod_equiv C.L.index _ _ fun j => ?_
  exact (congrArg (fun χ => C.L.coordinates Z (toralLinear K χ)) (C.L.root j).symm).trans
    (C.L.coordinates_apply Z _)

private theorem ord_zero_of_geometric {a : F} (ha : ordK (algebraMap F K a) = 0) :
    FML.ord F a = 0 := by
  have h0 : a ≠ 0 := by
    intro h
    rw [h, map_zero, AddValuation.map_zero] at ha
    simp at ha
  obtain ⟨n, hn⟩ : ∃ n : ℤ, FML.ord F a = (n : WithTop ℤ) := ⟨_, FML.ord_of_ne_zero F h0⟩
  rw [LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K hn,
    ← WithTop.coe_zero, WithTop.coe_inj] at ha
  have hn' : n = 0 := by exact_mod_cast ha
  rw [hn, hn', WithTop.coe_zero]

theorem Diagonalizes.unit_discriminant (h : C.Diagonalizes x Z m) (hr : ToralRegular Z)
    (hs : ∀ j ∈ S, ordK (Z (D.datum.root j)) = 0) :
    FML.ord F (lieDiscriminant F x) = 0 := by
  apply ord_zero_of_geometric
  rw [h.discriminant hr]
  have hu := Z.productOn_compl_unit (F := F) Sᶜ (fun j hj => hs j (by simpa using hj))
  rwa [compl_compl] at hu

/-- The inverse integral diagonalizer moves the pinned ambient vector to
the original rational Lie vector. -/
theorem IntegralDiagonalizes.conjugate (h : C.IntegralDiagonalizes x Z m) :
    C.IntegralToralConjugate Z (Lie.targetMapLinear C.i F x) := by
  obtain ⟨⟨ξ, ht, he⟩, hm⟩ := h
  have := C.isAffineHom_ambientTorus
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let ξQ : lieKernel C.Q.toSplitPinning.torus.toGrp K :=
    Lie.targetMap (B.map (CommGroupScheme.groupHom C.torus.hom)) K ξ
  refine ⟨ξQ, m⁻¹, ?_, ?_, ?_⟩
  · intro ψ
    obtain ⟨χ, rfl⟩ := C.A.weight.surjective ψ
    rw [C.A.coordinates_apply, ← C.L.coordinates_apply Z χ, ht, ← C.lattice,
      Lie.characterValue_comp]
    rfl
  · rw [GrpObj.inv_comp]
    exact (latticeFixer C.B).inv_mem hm
  · rw [movedLie_apply, GrpObj.inv_comp, inv_smul_eq_iff]
    change _ = adjoint C.G K (m ≫ C.i.hom.hom)
      (C.G.lieKernelMapLinear (Algebra.ofId F K) (Lie.targetMapLinear C.i F x))
    rw [lieKernelMapLinear_targetMapLinear, ← lieKernelHomLinear_adjoint]
    refine Eq.trans ?_ (congrArg (Lie.targetMapLinear C.i K) he).symm
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp,
      ← Lie.kernelBaseChangeLinearEquiv_target F K K, C.commutes,
      Functor.map_comp, Lie.targetMapLinear_comp, LinearMap.comp_apply]
    rfl

end LocalLevi

namespace LocalLieFamily
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e) {b : RegularParameter π ρ S}

/-- The representative in the Levi at the given rational translate in
the Iwasawa integral, before applying the ambient embedding. -/
def leviTranslate (b : RegularParameter π ρ S) (c : LeviClasses (U.y b))
    (n : rationalPoints C.M) : Space C.M :=
  n⁻¹ • U.leviPoint b c

theorem leviTranslate_image (c : LeviClasses (U.y b)) (n : rationalPoints C.M) :
    Lie.targetMapLinear C.i F (U.leviTranslate b c n) =
      (rationalAdjoint C.G).smul (rationalPoints.map C.i n)⁻¹ ((U.family.data b).point c) := by
  rw [leviTranslate, GeometricLie.target_smul, map_inv]
  rfl

theorem leviTranslate_diagonalizes (hz : toralOrbit S Z = b.val)
    (c : LeviClasses (U.y b)) (n : rationalPoints C.M) :
    ∃ m, C.Diagonalizes (U.leviTranslate b c n) Z m := by
  obtain ⟨m, hm⟩ := U.diagonalizes b c hz
  exact ⟨_, hm.transport (extend_smul K C.M n⁻¹ (U.leviPoint b c)).symm⟩

theorem integralToralConjugates (hc : C.Integral) (hz : toralOrbit S Z = b.val)
    (hs : ∀ j ∈ S, ordK (Z (D.datum.root j)) = 0) : U.IntegralToralConjugates b Z := by
  intro c n z h
  have he : Lie.targetMapLinear C.i F (U.leviTranslate b c n) = z := U.leviTranslate_image c n
  obtain ⟨m, ht⟩ := U.leviTranslate_diagonalizes hz c n
  have hr := toralRegular_of_toralOrbit b hz
  obtain ⟨k, hk⟩ := ht.integral hc hr (he.symm ▸ h) (ht.unit_discriminant hr hs)
  rw [← he]
  exact hk.conjugate

/-- The full relative rank one formula for a transverse parameter with
unit Levi roots and rational transverse value. -/
theorem value_of_transverse (he : InvariantFrame ρ e) (hc : C.Integral)
    (hr : Module.finrank ℝ (relativeFlat e ρ S Set.univ) = 1)
    (hz : toralOrbit S Z = b.val) {i : D.I} (ht : ToralPoint.Transverse F Z S i)
    (hs : ∀ j ∈ S, ordK (Z (D.datum.root j)) = 0)
    {d : F} (hd : algebraMap F K d = Z (D.datum.root i)) (χ : LeviClasses (U.y b) → ℂ) :
    U.family.value b χ = ((‖(fixedFlat e ρ S).starProjection (vector e (D.datum.coroot i))‖ *
      (1 - (LocalField.residueCardinality F : ℝ)⁻¹) : ℝ) : ℂ) * (U.localBlock b χ).mass :=
  U.value_of_integralToralConjugates he hc hr hz ht hs hd (U.integralToralConjugates hc hz hs) χ

end LocalLieFamily
end Langlands.Endoscopy.Weighted
