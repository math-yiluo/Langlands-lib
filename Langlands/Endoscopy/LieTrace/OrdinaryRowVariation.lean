import Langlands.Endoscopy.LieTrace.OrdinaryDualValue
import Langlands.Endoscopy.LieTrace.OrdinaryDirectImage
import Langlands.Endoscopy.LieKernel.RelativeValueTransport
import Langlands.Endoscopy.Weighted.ScalarInvariant
import Langlands.Endoscopy.Weighted.GeometricLieProof

/-! # Variation of the ordinary factor over rational classes -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open GroupScheme.Lie LocalDuality TransferFactor LieKernel StableOrbit Weighted.GeometricLie
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 12000

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {C : OrdinaryContext K G G H} {y : Space H} {x : Space G}

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)
local notation "CBC" => CommGroupScheme.baseChange (algebraBaseMap F K)

private local instance {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((BC).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

namespace OrdinaryContext.Diagram

variable (d : C.Diagram y x) (ht : ∀ g, C.twist g = g)

include ht in
/-- The inverse of the projected lift transports the auxiliary rational point to the input. -/
theorem lift_smul :
    (coverPoints F K C.sc d.lift)⁻¹ • (extend K G d.z).val = (extend K G x).val := by
  have : IsSepClosed K := IsSepClosure.sep_closed F
  have : IsAffineHom d.X.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus d.X.maximal
  have : IsAffineHom d.target.Z.T.toGrp.X.hom := isAffineHom_of_isMaximalTorus d.target.Z.maximal
  let g := coverPoints F K C.sc d.lift
  have h := baseChange_comp_innerIso d.X.i d.target.Z.i d.X.maximal.1 d.b g
    (fun t => by rw [d.inner, ht])
  have hpt := d.X.geometricPoint_map (K := K) d.target.Z d.b.hom d.point
  have hpoint : targetMapLinear (CommGroupScheme.groupHom ((CBC).map d.b.hom)) K
      (Additive.ofMul (d.X.geometricPoint K)) = Additive.ofMul (d.target.Z.geometricPoint K) :=
    congrArg Additive.ofMul hpt
  have hgeom {w : Space G} (X : RegularChart w) [IsAffineHom X.T.toGrp.X.hom] :
      targetMapLinear ((BC).map X.i) K (Additive.ofMul (X.geometricPoint K)) =
        (kernelBaseChangeLinearEquiv F K G K).symm (extend K G w).val := by
    have hx := baseChange_targetMapLinear (K := K) X.i (Additive.ofMul X.t)
    rw [show targetMapLinear X.i F (Additive.ofMul X.t) = w from congrArg Additive.ofMul X.point] at hx
    exact hx.symm
  have ha := congrArg (fun f => targetMapLinear f K (Additive.ofMul (d.X.geometricPoint K))) h
  simp only [targetMapLinear_comp, LinearMap.comp_apply, hpoint, targetMapLinear_innerIso] at ha
  erw [hgeom d.X, hgeom d.target.Z] at ha
  have hg : (basePoints F K G).symm g = sectionOver K g :=
    (basePoints F K G).symm_apply_eq.mpr (basePoints_sectionOver G _).symm
  have hb := congrArg (kernelBaseChangeLinearEquiv F K G K) ha
  rw [kernelBaseChangeLinearEquiv_adjoint, hg, affineBaseChangeEquiv_constantPoint_sectionOver,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at hb
  exact inv_smul_eq_iff.mpr hb.symm

/-- The transporter with the chosen lift, based at the auxiliary point of the diagram. -/
def transporter (ht : ∀ g, C.twist g = g) : Transporter (Points K G) (extend K G d.z) :=
  ⟨(coverPoints F K C.sc d.lift)⁻¹, by rw [d.lift_smul ht]; exact (extend K G x).property⟩

theorem endpoint_transporter [IsGalois F K] : endpoint K G d.z (d.transporter ht) = x := by
  apply lieKernelMapLinear_base_injective F K G
  change (extend K G (endpoint K G d.z (d.transporter ht))).val = (extend K G x).val
  rw [extend_endpoint]
  exact d.lift_smul ht

/-- Projecting the lift cocycle gives the positive class of the transporter. -/
theorem lift_class [IsGalois F K] (A : LieClassPoints (Points K G) (extend K G d.z))
    (t : TwistedConjugacy.Cocycle (K ≃ₐ[F] K)
      (affinePoints d.choice.scTorus.toGrp (CommAlgCat.of F K))) (hl : IsLocallyConstant t.val)
    (h : ∀ σ, scTorusPoints F K d.choice (t.val σ) = d.lift * (σ • d.lift)⁻¹) :
    torusH1Map F K d.choice.scToTorus (lcClass t hl) =
      classInvariant K G d.z d.target.Z.i d.target.Z.represents A
        (rationalClass _ _ (d.transporter ht)) := by
  apply Subtype.ext
  rw [classInvariant_repr _ _ _ _ (d.transporter ht) rfl]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  apply torusPoints_injective d.choice
  change torusPoints F K d.choice (affinePointsTarget _ (CommGroupScheme.groupHom d.choice.scToTorus)
      (CommAlgCat.of F K) (t.val σ)) =
    (centralizerCocycle K G d.z d.target.Z.i d.target.Z.represents (d.transporter ht)).val σ ≫
      d.target.Z.i.hom.hom
  rw [torusPoints_scToTorus, h, map_mul, map_inv, centralizerCocycle_comp]
  change coverPoints F K C.sc d.lift * (coverPoints F K C.sc (σ • d.lift))⁻¹ =
    ((coverPoints F K C.sc d.lift)⁻¹)⁻¹ * (σ • (coverPoints F K C.sc d.lift)⁻¹)
  rw [inv_inv, smul_inv']
  have he : coverPoints F K C.sc (σ • d.lift) = σ • coverPoints F K C.sc d.lift := by
    change (_ ≫ d.lift) ≫ _ = _ ≫ d.lift ≫ _
    rw [Category.assoc]
  rw [he]

end OrdinaryContext.Diagram

open OrdinaryContext

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {D : OrdinaryData G H} {kpt : PinnedDualTorus C.pinS}

/-- The relative normalization fixes the variation on a row. The base value
    at the auxiliary point remains explicit. -/
theorem OrdinaryGeometry.variation [IsGalois F K] (h : OrdinaryGeometry C D)
    (ht : ∀ g, C.twist g = g) (hu : ∀ σ, C.u σ = 1) (hC : C.CarriesRoots)
    (hk : C.IsAdjustedPoint kpt) (d : C.Diagram y x)
    (r : fixedDual (torusAction F K d.target.Z.T)) (hr : d.target.RealizesDual kpt r)
    (A : LieClassPoints (Points K G) (extend K G d.z))
    (q : TorusH1 F K d.target.Z.T ≃* TorusClasses F K d.target.Z.T)
    (hq : IsTorusClassMap F K d.target.Z.T q)
    (i : RationalClasses (Points K G) (extend K G d.z))
    (hi : endpoint K G d.z (A.repr i) ∈ MulAction.orbit (rationalPoints G) x) :
    D.Δ y x = classWeight K G d.z d.target.Z.i d.target.Z.represents A q r⁻¹ i * D.Δ y d.z := by
  have hG : IsConnectedReductive G := IsConnectedReductive.of_fieldExtension C.pinS.isConnectedReductive
  let e := d.target.diagram ht
  have hx := (h.2.1 y x).mpr ⟨d⟩
  have hz := (h.2.1 y d.z).mpr ⟨e⟩
  obtain ⟨d₁, d₂, hv⟩ := h.2.2 _ _ _ _ hx hz
  obtain ⟨a, b, ha, hb, he⟩ := (RelativeValue.transport hG hC d e hv).absolute hu
  obtain ⟨c, t, hl, κ, w, hσ, hκ, hw, rfl⟩ := ha
  obtain ⟨c₀, t₀, hl₀, κ₀, w₀, hσ₀, -, hw₀, rfl⟩ := hb
  have ht₀ : lcClass t₀ hl₀ = 1 := by
    apply Subtype.ext
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    funext σ
    apply scTorusPoints_injective F K e.choice
    change scTorusPoints F K e.choice (t₀.val σ) = scTorusPoints F K e.choice 1
    rw [hσ₀, show e.lift = 1 from rfl, smul_one, inv_one, one_mul, map_one]
  obtain ⟨χ, hχ⟩ := exists_hom_hasTorusValue_iff _ e.choice.scPreimage_isTorus κ₀
  rw [hχ, ht₀, map_one] at hw₀
  have hI : c.I = c₀.I := c.I_eq
    ⟨c₀.aData, c₀.values, c₀.sT, c₀.transport, c₀.I, c₀.splitting⟩ hG
  have hp : IsDualPullback F K d.choice.scToTorus κ r := by
    intro m
    rw [hκ, ← c.restriction_eq hk hr]
    rfl
  have hw' := hasTorusValue_torusH1Map d.choice.scPreimage_isTorus d.target.Z.maximal.1
    d.choice.scToTorus hp hw
  have hi' : i = rationalClass _ _ (d.transporter ht) := by
    rw [← A.class_repr i, rationalClass_eq_iff, d.endpoint_transporter ht]
    exact hi
  rw [d.lift_class ht A t hl hσ, ← hi', ← hq] at hw'
  rw [← hw₀, div_one, ← hI, div_right_comm, div_self', one_div] at he
  apply (div_eq_iff ((D.support y d.z).mpr hz)).mp
  rw [he, classWeight_eq, map_inv, MonoidHom.inv_apply, hw']

end Langlands.Endoscopy.LieTrace
