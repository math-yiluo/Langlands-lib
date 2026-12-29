import Langlands.Stabilization.Elliptic.RegularInnerForm
import Langlands.Stabilization.Elliptic.QuasiSplitInnerIdentification
import Langlands.Stabilization.Elliptic.InnerStrongRepresentative
import Langlands.Stabilization.Elliptic.InnerCentralizerTransport
import Langlands.Stabilization.Singular.InnerFundamental
import Langlands.Stabilization.Singular.GeometricTwist
import Langlands.Stabilization.Singular.CentreTransport
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof
import Langlands.Endoscopy.Rigid.DerivedCentreStructure
import Langlands.GroupScheme.SimplyConnected.SimplyConnectedFieldExtensionProof
import Langlands.GroupScheme.SimplyConnected.AlgebraicExtensionReflection
import Langlands.GroupScheme.Derived.AnnihilationCommutativeProof
import Langlands.GroupScheme.Derived.Functoriality
import Langlands.GroupScheme.RepresentedSubgroupTransport

/-! # Reduction of the regular inner form statement to its geometric inputs -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Field

variable {F : Type} [Field F] {J G : GroupScheme (Spec (CommRingCat.of F))}

/-- The derived group of a `Choice` of `J` is simply connected as soon as the derived group
of some `Choice` of a group `G` identified with `J` over the algebraic closure is. -/
theorem isSimplyConnected_derived_of_inner (e : InnerIdentification J G) (b : Choice F J)
    (c : Choice F G) (hc : IsSimplyConnected c.derived) : IsSimplyConnected b.derived := by
  have hJ := b.isCover.isConnectedReductive
  have hG := c.isCover.isConnectedReductive
  have := hJ.isAffineHom
  have := hG.isAffineHom
  have hb := b.isCover.isDerivedSubgroup.baseChange_algebra (AlgebraicClosure F)
  have hc' := c.isCover.isDerivedSubgroup.baseChange_algebra (AlgebraicClosure F)
  let φ := e.ψ.toBaseChangeIso
  let i := hb.isRepresentedBy.isoOfComap hc'.isRepresentedBy φ (derivedSubgroup_comap_iso φ)
  have h1 := isSimplyConnectedFieldExtension F (AlgebraicClosure F) c.derived hc
  exact IsSimplyConnected.of_algebraicExtension (K := AlgebraicClosure F) (h1.of_iso i)

end Field

variable {F : Type} [Field F] [NumberField F] {J G : GroupScheme (Spec (CommRingCat.of F))}

/-- The chosen representative of a strongly regular elliptic stable class lies in it. -/
private theorem StrongClass.rep_stable (z : StrongClass F G) : z.rep.stable = z.val :=
  z.property.choose_spec

/-- Distinct stable classes of the reference group have distinct geometric images. -/
theorem InnerIdentification.image_injective (e : InnerIdentification J G) :
    Function.Injective e.image := by
  intro z z' h
  have h1 : IsConj (e.point z) (e.point z') := ConjClasses.mk_eq_mk_iff_isConj.mp h
  have h2 := (e.ψ.toFun (𝟙 _)).symm.toMonoidHom.map_isConj h1
  simp only [InnerIdentification.point, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply] at h2
  apply Subtype.ext
  rw [← z.rep_stable, ← z'.rep_stable]
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr h2

/-- The discrepancy of the inner twisting at `σ` is realized by a point of the derived group. -/
theorem RegularSetting.exists_discrepancy (S : RegularSetting F G) (z : StrongClass F S.J)
    (σ : Gal(AlgebraicClosure F/F)) : ∃ h, (S.datum z).IsDiscrepancy σ h := by
  obtain ⟨u, hu⟩ := S.e.inner σ
  obtain ⟨c, h, hc, huc⟩ := S.reductive.exists_central_mul_derived
    S.a.isCover.isDerivedSubgroup (AlgebraicClosure F) u
  have hcz : c ∈ Subgroup.center (G.affinePoints (CommAlgCat.of F (AlgebraicClosure F))) :=
    Subgroup.mem_center_iff.mpr fun y =>
      ((by simpa only [Category.id_comp] using (hc _ (𝟙 _) y).eq : c * y = y * c)).symm
  have hcc : ∀ w, c * w * c⁻¹ = w := fun w => by
    rw [← Subgroup.mem_center_iff.mp hcz w, mul_inv_cancel_right]
  refine ⟨h, fun x => ?_⟩
  change _ = S.a.derived.affinePointsTarget S.a.derivedInclusion
      (CommAlgCat.of F (AlgebraicClosure F)) h * _ *
    (S.a.derived.affinePointsTarget S.a.derivedInclusion
      (CommAlgCat.of F (AlgebraicClosure F)) h)⁻¹
  refine (hu x).trans ?_
  rw [huc]
  rw [show ∀ a b w : G.affinePoints (CommAlgCat.of F (AlgebraicClosure F)),
      a * b * w * (a * b)⁻¹ = a * (b * w * b⁻¹) * a⁻¹ from fun _ _ _ => by group]
  exact hcc _

/-- The regular inner form statement follows from the existence of quasi-split inner forms,
the existence of rational representatives on the quasi-split form, the rational transport of
centralizer tori, and the three inner-twisting inputs on fundamental groups. -/
theorem regularInnerForm_of_inputs (hex : QuasiSplitInnerIdentificationStatement)
    (hrep : InnerStrongRepresentativeExistenceStatement)
    (htr : InnerCentralizerTransportStatement)
    (hfund : Singular.InnerFundamentalStatement.{0})
    (htwist : Singular.GeometricTwistStatement)
    (hcentre : Singular.CentreTransportStatement) : RegularInnerFormStatement := by
  intro F _ _ G
  refine ⟨fun a hG hsc => ?_, fun S => ?_⟩
  · obtain ⟨J, hJ, ⟨e⟩⟩ := hex hG
    exact ⟨⟨J, e, a, hJ, hG, hsc⟩, rfl⟩
  have hscJ : ∀ b : Choice F S.J, IsSimplyConnected b.derived := fun b =>
    isSimplyConnected_derived_of_inner S.e b S.a S.sc
  have hscG : ∀ c : Choice F G, IsSimplyConnected c.derived := fun c =>
    isSimplyConnected_derived_of_inner (InnerIdentification.refl G) c S.a S.sc
  refine ⟨fun b => ⟨hscJ b, ?_⟩, fun c => ⟨hscG c, ?_⟩, S.e.image_injective, fun r => ?_,
    fun z => ⟨?_, fun x hx => ?_⟩⟩
  · obtain ⟨-, e, he, -⟩ := hfund F (AlgebraicClosure F) S.J G b S.a S.e.ψ.toBaseChangeIso
      (htwist F S.J G S.quasi.isConnectedReductive S.reductive S.e).1
    let L : (centreAction b).Equiv (centreAction S.a) :=
      Representation.Equiv.mk e (fun σ => LinearMap.ext (he.2 σ))
    exact ((hcentre F _ _ (centreAction b) (centreAction S.a) (centreAction_open b)
      (centreAction_open S.a) L).2.2).symm
  · have h := (algebraicFundamentalGroupComparison F (AlgebraicClosure F) G S.reductive).1 S.a c
    let L : (centreAction S.a).Equiv (centreAction c) :=
      Representation.Equiv.mk (LinearEquiv.ofBijective (S.a.comparison _ c) h.2.2.1)
        (fun σ => LinearMap.ext (h.2.2.2.1 σ))
    exact (hcentre F _ _ (centreAction S.a) (centreAction c) (centreAction_open S.a)
      (centreAction_open c) L).2.2
  · obtain ⟨y, hy⟩ := hrep S.e S.quasi S.reductive hscJ r
    let z : StrongClass F S.J := ⟨y.stable, y, rfl⟩
    refine ⟨z, ?_⟩
    have h1 : IsConj (extendSection F S.J (AlgebraicClosure F) z.rep.element)
        (extendSection F S.J (AlgebraicClosure F) y.element) :=
      ConjClasses.mk_eq_mk_iff_isConj.mp z.rep_stable
    have h2 := ((S.e.ψ.toFun (𝟙 _)).toMonoidHom.map_isConj h1).trans hy
    exact ConjClasses.mk_eq_mk_iff_isConj.mpr h2
  · exact ⟨S.quasi, S.reductive, hscJ _, S.a.isCover.isDerivedSubgroup, S.sc,
      z.rep.centralizer, z.rep.elliptic, S.exists_discrepancy z⟩
  · exact htr S.e S.quasi.isConnectedReductive S.reductive ⟨S.a⟩ z.rep x
      (ConjClasses.mk_eq_mk_iff_isConj.mp hx)

end Langlands.Stabilization.Elliptic
