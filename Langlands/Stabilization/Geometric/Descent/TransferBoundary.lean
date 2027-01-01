import Langlands.Stabilization.Elliptic.TorusShaGaloisNatural
import Langlands.Stabilization.Elliptic.AdelicTorusLocalization

/-! # Opposite connecting classes in the torus diagram of geometric descent -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy Langlands.Endoscopy.LocalDuality
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Transfer

open Elliptic Elliptic.TorusHasseConnecting Elliptic.TorusShaGaloisNatural
open GroupScheme.NumberFieldHasseKernel

variable {F : Type} [Field F] [NumberField F]
    {R T D : CommGroupScheme (Spec (CommRingCat.of F))} (i : R ⟶ T) (p : T ⟶ D)

/-- The connecting relation on geometric adelic quotients for `R → T → D`.
 The convention for a lift `u` is `u σ(u)⁻¹`. -/
def IsBoundary (b : FixedClasses D) (ν : TorusAdeleH1 F R) : Prop :=
  ∃ (u : TorusAdeleQuotient F T) (z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F)
    (TorusAdeleQuotient F R)) (hz : IsLocallyConstant z.val),
    quotMap p u = b.val ∧ lcClass z hz = ν ∧ ∀ σ, quotMap i (z.val σ) = u * (σ • u)⁻¹

/-- A geometric cocycle and a lift of a trivialization of its projection
 over the adeles. Only exactness at the middle group and injectivity on
 the left are needed here. -/
structure TorusLift where
  injective : Function.Injective (adeleMap i)
  exact : (adeleMap i).range = (adeleMap p).ker
  mu : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (GeometricPoints T.toGrp)
  continuous : IsLocallyConstant mu.val
  t : OverAdeles F T.toGrp
  split : ∀ σ, adeleMap p (geometricDiagonal F T.toGrp (mu.val σ)) =
    adeleMap p t * (conj D σ (adeleMap p t))⁻¹

namespace TorusLift

variable {i p} (L : TorusLift i p)

def correction (σ : Gal(AlgebraicClosure F/F)) : OverAdeles F T.toGrp :=
  geometricDiagonal F T.toGrp (L.mu.val σ) * (L.t * (conj T σ L.t)⁻¹)⁻¹

theorem mem_range (σ : Gal(AlgebraicClosure F/F)) : L.correction σ ∈ (adeleMap i).range := by
  rw [L.exact, MonoidHom.mem_ker, correction, map_mul, map_inv, map_mul, map_inv,
    L.split, conj_adeleMap, mul_inv_cancel]

/-- The cocycle in the preimage torus before dividing by diagonal points. -/
def w (σ : Gal(AlgebraicClosure F/F)) : OverAdeles F R.toGrp := (L.mem_range σ).choose

theorem image (σ : Gal(AlgebraicClosure F/F)) : adeleMap i (L.w σ) = L.correction σ :=
  (L.mem_range σ).choose_spec

private theorem correct_mul {A : Type} [CommGroup A] (a b t s r : A) :
    a * b * (t * r⁻¹)⁻¹ = a * (t * s⁻¹)⁻¹ * (b * (s * r⁻¹)⁻¹) := by
  rw [mul_mul_mul_comm a _ b, ← mul_inv, mul_assoc t, ← mul_assoc s⁻¹, inv_mul_cancel, one_mul]

section Adelic
variable [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]

theorem isAdelic : IsAdelicCocycle F R L.w := by
  constructor
  · apply IsLocallyConstant.desc _ (adeleMap i) _ L.injective
    rw [show adeleMap i ∘ L.w = L.correction from funext L.image]
    exact (L.continuous.comp (geometricDiagonal F T.toGrp)).mul
      ((IsLocallyConstant.const L.t).mul (TensorGaloisPoint.conjugate_isLocallyConstant
        F (AlgebraicClosure F) (Adeles F) T.toGrp L.t).inv).inv
  · intro σ τ
    apply L.injective
    change adeleMap i (L.w (σ * τ)) = adeleMap i (L.w σ * conj R σ (L.w τ))
    rw [map_mul, ← conj_adeleMap, L.image, L.image, L.image]
    unfold correction conj
    rw [L.mu.property, map_mul, diag_smul, TensorGaloisPoint.conjugate_mul]
    unfold conj
    simp only [map_mul, map_inv]
    exact correct_mul _ _ _ _ _

def z : TwistedConjugacy.Cocycle Gal(AlgebraicClosure F/F) (TorusAdeleQuotient F R) :=
  ⟨fun σ => QuotientGroup.mk' (geometricDiagonal F R.toGrp).range (L.w σ), fun σ τ => by
    dsimp only
    rw [L.isAdelic.2, map_mul]
    rfl⟩

def ν : TorusAdeleH1 F R := lcClass L.z (L.isAdelic.1.comp _)

end Adelic

theorem fixed (σ : Gal(AlgebraicClosure F/F)) :
    σ • (QuotientGroup.mk (adeleMap p L.t) : TorusAdeleQuotient F D) =
      QuotientGroup.mk (adeleMap p L.t) := by
  have hd : (QuotientGroup.mk (adeleMap p (geometricDiagonal F T.toGrp (L.mu.val σ))) :
      TorusAdeleQuotient F D) = 1 := by
    rw [← diag_adeleMap, QuotientGroup.eq_one_iff]
    exact ⟨_, rfl⟩
  rw [L.split, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← smul_mk] at hd
  exact (mul_inv_eq_one.mp hd).symm

def d : FixedClasses D := ⟨QuotientGroup.mk (adeleMap p L.t), L.fixed⟩

theorem boundary [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom] :
    IsBoundary i p L.d⁻¹ L.ν := by
  refine ⟨(QuotientGroup.mk L.t)⁻¹, L.z, L.isAdelic.1.comp _, ?_, rfl, fun σ => ?_⟩
  · rw [map_inv]; rfl
  change quotMap i (QuotientGroup.mk (L.w σ)) = _
  have hd : (QuotientGroup.mk (geometricDiagonal F T.toGrp (L.mu.val σ)) :
      TorusAdeleQuotient F T) = 1 := by
    rw [QuotientGroup.eq_one_iff]
    exact ⟨_, rfl⟩
  rw [quotMap_mk, L.image, correction, QuotientGroup.mk_mul, hd, one_mul,
    QuotientGroup.mk_inv, QuotientGroup.mk_mul, QuotientGroup.mk_inv, ← smul_mk,
    smul_inv', mul_inv]

variable [IsAffine D.toGrp.X.left]

/-- The lower-left Galois cohomology class of the torus diagram. -/
def projected : TwistedConjugacy.H1 Gal(AlgebraicClosure F/F) (GeometricPoints D.toGrp) :=
  h1Map (pointMap (CommGroupScheme.groupHom p) _) (pointMap_smul _) (Quotient.mk _ L.mu)

theorem connecting_d : connecting D L.d = L.projected := by
  change connectingFun D L.d = _
  rw [connectingFun_eq D L.d (adeleMap p L.t) rfl, projected, h1Map_mk]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  apply diag_injective D
  exact (diag_value D (adeleMap p L.t) L.fixed σ).trans ((L.split σ).symm.trans
    (diag_adeleMap p (L.mu.val σ)).symm)

theorem inverse_boundary [IsAffine T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom] :
    ∃ b : FixedClasses D,
    IsBoundary i p b L.ν ∧ connecting D b = L.projected⁻¹ := by
  exact ⟨L.d⁻¹, L.boundary, (map_inv _ _).trans (congrArg Inv.inv L.connecting_d)⟩

end TorusLift
end Langlands.Stabilization.Geometric.Descent.Transfer
