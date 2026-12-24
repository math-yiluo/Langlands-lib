import Langlands.Stabilization.Elliptic.AdmissibleDescent
import Langlands.Stabilization.Elliptic.GaloisTransfer.RegularTransferUnique
import Langlands.Stabilization.Elliptic.GaloisTransfer.RationalTransferSteps
import Langlands.Stabilization.Elliptic.StrongRepresentativeDescent
import Langlands.Stabilization.Elliptic.GaloisTransfer.AdmissibleGaloisTwist

/-! # Rational descent of admissible torus isomorphisms -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.GaloisTransfer

open _root_.CategoryTheory _root_.AlgebraicGeometry _root_.CategoryTheory.Limits
open _root_.CategoryTheory.CartesianMonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Endoscopy.Generic Endoscopy.Parameter
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type} [Field F]
local notation "K" => AlgebraicClosure F

namespace AdmissibleDescent

open _root_.Langlands.Stabilization.Elliptic.AdmissibleGaloisTwist (twistIso groupHom_twistIso_hom descentTwist_def groupIso)
open _root_.Langlands.Stabilization.Elliptic.AdmissibleDescent (isAffineHom_choice_torus twist_fixes_point
  eq_id_of_fixes_point hom_eq_of_groupHom_symm_trans_eq_id)
open _root_.Langlands.Stabilization.Elliptic.GaloisTransfer.AdmissibleGaloisTwist (admissibleVia_twistIso)

section Main

variable [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
variable {L : MatrixLGroup Gal(AlgebraicClosure F/F)}

/-- An admissible isomorphism taking a rational point to a rational point whose centralizer is
the torus equals its Galois twists. -/
theorem twistIso_hom_eq (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    {b : Choice F A.H} (t : rationalPoints b.torus.toGrp) {a : Choice F G}
    (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (hadm : AdmissibleVia M A b a f x)
    (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t) =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t')
    (σ : K ≃ₐ[F] K) : (twistIso σ f).hom = f.hom := by
  obtain ⟨x', hx'⟩ := admissibleVia_twistIso M A hadm σ
  obtain ⟨g, hg⟩ := exists_isConjugationComparison M A hadm hx'
  exact hom_eq_of_groupHom_symm_trans_eq_id f (twistIso σ f)
    (eq_id_of_fixes_point a t' hcent _ g hg (twist_fixes_point σ f t t' hft))

/-- The Galois-compatibility condition of the descent of homomorphisms, for an admissible
isomorphism as in `twistIso_hom_eq`. -/
theorem galois_compatible (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    {b : Choice F A.H} (t : rationalPoints b.torus.toGrp) {a : Choice F G}
    (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    {f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus}
    {x : ComplexGL L.n} (hadm : AdmissibleVia M A b a f x)
    (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t) =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t')
    (σ : K ≃ₐ[F] K) :
    (GroupScheme.baseChange (galoisBaseMap F K σ)).map (CommGroupScheme.groupHom f.hom) ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) a.torus.toGrp).hom =
      (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) b.torus.toGrp).hom ≫ CommGroupScheme.groupHom f.hom := by
  have h := congrArg CommGroupScheme.groupHom (twistIso_hom_eq M A t t' hcent hadm hft σ)
  rw [groupHom_twistIso_hom, descentTwist_def] at h
  have h': (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
        (galoisBaseMap_over F K σ) b.torus.toGrp).hom ≫ CommGroupScheme.groupHom f.hom =
      (GroupScheme.baseChange (galoisBaseMap F K σ)).map (CommGroupScheme.groupHom f.hom) ≫
        (descentBaseChangeIso (algebraBaseMap F K) (galoisBaseMap F K σ)
          (galoisBaseMap_over F K σ) a.torus.toGrp).hom := by
    conv_lhs => rw [← h]
    rw [Iso.hom_inv_id_assoc]
  exact h'.symm

/-- **Descent of admissible isomorphisms.** -/
theorem exists_descent (M : DualModel F G L) (A : GaloisEllipticTriple F L)
    (b : Choice F A.H) (t : rationalPoints b.torus.toGrp) (a : Choice F G)
    (t' : rationalPoints a.torus.toGrp)
    (hcent : (G.pointCentralizer (rationalPoints.map a.inclusion t')).IsRepresentedBy
      a.inclusion)
    (f : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus)
    (x : ComplexGL L.n) (hadm : AdmissibleVia M A b a f x)
    (hft : rationalPoints.map (CommGroupScheme.groupHom f.hom)
        (baseChangeSectionHom (algebraBaseMap F K) b.torus.toGrp t) =
      baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp t') :
    ∃ f₀ : b.torus ≅ a.torus,
      (CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso f₀ = f ∧
      rationalPoints.map (CommGroupScheme.groupHom f₀.hom) t = t' := by
  have := isAffineHom_choice_torus b
  have := isAffineHom_choice_torus a
  have : IsIso (CommGroupScheme.groupHom f.hom) := (groupIso f).isIso_hom
  have hc := galois_compatible M A t t' hcent hadm hft
  let D : b.torus.toGrp ≅ a.torus.toGrp :=
    Descent.GaloisHom.iso (CommGroupScheme.groupHom f.hom) hc
  have hD : (GroupScheme.baseChange (algebraBaseMap F K)).map D.hom =
      CommGroupScheme.groupHom f.hom :=
    Descent.GaloisHom.baseChange_iso_hom (CommGroupScheme.groupHom f.hom) hc
  let f₀ : b.torus ≅ a.torus :=
    { hom := Additive.ofMul D.hom
      inv := Additive.ofMul D.inv
      hom_inv_id := congrArg Additive.ofMul D.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul D.inv_hom_id }
  refine ⟨f₀, Iso.ext (congrArg Additive.ofMul hD), ?_⟩
  have : Mono a.inclusion.hom.hom := hcent.1
  apply StrongDescent.baseChangeSectionHom_injective a.torus.toGrp
  change baseChangeSectionHom (algebraBaseMap F K) a.torus.toGrp (t ≫ D.hom.hom.hom) = _
  rw [baseChangeSectionHom_naturality, hD]
  exact hft

end Main

end AdmissibleDescent

/-- An admissible isomorphism over the algebraic closure from an endoscopic torus to a
rational maximal torus, taking a rational point to a rational point whose centralizer is that
torus, is the base change of an isomorphism over `F`. -/
theorem admissibleDescent : AdmissibleDescentStatement :=
  fun M A b t a t' hcent f x hadm hft =>
    AdmissibleDescent.exists_descent M A b t a t' hcent f x hadm hft

end Langlands.Stabilization.Elliptic.GaloisTransfer
