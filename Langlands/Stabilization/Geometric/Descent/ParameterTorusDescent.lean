import Langlands.Stabilization.Geometric.Descent.ParameterTorusAction
import Langlands.Stabilization.Geometric.Descent.ParameterComponentAction
import Langlands.GroupScheme.Rational.NormalizerGaloisAction

/-! # Descent of the two torus actions on normalizer representatives -/

noncomputable section

open CategoryTheory _root_.AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open GroupScheme GroupScheme.IdentityComponent GroupScheme.AlgebraicFundamentalGroup
open GroupScheme.GaloisPointComparison Singular Coefficient Elliptic Elliptic.KottwitzBoundaryProof

variable {F : Type} [Field F]

section Transport

variable {K : Type} [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {H C : GroupScheme (Spec (CommRingCat.of F))} [Smooth C.X.hom] [IsAffineHom C.X.hom]
local notation "b" => algebraBaseMap F K
local notation "GC" => GroupScheme.baseChange (b)
local notation "TC" => CommGroupScheme.baseChange (b)
local notation "TK" => CategoryTheory.Functor.obj (TC) T
local notation "CK" => CategoryTheory.Functor.obj (GC) C
local notation "HK" => CategoryTheory.Functor.obj (GC) H

private theorem inv_aux {A : Type*} [Category A] (f : A ⥤ A) {X Y : A}
    (u : X ⟶ f.obj X) (e : f.obj Y ≅ Y) (d : Y ≅ Y) (ν : X ⟶ Y) :
    u ≫ f.map (ν ≫ d.inv) ≫ e.hom =
      (u ≫ f.map ν ≫ e.hom) ≫ (e.symm ≪≫ f.mapIso d ≪≫ e).inv := by
  simp only [CategoryTheory.Functor.map_comp, Category.assoc, Iso.trans_inv,
    Iso.symm_inv, CategoryTheory.Functor.mapIso_inv, Iso.hom_inv_id_assoc]

/-- Galois transports the composite of a cocharacter and a geometric
 automorphism by transporting both factors. -/
theorem transport_inv (σ : K ≃ₐ[F] K) (d : TK ≅ TK) (ν : cocharacterLattice TK) :
    cocharacterLattice.galoisRepresentation F K T σ (ν ≫ d.inv) =
      cocharacterLattice.galoisRepresentation F K T σ ν ≫
        (torusAutGaloisTransport F K (T := T) σ d).inv :=
  inv_aux (CommGroupScheme.baseChange (galoisBaseMap F K σ))
    (Gm.commBaseChangeIso (galoisBaseMap F K σ)).inv
    (CommGroupScheme.descentBaseChangeIso (b) _ (galoisBaseMap_over F K σ) T) d ν

/-- The geometric embedding descends up to conjugation by a neutral point
 of the subgroup `C` in `H`. No cocycle of correcting points is chosen. -/
def DescendsModuloNeutral (c : C ⟶ H) (j : (TK).toGrp ⟶ (HK)) : Prop :=
  ∀ σ : K ≃ₐ[F] K, ∃ u : rationalPoints (CK), rationalComponentProjection (CK) u = 1 ∧
    (GroupScheme.baseChange (galoisBaseMap F K σ)).map j ≫
      (descentBaseChangeIso (b) _ (galoisBaseMap_over F K σ) H).hom ≫
      ((HK).innerIso (rationalPoints.map ((GC).map c) u)).hom =
    CommGroupScheme.groupHom (CommGroupScheme.descentBaseChangeIso (b) _
      (galoisBaseMap_over F K σ) T).hom ≫ j

theorem DescendsModuloNeutral.of_rational (c : C ⟶ H) (i : T.toGrp ⟶ H) :
    DescendsModuloNeutral (K := K) (T := T) c ((GC).map i) := by
  intro σ
  refine ⟨1, map_one _, ?_⟩
  rw [map_one, innerIso_one_hom, Category.comp_id]
  exact descentBaseChangeIso_naturality _ _ _ i

private theorem correcting_point_aux {D A B : GroupScheme (Spec (CommRingCat.of K))}
    (p : D ⟶ B) (e : A ≅ B) (v u : rationalPoints D) (y : rationalPoints A)
    (hv : rationalPoints.map p v = y ≫ e.hom.hom.hom) :
    rationalPoints.map p (u * v * u⁻¹) =
      y ≫ (e ≪≫ B.innerIso (rationalPoints.map p u)).hom.hom.hom := by
  rw [map_mul, map_mul, map_inv, hv, Iso.trans_hom, Grp.comp_hom_hom,
    ← Category.assoc, comp_innerIso_hom, constantPoint_self]

omit [Smooth C.X.hom] [IsAffineHom C.X.hom] in
private theorem conjugate_map (c : C ⟶ H) (σ : K ≃ₐ[F] K) (x : rationalPoints (CK)) :
    rationalPoints.map ((GC).map c) (rationalConjugate F K C σ x) =
      rationalConjugate F K H σ (rationalPoints.map ((GC).map c) x) := by
  rw [rationalPoints.map_apply, rationalPoints.map_apply]
  exact (rationalConjugate_naturality F K c σ x).symm

private theorem transport_corrected {D A B : GroupScheme (Spec (CommRingCat.of K))}
    {U V : CommGroupScheme (Spec (CommRingCat.of K))}
    {i : U.toGrp ⟶ A} {j : V.toGrp ⟶ B} {d : U ≅ U} {y : rationalPoints A}
    (p : D ⟶ B) (e : U ≅ V) (f : A ≅ B) (u v : rationalPoints D)
    (hn : IsNormalizingPoint i y d)
    (he : i ≫ f.hom ≫ (B.innerIso (rationalPoints.map p u)).hom =
      CommGroupScheme.groupHom e.hom ≫ j)
    (hv : rationalPoints.map p v = y ≫ f.hom.hom.hom) :
    IsNormalizingPoint j (rationalPoints.map p (u * v * u⁻¹)) (e.symm ≪≫ d ≪≫ e) :=
  (hn.transport e (f ≪≫ B.innerIso (rationalPoints.map p u)) he).of_point_eq
    (correcting_point_aux p f v u y hv)

omit [Smooth C.X.hom] [IsAffineHom C.X.hom] in
private theorem transport_conjugate {c : C ⟶ H} {j : (TK).toGrp ⟶ (HK)}
    {d : TK ≅ TK} {x : rationalPoints (CK)} (σ : K ≃ₐ[F] K) (u : rationalPoints (CK))
    (f : (Over.pullback (galoisBaseMap F K σ)).mapGrp.obj ((Over.pullback (b)).mapGrp.obj H) ≅
      (Over.pullback (b)).mapGrp.obj H)
    (hf : ∀ y : rationalPoints (HK), rationalConjugate F K H σ y =
      baseChangeBasePoint (galoisBaseMap F K σ) (HK) y ≫ f.hom.hom.hom)
    (he : (GroupScheme.baseChange (galoisBaseMap F K σ)).map j ≫ f.hom ≫
      ((HK).innerIso (rationalPoints.map ((GC).map c) u)).hom =
      CommGroupScheme.groupHom (CommGroupScheme.descentBaseChangeIso (b) _
        (galoisBaseMap_over F K σ) T).hom ≫ j)
    (hx : IsNormalizingPoint j (rationalPoints.map ((GC).map c) x) d) :
    IsNormalizingPoint j
      (rationalPoints.map ((GC).map c) (u * rationalConjugate F K C σ x * u⁻¹))
      (torusAutGaloisTransport F K (T := T) σ d) :=
  transport_corrected ((GC).map c)
    (CommGroupScheme.descentBaseChangeIso (b) _ (galoisBaseMap_over F K σ) T)
    f u (rationalConjugate F K C σ x) (hx.baseChangeBasePoint (galoisBaseMap F K σ)) he
    ((conjugate_map c σ x).trans (hf _))

set_option maxHeartbeats 800000 in
/-- A correcting point cancels on the quotient by the neutral component. -/
theorem DescendsModuloNeutral.transport {c : C ⟶ H} {j : (TK).toGrp ⟶ (HK)}
    (hj : DescendsModuloNeutral c j) (σ : K ≃ₐ[F] K)
    {q : RationalComponentQuotient (CK)} {d : TK ≅ TK}
    (hp : ComponentAction ((GC).map c) j q d) :
    ComponentAction ((GC).map c) j (rationalComponentConjugate F K C σ q)
      (torusAutGaloisTransport F K (T := T) σ d) := by
  obtain ⟨x, rfl, hx⟩ := hp
  obtain ⟨u, hu, he⟩ := hj σ
  refine ⟨u * rationalConjugate F K C σ x * u⁻¹, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hu, inv_one, one_mul, mul_one, rationalComponentConjugate_projection]
  exact transport_conjugate (T := T) (c := c) (x := x) σ u
    (descentBaseChangeIso (b) _ (galoisBaseMap_over F K σ) H)
    (rationalConjugate_eq_baseChange_descent F K (G := H) σ) he hx

end Transport

variable {G : GroupScheme (Spec (CommRingCat.of F))} {a : Choice F G}
  {L : MatrixLGroup Gal(AlgebraicClosure F/F)} {M : DualModel F G L}
local notation "K" => AlgebraicClosure F
local notation "TC" => CommGroupScheme.baseChange (algebraBaseMap F K)
local notation "TD" => centreRep (Elliptic.torusAction a)

/-- The matrix action on the dual torus transports the geometric torus
 automorphism by ordinary coefficient conjugation. -/
theorem ActsOnTorus.conjugate (σ : Gal(AlgebraicClosure F/F)) {w : matrixWeyl M a}
    {d : (TC).obj a.torus ≅ (TC).obj a.torus} (hw : ActsOnTorus a w d) :
    ActsOnTorus a (matrixGalois M a σ w) (torusAutGaloisTransport F K (T := a.torus) σ d) := by
  intro z
  obtain ⟨v, rfl⟩ : ∃ v, (TD).ρ σ v = z := ⟨(TD).ρ σ⁻¹ z, Representation.self_inv_apply _ _ _⟩
  rw [← matrixGalois_compatible]
  apply MonoidHom.ext
  intro x
  obtain ⟨ν, rfl⟩ : ∃ ν, Multiplicative.ofAdd (Elliptic.torusAction a σ ν) = x :=
    ⟨Elliptic.torusAction a σ⁻¹ x.toAdd, congrArg Multiplicative.ofAdd
      (Representation.self_inv_apply _ _ _)⟩
  change mulPoint a (w • v) (Multiplicative.ofAdd
      (Elliptic.torusAction a σ⁻¹ (Elliptic.torusAction a σ ν))) =
    mulPoint a v (Multiplicative.ofAdd (Elliptic.torusAction a σ⁻¹ (Elliptic.torusAction a σ ν ≫
      (torusAutGaloisTransport F K σ d).inv)))
  rw [← transport_inv, Representation.inv_self_apply, Representation.inv_self_apply]
  exact DFunLike.congr_fun (hw v) (Multiplicative.ofAdd ν)

end Langlands.Stabilization.Geometric.Descent.Parameter
