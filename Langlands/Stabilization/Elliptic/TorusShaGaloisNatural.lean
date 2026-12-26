import Langlands.Stabilization.Elliptic.TorusShaBridge
import Langlands.Stabilization.Elliptic.TorusShaLattice

/-! # Naturality of the Galois description of `ker¹` of tori in the torus -/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

namespace Langlands.Stabilization.Elliptic.TorusShaGaloisNatural

open Global GroupScheme ClassFieldTheory.Global GlobalTateNakayama TorusHasseConnecting TorusTransfer
open GroupScheme.NumberFieldHasseKernel Endoscopy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section H1

variable {Γ G G' : Type} [Group Γ] [Group G] [Group G'] [MulDistribMulAction Γ G]
  [MulDistribMulAction Γ G']

/-- The map on first cohomology induced by an equivariant homomorphism of coefficients. -/
def h1Map (φ : G →* G') (hφ : ∀ (σ : Γ) (g : G), φ (σ • g) = σ • φ g) :
    TwistedConjugacy.H1 Γ G → TwistedConjugacy.H1 Γ G' :=
  Quotient.map (fun z => ⟨fun σ => φ (z.1 σ), fun σ τ => by
      show φ (z.1 (σ * τ)) = φ (z.1 σ) * σ • φ (z.1 τ)
      rw [z.2, map_mul, hφ]⟩)
    (by
      rintro z t ⟨a, ha⟩
      exact ⟨φ a, fun σ => by
        change φ (t.1 σ) = (φ a)⁻¹ * φ (z.1 σ) * σ • φ a
        rw [ha σ, map_mul, map_mul, map_inv, hφ]⟩)

theorem h1Map_mk (φ : G →* G') (hφ : ∀ (σ : Γ) (g : G), φ (σ • g) = σ • φ g)
    (z : TwistedConjugacy.Cocycle Γ G) :
    h1Map φ hφ (Quotient.mk _ z) =
      Quotient.mk _ ⟨fun σ => φ (z.1 σ), fun σ τ => by
        show φ (z.1 (σ * τ)) = φ (z.1 σ) * σ • φ (z.1 τ)
        rw [z.2, map_mul, hφ]⟩ :=
  rfl

end H1

section Points

variable {F : Type} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))} (f : G ⟶ H)

/-- Postcomposition with a homomorphism on points with coefficients in an algebra. -/
abbrev pointMap (A : Type) [CommRing A] [Algebra F A] :
    Lie.AffinePoints G A →* Lie.AffinePoints H A :=
  G.affinePointsTarget f (CommAlgCat.of F A)

theorem affineMap_pointMap {A B : Type} [CommRing A] [Algebra F A] [CommRing B] [Algebra F B]
    (φ : A →ₐ[F] B) (x : Lie.AffinePoints G A) :
    Lie.affineMap H φ (pointMap f A x) = pointMap f B (Lie.affineMap G φ x) := by
  simp only [pointMap, affinePointsTarget_apply, Lie.affineMap_apply, Category.assoc]

theorem pointMap_smul (σ : Gal(AlgebraicClosure F/F)) (x : GeometricPoints G) :
    pointMap f (AlgebraicClosure F) (σ • x) = σ • pointMap f (AlgebraicClosure F) x :=
  (affineMap_pointMap f σ.toAlgHom x).symm

/-- **Naturality of the Galois class** of torsor classes. -/
theorem galoisClass_map [NumberField F] (a : NumberFieldHasseKernel F G) :
    galoisClass H (NumberFieldHasseKernel.map f a) =
      h1Map (pointMap f (AlgebraicClosure F)) (pointMap_smul f) (galoisClass G a) := by
  obtain ⟨ξ⟩ := a
  rfl

end Points

section Adelic

variable {F : Type} [Field F] [NumberField F] {T D : CommGroupScheme (Spec (CommRingCat.of F))}
  (p : T ⟶ D)

/-- The map induced by a morphism of tori on points over the geometric adèles. -/
abbrev adeleMap : OverAdeles F T.toGrp →* OverAdeles F D.toGrp :=
  pointMap (CommGroupScheme.groupHom p) _

theorem diag_adeleMap (x : GeometricPoints T.toGrp) :
    geometricDiagonal F D.toGrp (pointMap (CommGroupScheme.groupHom p) _ x) =
      adeleMap p (geometricDiagonal F T.toGrp x) :=
  affineMap_pointMap _ _ x

theorem conj_adeleMap (σ : Gal(AlgebraicClosure F/F)) (t : OverAdeles F T.toGrp) :
    conj D σ (adeleMap p t) = adeleMap p (conj T σ t) :=
  affineMap_pointMap _ _ t

/-- The map induced by a morphism of tori on `T(Ā)/T(F̄)`. -/
def quotMap : TorusAdeleQuotient F T →* TorusAdeleQuotient F D :=
  QuotientGroup.map _ _ (adeleMap p) (by
    rintro _ ⟨x, rfl⟩
    exact ⟨pointMap (CommGroupScheme.groupHom p) _ x, diag_adeleMap p x⟩)

theorem quotMap_mk (t : OverAdeles F T.toGrp) :
    quotMap p (QuotientGroup.mk t) = QuotientGroup.mk (adeleMap p t) :=
  rfl

theorem quotMap_smul (σ : Gal(AlgebraicClosure F/F)) (c : TorusAdeleQuotient F T) :
    quotMap p (σ • c) = σ • quotMap p c := by
  obtain ⟨t, rfl⟩ := QuotientGroup.mk_surjective c
  rw [smul_mk, quotMap_mk, quotMap_mk, smul_mk, conj_adeleMap]

/-- The map induced by a morphism of tori on Galois-fixed classes of `T(Ā)/T(F̄)`. -/
def fixedMap : FixedClasses T →* FixedClasses D where
  toFun b := ⟨quotMap p b.1, fun σ => by
    change σ • quotMap p b.1 = quotMap p b.1
    rw [← quotMap_smul, b.2 σ]⟩
  map_one' := Subtype.ext (map_one (quotMap p))
  map_mul' b b' := Subtype.ext (map_mul (quotMap p) b.1 b'.1)

theorem fixedMap_apply (b : FixedClasses T) : (fixedMap p b).1 = quotMap p b.1 :=
  rfl

variable [IsAffine T.toGrp.X.left] [IsAffine D.toGrp.X.left]

omit [IsAffine D.toGrp.X.left] in
theorem cocycle_val (t : OverAdeles F T.toGrp)
    (ht : ∀ σ : Gal(AlgebraicClosure F/F),
      σ • (QuotientGroup.mk t : TorusAdeleQuotient F T) = QuotientGroup.mk t)
    (σ : Gal(AlgebraicClosure F/F)) : (cocycle T t ht).1 σ = value T t ht σ :=
  rfl

/-- **Naturality of the connecting map.** -/
theorem connecting_natural (b : FixedClasses T) :
    connecting D (fixedMap p b) =
      h1Map (pointMap (CommGroupScheme.groupHom p) (AlgebraicClosure F))
        (pointMap_smul (CommGroupScheme.groupHom p)) (connecting T b) := by
  change connectingFun D (fixedMap p b) = h1Map _ _ (connectingFun T b)
  rw [connectingFun_eq D (fixedMap p b) (adeleMap p (lift T b))
      (by rw [fixedMap_apply, ← mk_lift T b]; rfl),
    connectingFun_eq T b (lift T b) (mk_lift T b), h1Map_mk]
  apply congrArg (Quotient.mk _)
  apply Subtype.ext
  funext σ
  apply diag_injective D
  simp only [cocycle_val]
  rw [diag_value, diag_adeleMap, diag_value, map_mul, map_inv, conj_adeleMap]

end Adelic

section Evaluation

variable {F : Type} [Field F] [NumberField F] {T D : CommGroupScheme (Spec (CommRingCat.of F))}
  (p : T ⟶ D)

omit [NumberField F] in
/-- Values of cocharacters followed by a morphism of tori. -/
theorem cocharacterValue_comp (E A : Type) [Field E] [Algebra F E] [CommRing A] [Algebra F A]
    [Algebra E A] [IsScalarTower F E A]
    (ν : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (x : Aˣ) :
    WeilGm.cocharacterValue F E D
        (CommGroupScheme.groupHom (ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F E)).map p))
        A x =
      pointMap (CommGroupScheme.groupHom p) A
        (WeilGm.cocharacterValue F E T (CommGroupScheme.groupHom ν) A x) := by
  change Lie.affineBaseChangeEquiv F E D.toGrp A (_ ≫ (CommGroupScheme.groupHom ν ≫
    (GroupScheme.baseChange (algebraBaseMap F E)).map (CommGroupScheme.groupHom p)).hom.hom) = _
  rw [Grp.comp_hom_hom, ← Category.assoc, Lie.affineBaseChangeEquiv_target,
    affinePointsTarget_apply]
  rfl

variable (E : Type) [Field E] [NumberField E] [Algebra F E] [Algebra E (AlgebraicClosure F)]
  [IsScalarTower F E (AlgebraicClosure F)]

/-- Evaluation of cocharacters at idèles is natural in the torus. -/
theorem adelicEvaluation_comp
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (b : Ideles E) :
    adelicEvaluation F D E (x ≫ (CommGroupScheme.baseChange (algebraBaseMap F E)).map p) b =
      quotMap p (adelicEvaluation F T E x b) := by
  simp only [adelicEvaluation]
  rw [cocharacterValue_comp, affineMap_pointMap]
  rfl

/-- **Naturality of the evaluation of idèle-class tensors.** -/
theorem evalTensor_natural
    (hsT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (hsD : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj D).toGrp)
    (t : tensorRep F T E) :
    evalTensor F D E hsD ((𝟙 (classRep F E) ⊗ₘ TorusShaLattice.latticeMap T p E).hom t) =
      (quotMap p).toAdditive (evalTensor F T E hsT t) := by
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
    change evalTensor F D E hsD (c ⊗ₜ (TorusShaLattice.latticeMap T p E).hom x) = _
    rw [evalTensor_tmul_mk F D E hsD c _ b hb.symm, evalTensor_tmul_mk F T E hsT c x b hb.symm,
      TorusShaLattice.latticeMap_apply, adelicEvaluation_comp]
    rfl
  | add s t hs ht => simp only [map_add, hs, ht]

end Evaluation

end Langlands.Stabilization.Elliptic.TorusShaGaloisNatural
