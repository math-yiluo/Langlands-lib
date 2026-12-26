import Langlands.Endoscopy.TorusLLC.Basic
import Langlands.Endoscopy.MW.CharacterExtension
import Langlands.Endoscopy.LocalDuality.TorusFundamentalProof
import Langlands.GroupScheme.Rational.PointTopology

/-! # From cocharacter coordinates to fundamental-group coordinates -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality MW
open Langlands.AlgebraicGeometry.PointTopology
open scoped _root_.CategoryTheory.MonObj

variable {F : Type} [Field F] [CharZero F] {W : Type} [Group W] [TopologicalSpace W]
  (ρ : W →ₜ* Gal(AlgebraicClosure F/F))

section Parameters

/-- The cocharacter coordinates of a central parameter of a torus: pullback along the
equivariant comparison `X_*(T) → π₁(T)` of `LocalDuality.torusToFundamental`. -/
def cocharacterCocycle (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp) :
    CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting →*
      ordinaryCocycles (torusAction F (AlgebraicClosure F) T) ρ :=
  cocyclePull (torusToFundamental F (AlgebraicClosure F) T hT) ρ

end Parameters

section Points

/-- The rational points of a group scheme, tested by the identity of `Spec F`, are its
affine points at the test algebra `F`: precomposition with the canonical identification
of the two test objects. -/
def rationalPointsMulEquiv (T : CommGroupScheme (Spec (CommRingCat.of F))) :
    rationalPoints T.toGrp ≃* TorusPoints F T where
  toEquiv := rationalPointEquiv F T.toGrp.X
  map_mul' x y := by
    change (ringTestSelfIso F).hom ≫ (x * y) ≫ 𝟙 _ =
      ((ringTestSelfIso F).hom ≫ x ≫ 𝟙 _) * ((ringTestSelfIso F).hom ≫ y ≫ 𝟙 _)
    simp only [Category.comp_id]
    exact MonObj.comp_mul _ _ _

omit [CharZero F] in
theorem rationalPointsMulEquiv_apply (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (x : rationalPoints T.toGrp) :
    rationalPointsMulEquiv T x = rationalPointEquiv F T.toGrp.X x := rfl

end Points

section Naturality

variable {T U : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsTorus T.toGrp)
  (hU : IsTorus U.toGrp)

/-- The comparison `X_*(T) → π₁(T)` intertwines the cocharacter map of a morphism of tori
with the induced map of fundamental groups. -/
theorem inducedMap_torusToFundamental (g : T.toGrp ⟶ U.toGrp)
    (ν : cocharacterLattice ((CommGroupScheme.baseChange
      (algebraBaseMap F (AlgebraicClosure F))).obj T)) :
    inducedMap hT.isConnectedReductive_of_fieldSplitting hU.isConnectedReductive_of_fieldSplitting g
        (torusToFundamental F (AlgebraicClosure F) T hT ν) =
      torusToFundamental F (AlgebraicClosure F) U hU
        (torusLatticeHom F (AlgebraicClosure F) (Additive.ofMul g) ν) := by
  have h := (torusFundamental F (AlgebraicClosure F) T hT).2.2 U.toGrp
    hU.isConnectedReductive_of_fieldSplitting (wholeTorusChoice F U hU) (Additive.ofMul g) ν
  have hg : CommGroupScheme.groupHom (Additive.ofMul g) ≫ (wholeTorusChoice F U hU).inclusion = g :=
    Category.comp_id _
  have he : inducedMap hT.isConnectedReductive_of_fieldSplitting
      hU.isConnectedReductive_of_fieldSplitting g (torusToFundamental F (AlgebraicClosure F) T hT ν) =
      AlgebraicFundamentalGroup.fundamentalGroupMap F (AlgebraicClosure F) T.toGrp U.toGrp
        hT.isConnectedReductive_of_fieldSplitting hU.isConnectedReductive_of_fieldSplitting
        (CommGroupScheme.groupHom (Additive.ofMul g) ≫ (wholeTorusChoice F U hU).inclusion)
        (torusToFundamental F (AlgebraicClosure F) T hT ν) := by
    rw [hg]
    rfl
  exact he.trans h

/-- Pullback of central parameters along a morphism of tori becomes, in cocharacter
coordinates, pullback along the cocharacter map. -/
theorem cocharacterCocycle_pullParameter (g : T.toGrp ⟶ U.toGrp)
    (a : CentralParameters ρ hU.isConnectedReductive_of_fieldSplitting) (w : W) :
    (cocharacterCocycle ρ T hT (pullParameter ρ hT.isConnectedReductive_of_fieldSplitting
        hU.isConnectedReductive_of_fieldSplitting g a)).val w =
      Cover.analyticPull (torusLatticeHom F (AlgebraicClosure F) (Additive.ofMul g))
        ((cocharacterCocycle ρ U hU a).val w) := by
  apply (AnalyticDual.character _).injective
  apply MonoidHom.ext
  intro ν
  change AnalyticDual.character _ (a.val w) (Multiplicative.ofAdd
      (inducedMap hT.isConnectedReductive_of_fieldSplitting
        hU.isConnectedReductive_of_fieldSplitting g
        (torusToFundamental F (AlgebraicClosure F) T hT (Multiplicative.toAdd ν)))) =
    AnalyticDual.character _ (a.val w) (Multiplicative.ofAdd
      (torusToFundamental F (AlgebraicClosure F) U hU
        (torusLatticeHom F (AlgebraicClosure F) (Additive.ofMul g) (Multiplicative.toAdd ν))))
  rw [inducedMap_torusToFundamental]

omit [CharZero F] in
/-- The identification of rational points is natural for morphisms of tori. -/
theorem rationalPointsMulEquiv_map [TopologicalSpace F] (g : T.toGrp ⟶ U.toGrp)
    (x : rationalPoints T.toGrp) :
    rationalPointsMulEquiv U (rationalPoints.map g x) =
      pointsHom (Additive.ofMul g) (rationalPointsMulEquiv T x) := by
  change (ringTestSelfIso F).hom ≫ (x ≫ g.hom.hom) ≫ 𝟙 _ =
    ((ringTestSelfIso F).hom ≫ x ≫ 𝟙 _) ≫ g.hom.hom
  simp only [Category.comp_id, Category.assoc]

end Naturality

section Law

variable [TopologicalSpace F]

omit [TopologicalSpace F] in
/-- The cocharacter coordinates of a central parameter are those of the pullback along
`X_*(T) → π₁(T)`, in the form used by the fibre condition. -/
theorem cocharacterCocycle_apply (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting)
    (w : W) :
    (cocharacterCocycle ρ T hT a).val w =
      Cover.analyticPull (torusToFundamental F (AlgebraicClosure F) T hT) (a.val w) := rfl

/-- Transport of a correspondence to central parameters and rational points: the
character of a central parameter `a` is the character of its cocharacter coordinates,
read on rational points through `rationalPointsMulEquiv`. -/
def transportedAssign (L : Correspondence ρ) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (hT : IsTorus T.toGrp) :
    CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting →*
      (rationalPoints T.toGrp →* ℂˣ) where
  toFun a := (L T hT (cocharacterCocycle ρ T hT a)).toMonoidHom.comp
    (rationalPointsMulEquiv T).toMonoidHom
  map_one' := by
    refine MonoidHom.ext fun x => ?_
    change ((L T hT (cocharacterCocycle ρ T hT 1)) (rationalPointsMulEquiv T x) : ℂˣ) = 1
    rw [map_one, map_one]
    rfl
  map_mul' a b := by
    refine MonoidHom.ext fun x => ?_
    change ((L T hT (cocharacterCocycle ρ T hT (a * b))) (rationalPointsMulEquiv T x) : ℂˣ) =
      (L T hT (cocharacterCocycle ρ T hT a)) (rationalPointsMulEquiv T x) *
        (L T hT (cocharacterCocycle ρ T hT b)) (rationalPointsMulEquiv T x)
    rw [map_mul, map_mul]
    rfl

theorem transportedAssign_apply (L : Correspondence ρ)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) (x : rationalPoints T.toGrp) :
    transportedAssign ρ L T hT a x = L T hT (cocharacterCocycle ρ T hT a) (rationalPointsMulEquiv T x) :=
  rfl

/-- A natural family of ordinary torus correspondences in cocharacter coordinates gives a
torus law in fundamental-group coordinates, by `transportedAssign`. -/
def toTorusLaw (L : Correspondence ρ) (hL : IsNaturalCorrespondence ρ L) : TorusLaw ρ where
  assign T hT := transportedAssign ρ L T hT
  continuous T hT a := by
    let hG := hT.isConnectedReductive_of_fieldSplitting
    let := hG.isAffineHom
    let := isAffine_of_isAffineHom T.toGrp.X.hom
    let := rationalPointTopology F T.toGrp.X
    let : TopologicalSpace
        (GroupScheme.affinePoints T.toGrp (CommAlgCat.of (CommRingCat.of F) F)) :=
      GroupScheme.affinePointsTopologicalSpace T.toGrp _
    have h1 : Continuous (rationalPointsMulEquiv T) :=
      (rationalPointsAffineHomeomorph T.toGrp).continuous_toFun
    exact (L T hT (cocharacterCocycle ρ T hT a)).continuous.comp h1
  congr T hT a b hab := by
    obtain ⟨z, hz⟩ := hab
    have hLe : L T hT (cocharacterCocycle ρ T hT a) = L T hT (cocharacterCocycle ρ T hT b) := by
      refine ((hL.1 T hT).2.1 _ _).mpr
        ⟨Cover.analyticPull (torusToFundamental F (AlgebraicClosure F) T hT) z, fun w => ?_⟩
      rw [cocharacterCocycle_apply, cocharacterCocycle_apply, hz w, map_mul, map_mul,
        Cover.analyticPull_smul, map_inv]
    refine MonoidHom.ext fun x => ?_
    rw [transportedAssign_apply, transportedAssign_apply, hLe]
  natural T U hT hU f a x := by
    rw [transportedAssign_apply, transportedAssign_apply, rationalPointsMulEquiv_map]
    exact (hL.2 T U hT hU (Additive.ofMul f)) (cocharacterCocycle ρ U hU a)
      (cocharacterCocycle ρ T hT (pullParameter ρ hT.isConnectedReductive_of_fieldSplitting
        hU.isConnectedReductive_of_fieldSplitting f a))
      (cocharacterCocycle_pullParameter ρ hT hU f a) (rationalPointsMulEquiv T x)

/-- The torus law of a correspondence agrees with it under the canonical comparisons of
parameters and of points. -/
theorem toTorusLaw_assign (L : Correspondence ρ) (hL : IsNaturalCorrespondence ρ L)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (a : CentralParameters ρ hT.isConnectedReductive_of_fieldSplitting) (x : rationalPoints T.toGrp) :
    (toTorusLaw ρ L hL).assign T hT a x =
      L T hT (cocharacterCocycle ρ T hT a) (rationalPointsMulEquiv T x) :=
  rfl

end Law

end Langlands.Endoscopy.TorusLLC
