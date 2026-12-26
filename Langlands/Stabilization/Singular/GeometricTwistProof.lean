import Langlands.Stabilization.Singular.GeometricTwist
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # An inner identification is a geometric inner twist

Proof of `GeometricTwistStatement`. The point computations are done for a local isomorphism
on an arbitrary cover `U` of an arbitrary base `S`; over a field `F` they are applied to the
cover `Spec F̄ → Spec F`, where morphisms out of a smooth group are determined by their
`F̄`-points. -/

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.Opposite GroupScheme Elliptic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GeometricTwist

universe u

section General

variable {S : Scheme.{u}} {J G : GroupScheme S} {U : Over S}

/-- The Galois conjugate of a recovered base-change isomorphism along an automorphism `a` of
the cover over `S` acts on points by the local isomorphism at the moved cover point. -/
theorem conj_toBaseChangeIso_points (ψ : LocalGroupIso J G U) (a : U.left ⟶ U.left)
    (ha : a ≫ U.hom = U.hom) (T : Over U.left)
    (x : T ⟶ ((GroupScheme.baseChange U.hom).obj J).X) :
    baseChangePointsEquiv U.hom G T
        (x ≫ ((descentBaseChangeIso U.hom a ha J).inv ≫
          (GroupScheme.baseChange a).map ψ.toBaseChangeIso.hom ≫
          (descentBaseChangeIso U.hom a ha G).hom).hom.hom) =
      ψ.toFun (LocalGroupIso.baseChangeTestPoint T ≫ Over.homMk a ha)
        (baseChangePointsEquiv U.hom J T x) := by
  set y := x ≫ (descentBaseChangeIso U.hom a ha J).inv.hom.hom with hy
  have hx : baseChangePointsEquiv U.hom J T x = (descentTestIso U.hom a ha T).hom ≫
      baseChangePointsEquiv U.hom J ((Over.map a).obj T)
        (baseChangePointsEquiv a ((Over.pullback U.hom).mapGrp.obj J) T y) := by
    rw [← baseChangePointsEquiv_descent]
    congr 1
    rw [hy, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
      Category.comp_id]
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, ← hy,
    baseChangePointsEquiv_descent, baseChangePointsEquiv_comp,
    LocalGroupIso.toBaseChangeIso_hom_points, hx, ← ψ.naturality]
  congr 1

/-- If the local isomorphism at the moved cover point `a` is the one at the identity conjugated
by a point `u` of the cover, then the Galois conjugate of the recovered base-change isomorphism
agrees on base points with the recovered isomorphism followed by conjugation by the base point
`g` corresponding to `u`. -/
theorem conj_eq_inner_basePoints (ψ : LocalGroupIso J G U) (a : U.left ⟶ U.left)
    (ha : a ≫ U.hom = U.hom) (u : U ⟶ G.X)
    (h : ∀ x : U ⟶ J.X, ψ.toFun (Over.homMk a ha) x = u * ψ.toFun (𝟙 U) x * u⁻¹)
    (g : Over.mk (𝟙 U.left) ⟶ ((GroupScheme.baseChange U.hom).obj G).X)
    (hg : baseChangePointsEquiv U.hom G (Over.mk (𝟙 U.left)) g =
      LocalGroupIso.baseChangeTestPoint (Over.mk (𝟙 U.left)) ≫ u)
    (z : Over.mk (𝟙 U.left) ⟶ ((GroupScheme.baseChange U.hom).obj J).X) :
    z ≫ (ψ.toBaseChangeIso.hom.hom.hom ≫
        (((GroupScheme.baseChange U.hom).obj G).innerIso g).hom.hom.hom) =
      z ≫ ((descentBaseChangeIso U.hom a ha J).inv ≫
          (GroupScheme.baseChange a).map ψ.toBaseChangeIso.hom ≫
          (descentBaseChangeIso U.hom a ha G).hom).hom.hom := by
  apply (baseChangePointsEquiv U.hom G (Over.mk (𝟙 U.left))).injective
  rw [← Category.assoc, comp_innerIso_hom, constantPoint_self, map_mul, map_mul, map_inv, hg,
    LocalGroupIso.toBaseChangeIso_hom_points, conj_toBaseChangeIso_points]
  set p := LocalGroupIso.baseChangeTestPoint (U := U) (Over.mk (𝟙 U.left))
  let q : U ⟶ (Over.map U.hom).obj (Over.mk (𝟙 U.left)) := Over.homMk (𝟙 _) (by
    rw [Category.id_comp]
    exact Category.id_comp _)
  have hpq : p ≫ q = 𝟙 _ := by
    apply Over.OverMorphism.ext
    simp [p, q, LocalGroupIso.baseChangeTestPoint]
  set w := baseChangePointsEquiv U.hom J (Over.mk (𝟙 U.left)) z
  have hw : w = p ≫ (q ≫ w) := by
    rw [← Category.assoc, hpq, Category.id_comp]
  have h1 : ψ.toFun p w = p ≫ ψ.toFun (𝟙 U) (q ≫ w) := by
    rw [← ψ.naturality, Category.comp_id, ← hw]
  have h2 : ψ.toFun (p ≫ Over.homMk a ha) w = p ≫ ψ.toFun (Over.homMk a ha) (q ≫ w) := by
    rw [← ψ.naturality, ← hw]
  rw [h1, h2, h (q ≫ w), MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

/-- If morphisms out of the base change of `J` are determined by base points, then the Galois
conjugate of the recovered base-change isomorphism along `a` is conjugate to it, as soon as the
local isomorphism at the moved cover point is the one at the identity conjugated by a point of
the cover. -/
theorem homConjugate_of_basePoints (ψ : LocalGroupIso J G U) (a : U.left ⟶ U.left)
    (ha : a ≫ U.hom = U.hom) (u : U ⟶ G.X)
    (h : ∀ x : U ⟶ J.X, ψ.toFun (Over.homMk a ha) x = u * ψ.toFun (𝟙 U) x * u⁻¹)
    (hext : ∀ f f' : ((GroupScheme.baseChange U.hom).obj J).X ⟶
        ((GroupScheme.baseChange U.hom).obj G).X,
      (∀ z : Over.mk (𝟙 U.left) ⟶ ((GroupScheme.baseChange U.hom).obj J).X,
        z ≫ f = z ≫ f') → f = f') :
    HomConjugate ψ.toBaseChangeIso.hom
      ((descentBaseChangeIso U.hom a ha J).inv ≫
        (GroupScheme.baseChange a).map ψ.toBaseChangeIso.hom ≫
        (descentBaseChangeIso U.hom a ha G).hom) := by
  refine ⟨(baseChangePointsEquiv U.hom G (Over.mk (𝟙 U.left))).symm
    (LocalGroupIso.baseChangeTestPoint (Over.mk (𝟙 U.left)) ≫ u), ?_⟩
  apply Grp.hom_ext
  rw [Grp.comp_hom_hom]
  apply hext
  intro z
  exact conj_eq_inner_basePoints ψ a ha u h _ (MulEquiv.apply_symm_apply _ _) z

/-- A base point of the base change of `G` attached to a point `g` of `G` on the cover gives,
on a test scheme `T` over the cover, the point `g` at the projected test point. -/
theorem baseChangePoints_constantPoint (g : U ⟶ G.X) (T : Over U.left) :
    baseChangePointsEquiv U.hom G T (((GroupScheme.baseChange U.hom).obj G).constantPoint
        ((baseChangePointsEquiv U.hom G (Over.mk (𝟙 U.left))).symm
          (LocalGroupIso.baseChangeTestPoint (Over.mk (𝟙 U.left)) ≫ g)) T) =
      LocalGroupIso.baseChangeTestPoint T ≫ g := by
  rw [GroupScheme.constantPoint, baseChangePointsEquiv_naturality, MulEquiv.apply_symm_apply,
    ← Category.assoc, LocalGroupIso.map_comp_baseChangeTestPoint]

/-- If two local isomorphisms on the same cover are compatible with morphisms `j`, `i` up to
conjugation by a point `g` of the cover, then the base changes of `j` and `i` transport the
recovered base-change isomorphisms into each other up to conjugation by the base point
corresponding to `g`. -/
theorem homConjugate_of_compatible {P I : GroupScheme S} (ψ : LocalGroupIso J G U)
    (ρ : LocalGroupIso P I U) (j : P ⟶ J) (i : I ⟶ G) (g : U ⟶ G.X)
    (h : ∀ (V : Over S) (a : V ⟶ U) (z : V ⟶ P.X),
      ρ.toFun a z ≫ i.hom.hom = (a ≫ g) * ψ.toFun a (z ≫ j.hom.hom) * (a ≫ g)⁻¹) :
    HomConjugate ((GroupScheme.baseChange U.hom).map j ≫ ψ.toBaseChangeIso.hom)
      (ρ.toBaseChangeIso.hom ≫ (GroupScheme.baseChange U.hom).map i) := by
  refine (homConjugate_iff_points _ _).mpr
    ⟨(baseChangePointsEquiv U.hom G (Over.mk (𝟙 U.left))).symm
      (LocalGroupIso.baseChangeTestPoint (Over.mk (𝟙 U.left)) ≫ g), fun T x => ?_⟩
  apply (baseChangePointsEquiv U.hom G T).injective
  rw [map_mul, map_mul, map_inv, baseChangePoints_constantPoint, Grp.comp_hom_hom,
    Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc,
    LocalGroupIso.toBaseChangeIso_hom_points, baseChangePointsEquiv_comp,
    baseChangePointsEquiv_comp, LocalGroupIso.toBaseChangeIso_hom_points]
  exact (h _ _ _).symm

end General

section Closure

variable {F : Type} [Field F] {J G : GroupScheme (Spec (CommRingCat.of F))}

/-- The cover `Spec F̄ → Spec F` of an inner identification. -/
abbrev cover (F : Type) [Field F] : Over (Spec (CommRingCat.of F)) :=
  (algSpec (CommRingCat.of F)).obj (op (CommAlgCat.of F (AlgebraicClosure F)))

/-- The inner discrepancy at `σ` compares the local isomorphism at the cover point `Spec σ`
with the one at the identity, on all `F̄`-points. -/
theorem toFun_galois (e : InnerIdentification J G)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (u : Lie.AffinePoints G (AlgebraicClosure F))
    (hu : ∀ x : Lie.AffinePoints J (AlgebraicClosure F),
      Lie.affineMap G σ.toAlgHom (e.ψ.toFun (𝟙 _) x) =
        u * e.ψ.toFun (𝟙 _) (Lie.affineMap J σ.toAlgHom x) * u⁻¹)
    (s : cover F ⟶ cover F)
    (hs : s = (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op)
    (x : cover F ⟶ J.X) :
    e.ψ.toFun s x = u * e.ψ.toFun (𝟙 _) x * u⁻¹ := by
  set y := Lie.affineMap J σ.symm.toAlgHom x
  have hx : x = Lie.affineMap J σ.toAlgHom y := by
    rw [← Lie.affineMap_comp]
    have : σ.toAlgHom.comp σ.symm.toAlgHom = AlgHom.id F (AlgebraicClosure F) := by
      ext t
      simp
    rw [this, Lie.affineMap_id]
  rw [hx, hs]
  calc e.ψ.toFun ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op)
        (Lie.affineMap J σ.toAlgHom y)
      = e.ψ.toFun ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫ 𝟙 _)
          ((algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫ y) := by
        rw [Category.comp_id]
        rfl
    _ = (algSpec (CommRingCat.of F)).map (CommAlgCat.ofHom σ.toAlgHom).op ≫
          e.ψ.toFun (𝟙 _) y := e.ψ.naturality _ _ _
    _ = u * e.ψ.toFun (𝟙 _) (Lie.affineMap J σ.toAlgHom y) * u⁻¹ := hu y

/-- Morphisms from a reduced scheme locally of finite type over `F̄` to a separated one are
determined by their `F̄`-points, stated over the base of the cover. -/
theorem hom_ext_cover {Z Y : Over (cover F).left} [IsReduced Z.left]
    [LocallyOfFiniteType Z.hom] [IsSeparated Y.hom] {f f' : Z ⟶ Y}
    (h : ∀ z : Over.mk (𝟙 (cover F).left) ⟶ Z, z ≫ f = z ≫ f') : f = f' :=
  hom_ext_rationalPoints h

set_option maxHeartbeats 400000 in
/-- An inner identification gives a geometric inner twist. -/
theorem isInnerGeometric (hJ : IsConnectedReductive J) (hG : IsConnectedReductive G)
    (e : InnerIdentification J G) :
    IsInnerGeometric (AlgebraicClosure F) e.ψ.toBaseChangeIso := by
  intro σ
  show HomConjugate e.ψ.toBaseChangeIso.hom
    ((descentBaseChangeIso (cover F).hom _ _ J).inv ≫
      (GroupScheme.baseChange _).map e.ψ.toBaseChangeIso.hom ≫
      (descentBaseChangeIso (cover F).hom _ _ G).hom)
  obtain ⟨u, hu⟩ := e.inner σ
  have : Smooth J.X.hom := hJ.smooth
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth ((GroupScheme.baseChange (cover F).hom).obj J).X.hom := by
    change Smooth (Limits.pullback.snd J.X.hom (cover F).hom)
    infer_instance
  have hlft : LocallyOfFiniteType ((GroupScheme.baseChange (cover F).hom).obj J).X.hom := by
    change LocallyOfFiniteType (Limits.pullback.snd J.X.hom (cover F).hom)
    infer_instance
  have hred : IsReduced ((GroupScheme.baseChange (cover F).hom).obj J).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      (AlgebraicClosure F) _ ((GroupScheme.baseChange (cover F).hom).obj J).X.hom
  have hsep : IsSeparated ((GroupScheme.baseChange (cover F).hom).obj G).X.hom := by
    change IsSeparated (Limits.pullback.snd G.X.hom (cover F).hom)
    infer_instance
  refine homConjugate_of_basePoints e.ψ _ _ u ?_ ?_
  · intro x
    exact toFun_galois e σ u hu _ (by apply Over.OverMorphism.ext; rfl) x
  · intro f f' hff
    exact hom_ext_cover hff

end Closure

/-- An inner identification of connected reductive groups is a geometric inner twist, and
test-wise compatibility of inner identifications with morphisms `j`, `i` up to conjugation
transports the recovered base-change isomorphisms into each other up to conjugation. -/
theorem geometricTwist : GeometricTwistStatement := by
  intro F _ J G hJ hG e
  refine ⟨isInnerGeometric hJ hG e, ?_⟩
  intro P I j i r g h
  exact homConjugate_of_compatible e.ψ r.ψ j i g h

end GeometricTwist

end

end Langlands.Stabilization.Singular
