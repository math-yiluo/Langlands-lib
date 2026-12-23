import Langlands.Stabilization.Elliptic.RegularGeometricOrbit
import Langlands.Endoscopy.Weighted.ToralOrbitDescent
import Langlands.GroupScheme.LocalGroupIsoBaseChangeNaturality
import Langlands.GroupScheme.PointCentralizer
import Langlands.GroupScheme.SchemeActionRationalOrbit
import Langlands.AlgebraicGeometry.ReducedSubscheme

/-! # Descent of the geometric conjugacy class of an inner transfer -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic

open GroupScheme GroupScheme.GaloisPointComparison Endoscopy.Weighted.TorusFixedOrbit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private theorem equiv_conjugacy {A B : Type*} [Group A] [Group B] (f : A ≃* B) (a b : A) :
    IsConj (f a) (f b) ↔ IsConj a b := by
  refine ⟨fun h => ?_, f.toMonoidHom.map_isConj⟩
  simpa using f.symm.toMonoidHom.map_isConj h

private theorem torus_orbit {k : Type} [Field k] [IsAlgClosed k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [Smooth H.X.hom] [IsAffineHom H.X.hom]
    [ConnectedSpace H.X.left] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {i : T.toGrp ⟶ H} (hi : IsMaximalTorus i) (x : rationalPoints T.toGrp) :
    ∃ Z : Set H.X.left, IsClosed Z ∧ ∀ y : rationalPoints H,
      y.left (IsLocalRing.closedPoint k) ∈ Z ↔ IsConj (rationalPoints.map i x) y := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨Z, hZ, h⟩ := exists_isClosed_orbit_of_torus (conjugationSchemeAction H) hi
    (rationalPoints.map i x) (by
      intro t
      rw [conjugationSchemeAction_act]
      change rationalPoints.map i t * rationalPoints.map i x * (rationalPoints.map i t)⁻¹ = _
      rw [← map_mul, mul_comm, map_mul, mul_inv_cancel_right])
  refine ⟨Z, hZ, fun y => (h y).trans ?_⟩
  rw [isConj_iff]
  exact exists_congr fun g => by rw [conjugationSchemeAction_act, eq_comm]

variable {F : Type} [Field F] {J G : GroupScheme (Spec (CommRingCat.of F))}
local notation "K" => AlgebraicClosure F
local notation "pt" => IsLocalRing.closedPoint K

private theorem transfer_compatibility (e : InnerIdentification J G)
    (x : rationalPoints (baseChanged F K J)) :
    baseChangeCoeffEquiv F K G (rationalPoints.map e.ψ.toBaseChangeIso.hom x) =
      e.ψ.toFun (𝟙 _) (baseChangeCoeffEquiv F K J x) := by
  have hx : ((LocalGroupIso.coverPointsEquiv J (𝟙 _)).symm
      (baseChangeCoeffEquiv F K J x)).left = x.left := by
    rw [LocalGroupIso.coverPointsEquiv_symm_left]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, baseChangeCoeffEquiv_left]
      rfl
    · rw [pullback.lift_snd]
      exact (Over.w x).symm
  apply Over.OverMorphism.ext
  conv_rhs => rw [← LocalGroupIso.ofBaseChangeIso_toBaseChangeIso e.ψ,
    LocalGroupIso.ofBaseChangeIso_toFun_left, hx]
  rw [baseChangeCoeffEquiv_left, rationalPoints.map_apply, Over.comp_left, Category.assoc]
  rfl

private theorem orbit_over_closure [NumberField F] (e : InnerIdentification J G)
    (hJ : IsConnectedReductive J) (z : StrongClass F J) :
    ∃ Z : Set (baseChanged F K G).X.left, IsClosed Z ∧
      ∀ y : rationalPoints (baseChanged F K G),
        y.left pt ∈ Z ↔ IsConj (e.point z) (baseChangeCoeffEquiv F K G y) := by
  have : Smooth J.X.hom := hJ.smooth
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have h := hJ.baseChange_toAlgebraicClosure
  have : Smooth (baseChanged F K J).X.hom := h.smooth
  have : IsAffineHom (baseChanged F K J).X.hom := h.isAffineHom
  have : ConnectedSpace (baseChanged F K J).X.left := h.connectedSpace
  let a := z.rep.a
  have hi := (maximalTorusBaseChange F K J a.torus a.inclusion
    a.isMaximal.1 a.isMaximal.2.1).1 a.isMaximal
  let t : rationalPoints (baseChanged F K a.torus.toGrp) :=
    (baseChangeCoeffEquiv F K a.torus.toGrp).symm (extendSection F a.torus.toGrp K z.rep.t)
  let x := rationalPoints.map ((GroupScheme.baseChange (baseMap F K)).map a.inclusion) t
  have hx : baseChangeCoeffEquiv F K J x = extendSection F J K z.rep.element := by
    dsimp only [x, t]
    rw [baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply, affinePointsTarget_apply]
    exact Category.assoc _ _ _
  obtain ⟨Z, hZ, hmem⟩ := torus_orbit hi t
  let u := e.ψ.toBaseChangeIso
  refine ⟨u.inv.hom.hom.left ⁻¹' Z, hZ.preimage u.inv.hom.hom.left.continuous, fun y => ?_⟩
  let y' : rationalPoints (baseChanged F K J) := rationalPoints.map u.inv y
  have hy : rationalPoints.map u.hom y' = y := by
    change (y ≫ u.inv.hom.hom) ≫ u.hom.hom.hom = y
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom]
    exact Category.comp_id y
  have hxy : e.ψ.toFun (𝟙 _) (baseChangeCoeffEquiv F K J y') = baseChangeCoeffEquiv F K G y := by
    rw [← transfer_compatibility, hy]
  refine (hmem y').trans ?_
  change IsConj x y' ↔ IsConj (e.ψ.toFun (𝟙 _) (extendSection F J K z.rep.element)) _
  rw [← hx, ← hxy, equiv_conjugacy, equiv_conjugacy]

private theorem compare_embeddings {L : Type} [Field L]
    (a c : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of K))
    (h : a ≫ baseMap F K = c ≫ baseMap F K) :
    ∃ σ : Gal(K/F), a = c ≫ Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) := by
  obtain ⟨i, rfl⟩ := Spec.map_surjective a
  obtain ⟨j, rfl⟩ := Spec.map_surjective c
  unfold baseMap at h
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
  let : Algebra K L := j.hom.toAlgebra
  let : Algebra F L := (j.hom.comp (algebraMap F K)).toAlgebra
  let : IsScalarTower F K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let b : K →ₐ[F] L := { i.hom with commutes' := fun x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x }
  refine ⟨b.restrictNormal' K, ?_⟩
  rw [← Spec.map_comp, Spec.map_inj]
  ext x
  exact (b.restrictNormal_commutes K x).symm

private theorem lift_fibre (x : Lie.AffinePoints G K) (v : ↥(pullback G.X.hom (baseMap F K)))
    (hv : pullback.fst G.X.hom (baseMap F K) v = x.left pt) :
    ∃ (σ : Gal(K/F)) (y : rationalPoints (baseChanged F K G)),
      baseChangeCoeffEquiv F K G y = Lie.affineMap G σ.toAlgHom x ∧ y.left pt = v := by
  let π := pullback.fst G.X.hom (baseMap F K)
  let q := pullback.snd G.X.hom (baseMap F K)
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback (f := x.left) (g := π)
    pt v hv.symm
  let X := pullback x.left π
  let L := X.residueField w
  let r := X.fromSpecResidueField w
  let a := r ≫ pullback.fst x.left π
  let b := r ≫ pullback.snd x.left π
  let c := b ≫ q
  have hab : a ≫ x.left = b ≫ π := by
    dsimp only [a, b]
    rw [Category.assoc, pullback.condition, Category.assoc]
  have hac : a ≫ baseMap F K = c ≫ baseMap F K := by
    have hx : x.left ≫ G.X.hom = baseMap F K := Over.w x
    have hπ : π ≫ G.X.hom = q ≫ baseMap F K := pullback.condition
    exact calc
      _ = (a ≫ x.left) ≫ G.X.hom := by rw [Category.assoc a x.left, hx]
      _ = _ := by rw [hab, Category.assoc b π, hπ, ← Category.assoc b q]
  obtain ⟨σ, hσ⟩ := compare_embeddings (L := L) a c hac
  let y := (baseChangeCoeffEquiv F K G).symm (Lie.affineMap G σ.toAlgHom x)
  have hy : baseChangeCoeffEquiv F K G y = Lie.affineMap G σ.toAlgHom x :=
    (baseChangeCoeffEquiv F K G).apply_symm_apply _
  have hb : b = c ≫ y.left := by
    have hyπ : y.left ≫ π = Spec.map (CommRingCat.ofHom σ.toAlgHom.toRingHom) ≫ x.left := by
      rw [← baseChangeCoeffEquiv_left, hy, Lie.affineMap_apply]
      rfl
    have hyq : y.left ≫ q = 𝟙 _ := Over.w y
    apply pullback.hom_ext
    · change b ≫ π = (c ≫ y.left) ≫ π
      rw [← hab, hσ, Category.assoc c y.left, hyπ]
      exact Category.assoc _ _ _
    · change b ≫ q = (c ≫ y.left) ≫ q
      rw [Category.assoc c y.left, hyq]
      exact (Category.comp_id c).symm
  refine ⟨σ, y, hy, ?_⟩
  let s := IsLocalRing.closedPoint L
  have hbs : b s = v := by
    dsimp only [b, r]
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply, hw]
  rw [hb, Scheme.Hom.comp_apply, Subsingleton.elim (c s) pt] at hbs
  exact hbs

private theorem galois_conjugate [NumberField F] (e : InnerIdentification J G)
    (z : StrongClass F J) (σ : Gal(K/F)) :
    IsConj (e.point z) (Lie.affineMap G σ.toAlgHom (e.point z)) := by
  let x := extendSection F J K z.rep.element
  have hx : Lie.affineMap J σ.toAlgHom x = x := by
    rw [Lie.affineMap_apply]
    change _ ≫ toUnit _ ≫ z.rep.element = toUnit _ ≫ z.rep.element
    rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  obtain ⟨u, hu⟩ := e.inner σ
  refine isConj_iff.mpr ⟨u, ?_⟩
  exact ((hu x).trans (by rw [hx]; rfl)).symm

private theorem orbit_on_base [NumberField F] (e : InnerIdentification J G)
    (hJ : IsConnectedReductive J) (z : StrongClass F J) :
    ∃ W : TopologicalSpace.Closeds G.X.left, ∀ x : Lie.AffinePoints G K,
      x.left pt ∈ W ↔ IsConj (e.point z) x := by
  obtain ⟨Z, hZ, hmem⟩ := orbit_over_closure e hJ z
  let π := pullback.fst G.X.hom (baseMap F K)
  have hπ : IsClosedMap π := by
    have : IsIntegralHom (baseMap F K) :=
      IsIntegralHom.SpecMap_iff.2 (algebraMap_isIntegral_iff.2 inferInstance)
    exact Scheme.Hom.isClosedMap (pullback.fst G.X.hom (baseMap F K))
  refine ⟨⟨π '' Z, hπ Z hZ⟩, fun x => ?_⟩
  change x.left pt ∈ π '' Z ↔ _
  constructor
  · rintro ⟨v, hv, hvx⟩
    obtain ⟨σ, y, hy, hyv⟩ := lift_fibre x v hvx
    have h := (hmem y).mp (hyv.symm ▸ hv)
    rw [hy] at h
    have hinv : σ.symm.toAlgHom.comp σ.toAlgHom = AlgHom.id F K := by
      ext a
      exact σ.symm_apply_apply a
    have hh := (Lie.affineMap G σ.symm.toAlgHom).map_isConj h
    rw [← Lie.affineMap_comp, hinv, Lie.affineMap_id] at hh
    exact (galois_conjugate e z σ.symm).trans hh
  · intro h
    let y := (baseChangeCoeffEquiv F K G).symm x
    have hy : baseChangeCoeffEquiv F K G y = x := (baseChangeCoeffEquiv F K G).apply_symm_apply _
    refine ⟨y.left pt, (hmem y).mpr (by rw [hy]; exact h), ?_⟩
    have he : y.left ≫ π = x.left := (baseChangeCoeffEquiv_left F K G y).symm.trans
      (congrArg (fun p => p.left) hy)
    exact (Scheme.Hom.comp_apply y.left π pt).symm.trans (congrArg (fun f => f pt) he)

open Langlands.AlgebraicGeometry.ReducedSubscheme

/-- The inner transfer of the elliptic representative determines a reduced closed geometric
conjugacy class over the ground field. -/
theorem regularGeometricOrbit : RegularGeometricOrbitStatement := by
  intro F _ _ J G _ _ e hJ _ z
  obtain ⟨W, hmem⟩ := orbit_on_base e hJ z
  let I := Scheme.IdealSheafData.vanishingIdeal W
  let O := Over.mk (I.subschemeι ≫ G.X.hom)
  let i : O ⟶ G.X := Over.homMk I.subschemeι rfl
  have hr : Set.range I.subschemeι = W := range_subschemeι_vanishingIdeal W
  refine ⟨O, i, inferInstanceAs (IsClosedImmersion I.subschemeι),
    isReduced_vanishingIdeal_subscheme W, fun x => ?_⟩
  rw [← hmem x]
  change _ ↔ x.left (IsLocalRing.closedPoint (AlgebraicClosure F)) ∈ (W : Set G.X.left)
  rw [← hr]
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.left (IsLocalRing.closedPoint (AlgebraicClosure F)),
      (Scheme.Hom.comp_apply p.left I.subschemeι _).symm⟩
  · intro h
    obtain ⟨p, hp⟩ := exists_rationalPoint_lift_of_mem_range I.subschemeι x.left h
    have hw : p ≫ I.subschemeι ≫ G.X.hom = _ :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G.X.hom) hp).trans (Over.w x))
    exact ⟨Over.homMk p hw, Over.OverMorphism.ext hp⟩

end Langlands.Stabilization.Elliptic
