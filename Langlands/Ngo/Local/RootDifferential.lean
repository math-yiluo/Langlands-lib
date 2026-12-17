import Langlands.Ngo.Local.ArcComparison
import Langlands.Ngo.CameralRootRegular
import Langlands.GroupScheme.FixedWeil.Differential

/-! # Infinitesimal comparison for the cameral root condition -/

noncomputable section

universe u v z

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct

namespace Langlands.GroupScheme.FixedWeil

variable {R B X : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup X]
  (S : Type u) [CommRing S] [Algebra R S] {W : Type v} [Group W]
  (ρ : W →* (B →ₐ[R] B)) (τ : W →* (X ≃ₗ[ℤ] X))
  {G : GroupScheme (Spec (CommRingCat.of R))}
  (j : G.affinePointFunctor ⟶ pointFunctor ρ τ)

private theorem transport_range {D : Type*} [Category* D]
    {M N F E : D ⥤ GrpCat.{u}} (c : M ≅ N) (j : N ⟶ F) (d : F ≅ E)
    (A : D) {p : E.obj A} (h : d.inv.app A p ∈ Set.range (j.app A)) :
    p ∈ Set.range ((c.hom ≫ j ≫ d.hom).app A) := by
  obtain ⟨q, hq⟩ := h
  refine ⟨c.inv.app A q, ?_⟩
  change d.hom.app A (j.app A (c.hom.app A (c.inv.app A q))) = p
  rw [show c.hom.app A (c.inv.app A q) = q from ConcreteCategory.congr_hom
    (c.inv_hom_id_app A) q, hq]
  exact ConcreteCategory.congr_hom (d.inv_hom_id_app A) p

set_option maxHeartbeats 600000 in
/-- It suffices to lift dual points over the identity on the original
functor, viewing the dual numbers of the new base by restriction of scalars. -/
theorem tangentComparison_base (hinj : ∀ A, Function.Injective (j.app A))
    (hlift : ∀ p : points ρ τ ((AffineWeil.restrictScalars R S).obj (dualTest S)),
      map ρ τ ((AffineWeil.restrictScalars R S).map (reduceTest S)) p = 1 →
      p ∈ Set.range (j.app ((AffineWeil.restrictScalars R S).obj (dualTest S)))) :
    TangentComparison (baseComparison S ρ τ j) := by
  let c := AffinePointComparison.scalarIso S G
  let d := baseIso S ρ τ
  refine ⟨fun A x y h => ?_, fun p hp => ?_⟩
  · change d.hom.app A (j.app _ (c.hom.app A x)) =
      d.hom.app A (j.app _ (c.hom.app A y)) at h
    have he := (ConcreteCategory.congr_hom (d.hom_inv_id_app A) (j.app _ (c.hom.app A x))).symm.trans
      ((congrArg (fun q => d.inv.app A q) h).trans
        (ConcreteCategory.congr_hom (d.hom_inv_id_app A) (j.app _ (c.hom.app A y))))
    exact (ConcreteCategory.congr_hom (c.hom_inv_id_app A) x).symm.trans
      ((congrArg (fun q => c.inv.app A q) (hinj _ he)).trans
        (ConcreteCategory.congr_hom (c.hom_inv_id_app A) y))
  · have he := (ConcreteCategory.congr_hom (d.inv.naturality (reduceTest S)) p).symm
    have hq : map ρ τ ((AffineWeil.restrictScalars R S).map (reduceTest S))
        (d.inv.app (dualTest S) p) = 1 := by
      refine he.trans ?_
      change d.inv.app _ (map _ _ (reduceTest S) p) = _
      rw [hp]
      exact map_one _
    exact transport_range c (Functor.whiskerLeft (AffineWeil.restrictScalars R S) j) d
      (dualTest S) (p := p) (hlift _ hq)

private def zeroSection : CommAlgCat.of (CommRingCat.of S) S ⟶ dualTest S :=
  CommAlgCat.ofHom (Algebra.ofId S (DualNumber S))

private theorem field_reduction {L : Type u} [Field L]
    {A D : CommAlgCat.{u} (CommRingCat.of R)} (f : D ⟶ A) (g : A ⟶ D)
    (hz : ∀ z : D, (z - g (f z)) * (z - g (f z)) = 0)
    (x : B ⊗[R] D →+* L) (y : B ⊗[R] D) :
    x y = x (Algebra.TensorProduct.map (AlgHom.id R B) g.hom
      (Algebra.TensorProduct.map (AlgHom.id R B) f.hom y)) := by
  induction y using TensorProduct.inductionOn with
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | tmul b z =>
    change x (b ⊗ₜ[R] z) = x (b ⊗ₜ[R] g (f z))
    apply sub_eq_zero.mp
    rw [← map_sub, ← TensorProduct.tmul_sub]
    apply mul_self_eq_zero.mp
    rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, hz, TensorProduct.tmul_zero, map_zero]

private theorem field_value {L : Type u} [Field L]
    {A D : CommAlgCat.{u} (CommRingCat.of R)} (f : D ⟶ A) (g : A ⟶ D)
    (hz : ∀ z : D, (z - g (f z)) * (z - g (f z)) = 0)
    (p : points ρ τ D) (hp : map ρ τ f p = 1) (x : B ⊗[R] D →+* L) (v : X) :
    x (p.val (.ofAdd v) : B ⊗[R] D) = 1 := by
  have h : Algebra.TensorProduct.map (AlgHom.id R B) f.hom (p.val (.ofAdd v) : B ⊗[R] D) = 1 :=
    congrArg (fun t : points ρ τ A => (t.val (.ofAdd v) : B ⊗[R] A)) hp
  rw [field_reduction f g hz x, h, map_one, map_one]

private theorem dual_square_zero (z : (AffineWeil.restrictScalars R S).obj (dualTest S)) :
    let f := (AffineWeil.restrictScalars R S).map (reduceTest S)
    let g := (AffineWeil.restrictScalars R S).map (zeroSection S)
    (z - g (f z)) * (z - g (f z)) = 0 := by
  let r : DualNumber S := z
  change (r - TrivSqZeroExt.inl r.fst) * (r - TrivSqZeroExt.inl r.fst) = 0
  have h : r - TrivSqZeroExt.inl r.fst = TrivSqZeroExt.inr r.snd :=
    sub_eq_iff_eq_add'.mpr (TrivSqZeroExt.inl_fst_add_inr_snd_eq r).symm
  rw [h, TrivSqZeroExt.inr_mul_inr]

end Langlands.GroupScheme.FixedWeil

namespace Langlands.Ngo.Cameral

variable {K : Type u} [Field K] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (S : Type u) [CommRing S] [Algebra (toralInvariants K P) S]

open FixedWeil

set_option maxHeartbeats 600000 in
/-- A dual point reducing to the identity satisfies the root condition on
the pullback of the universal cover. -/
theorem mem_rootPoints_dual
    (p : fixedPoints K P ((AffineWeil.restrictScalars (toralInvariants K P) S).obj (dualTest S)))
    (hp : map (toralInvariantAction K P) (Local.characterAction P)
      ((AffineWeil.restrictScalars (toralInvariants K P) S).map (reduceTest S)) p = 1) :
    p ∈ rootPoints K P _ := by
  intro L _ _ x i _
  exact field_value (toralInvariantAction K P) (Local.characterAction P)
    ((AffineWeil.restrictScalars (toralInvariants K P) S).map (reduceTest S))
    ((AffineWeil.restrictScalars (toralInvariants K P) S).map (zeroSection S))
    (dual_square_zero S) p hp x (P.root i)

variable {G : GroupScheme (Spec (CommRingCat.of (toralInvariants K P)))}
  (e : G.affinePointFunctor ≅ rootFunctor K P)

/-- The cameral root subgroup has the same tangent module at the identity
as the fixed Weil group after any base change. -/
theorem tangentComparison_root :
    TangentComparison (baseComparison S (toralInvariantAction K P) (Local.characterAction P)
      (e.hom ≫ inclusion K P)) := by
  apply tangentComparison_base
  · intro A x y h
    have he : e.hom.app A x = e.hom.app A y := Subtype.ext h
    simpa using congrArg (fun q => e.inv.app A q) he
  · intro p hp
    let A := (AffineWeil.restrictScalars (toralInvariants K P) S).obj (dualTest S)
    let q : (rootFunctor K P).obj A := ⟨p, mem_rootPoints_dual S p hp⟩
    refine ⟨e.inv.app A q, ?_⟩
    exact congrArg (fun t => (inclusion K P).app A t)
      (ConcreteCategory.congr_hom (e.inv_hom_id_app A) q)

end Langlands.Ngo.Cameral

namespace Langlands.Ngo.Local

variable {K : Type u} [Field K] {ι : Type v} {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  (a : toralInvariants K P →ₐ[K] PowerSeries K)
  {J : CommGroupScheme (Spec (CommRingCat.of (toralInvariants K P)))}
  (e : affinePointFunctor J.toGrp ≅ Cameral.rootFunctor K P)

/-- Comparison on the disc obtained by forgetting the root conditions. -/
def arcRootComparison : affinePointFunctor (arcGroup a J).toGrp ⟶
    FixedWeil.pointFunctor (cameralAction a) (characterAction P) :=
  arcComparison (J := J) a (e.hom ≫ Cameral.inclusion K P)

theorem tangentComparison_arcRoot :
    FixedWeil.TangentComparison (arcRootComparison a e) := by
  let _ := a.toRingHom.toAlgebra
  exact Cameral.tangentComparison_root (PowerSeries K) e

theorem isIso_arcRootComparison [Finite ι] {b : P.Base} (hg : GoodCharacteristic K b)
    (ha : a (rootDiscriminant K P) ≠ 0) :
    IsIso (Functor.whiskerLeft (AffineWeil.restrictScalars (PowerSeries K) (LaurentSeries K))
      (arcRootComparison a e)) := by
  apply isIso_arcComparison (J := J) a (e.hom ≫ Cameral.inclusion K P) ha
  intro A _ _ hu
  rw [Functor.whiskerLeft_comp]
  have := Cameral.isIso_inclusion hg A hu
  infer_instance

end Langlands.Ngo.Local
