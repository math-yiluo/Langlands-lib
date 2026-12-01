import WeilConjectures.AlgebraicGeometry.Picard.Group
import WeilConjectures.AlgebraicGeometry.Picard.Jacobian

/-! # Points of schemes representing Picard functors as classes of line bundles -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

section PicardClass

variable {S X : Scheme.{u}} {f : X ⟶ S} {A : Over S} [GrpObj A]
  (e : (picardFunctor f).obj.RepresentableBy A)

/-- The point of a scheme `A` representing `Pic_{X/S}` classifying the image of a line bundle
on `X ×_S T` in `Pic_{X/S}(T)`. -/
def picardClass (T : Over S) (L : (pullback f T.hom).Pic) : T ⟶ A :=
  e.homEquiv.symm ((toPicardFunctor f).app (op T) L)

omit [GrpObj A] in
theorem picardClass_map {T T' : Over S} (a : T' ⟶ T) (L : (pullback f T.hom).Pic) :
    picardClass e T' (Scheme.Pic.map (baseChangeMap f a) L) = a ≫ picardClass e T L := by
  rw [picardClass, picardClass, Functor.RepresentableBy.comp_homEquiv_symm]
  congr 1
  exact NatTrans.naturality_apply (toPicardFunctor f) a.op L

variable {e}

theorem picardClass_mul (he : IsPicardMul f e) {T : Over S} (L M : (pullback f T.hom).Pic) :
    picardClass e T (L * M) = picardClass e T L * picardClass e T M :=
  he L M

theorem picardClass_one (he : IsPicardMul f e) (T : Over S) : picardClass e T 1 = 1 := by
  have h := picardClass_mul he (T := T) 1 1
  rw [mul_one] at h
  exact left_eq_mul.mp h

theorem picardClass_eq_one_iff (he : IsPicardMul f e)
    (hf : ∀ T : Over S, IsIso (pushforwardUnitMap (pullback.snd f T.hom)))
    {T : Over S} (L : (pullback f T.hom).Pic) :
    picardClass e T L = 1 ↔ L ∈ (Scheme.Pic.mapHom (pullback.snd f T.hom)).range := by
  rw [range_pic_mapHom_snd_eq_ker_toPicardFunctorHom f hf T, MonoidHom.mem_ker,
    ← picardClass_one he T, picardClass, picardClass, e.homEquiv.symm.injective.eq_iff,
    toPicardFunctorHom_apply]
  constructor
  · intro h
    rw [h]
    exact (toPicardFunctorHom f T).map_one
  · intro h
    rw [h]
    exact ((toPicardFunctorHom f T).map_one).symm

theorem picardClass_eq_iff (he : IsPicardMul f e)
    (hf : ∀ T : Over S, IsIso (pushforwardUnitMap (pullback.snd f T.hom)))
    {T : Over S} (L M : (pullback f T.hom).Pic) :
    picardClass e T L = picardClass e T M ↔
      ∃ N : T.left.Pic, L = M * Scheme.Pic.map (pullback.snd f T.hom) N := by
  have hinv : picardClass e T M⁻¹ = (picardClass e T M)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← picardClass_mul he, inv_mul_cancel, picardClass_one he]
  have h : picardClass e T L = picardClass e T M ↔ picardClass e T (M⁻¹ * L) = 1 := by
    rw [picardClass_mul he, hinv, inv_mul_eq_one, eq_comm]
  rw [h, picardClass_eq_one_iff he hf]
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [Scheme.Pic.mapHom_apply] at hN
    rw [hN, mul_inv_cancel_left]
  · rintro ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [Scheme.Pic.mapHom_apply, hN, inv_mul_cancel_left]

omit [GrpObj A] in
theorem picardClass_surjective (σ : S ⟶ X) (hσ : σ ≫ f = 𝟙 S)
    (hf : ∀ T : Over S, IsIso (pushforwardUnitMap (pullback.snd f T.hom)))
    (T : Over S) : Function.Surjective (picardClass e T) := by
  intro x
  obtain ⟨L, hL⟩ := surjective_toPicardFunctorHom f σ hσ hf T (e.homEquiv x)
  exact ⟨L, by rw [picardClass, ← toPicardFunctorHom_apply, hL, Equiv.symm_apply_apply]⟩

end PicardClass

section DegreeZeroClass

variable {k : Type u} [Field k] {C : Scheme.{u}} {c : C ⟶ Spec (.of k)}
  {J : Over (Spec (.of k))} [GrpObj J] (r : (picardFunctorDegree c 0).obj.RepresentableBy J)

/-- The point of a scheme `J` representing `Pic⁰_{C/k}` classifying the image of a line bundle
of fibrewise degree zero on `C ×_k T`. -/
def degreeZeroClass (T : Over (Spec (.of k)))
    (x : (picardSubfunctorDegree c 0).toFunctor.obj (op T)) : T ⟶ J :=
  r.homEquiv.symm ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
    (picardSubfunctorDegree c 0).toFunctor).app (op T) x)

omit [GrpObj J] in
theorem degreeZeroClass_map {T T' : Over (Spec (.of k))} (a : T' ⟶ T)
    (x : (picardSubfunctorDegree c 0).toFunctor.obj (op T)) :
    degreeZeroClass r T' ((picardSubfunctorDegree c 0).toFunctor.map a.op x) =
      a ≫ degreeZeroClass r T x :=
  (congrArg r.homEquiv.symm (NatTrans.naturality_apply
    (toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (picardSubfunctorDegree c 0).toFunctor) a.op x)).trans
    (r.comp_homEquiv_symm _ a).symm

omit [GrpObj J] in
/-- The image of a degree-zero class in `Pic_{C/k}` is the image of the line bundle. -/
theorem picardFunctorDegreeι_degreeZeroClass {T : Over (Spec (.of k))}
    (x : (picardSubfunctorDegree c 0).toFunctor.obj (op T)) :
    (picardFunctorDegreeι c 0).hom.app _ (r.homEquiv (degreeZeroClass r T x)) =
      (toPicardFunctor c).app (op T) x.1 :=
  (congrArg ((picardFunctorDegreeι c 0).hom.app (op T)) (r.homEquiv.apply_symm_apply _)).trans
    (picardFunctorDegreeι_app_toSheafify c 0 x)

omit [GrpObj J] in
/-- Two degree-zero classes agree exactly when the line bundles have the same image in
`Pic_{C/k}`. -/
theorem degreeZeroClass_eq_iff {T : Over (Spec (.of k))}
    (x y : (picardSubfunctorDegree c 0).toFunctor.obj (op T)) :
    degreeZeroClass r T x = degreeZeroClass r T y ↔
      (toPicardFunctor c).app (op T) x.1 = (toPicardFunctor c).app (op T) y.1 := by
  rw [← picardFunctorDegreeι_degreeZeroClass r x, ← picardFunctorDegreeι_degreeZeroClass r y,
    (injective_picardFunctorDegreeι_app c 0 T).eq_iff, r.homEquiv.injective.eq_iff]

variable {r}

theorem degreeZeroClass_mul (hr : IsPicardZeroMul c r) {T : Over (Spec (.of k))}
    (L M : (pullback c T.hom).Pic) (hL : L ∈ (picardSubfunctorDegree c 0).obj (op T))
    (hM : M ∈ (picardSubfunctorDegree c 0).obj (op T))
    (hLM : L * M ∈ (picardSubfunctorDegree c 0).obj (op T)) :
    degreeZeroClass r T ⟨L * M, hLM⟩ =
      degreeZeroClass r T ⟨L, hL⟩ * degreeZeroClass r T ⟨M, hM⟩ :=
  hr L M hL hM hLM

theorem degreeZeroClass_one (hr : IsPicardZeroMul c r) (T : Over (Spec (.of k)))
    (h1 : (1 : (pullback c T.hom).Pic) ∈ (picardSubfunctorDegree c 0).obj (op T)) :
    degreeZeroClass r T ⟨(1 : (pullback c T.hom).Pic), h1⟩ = 1 := by
  have h11 : (1 : (pullback c T.hom).Pic) * 1 ∈ (picardSubfunctorDegree c 0).obj (op T) := by
    rw [mul_one]; exact h1
  have h := degreeZeroClass_mul hr (T := T) 1 1 h1 h1 h11
  have e : (⟨(1 : (pullback c T.hom).Pic) * 1, h11⟩ :
      (picardSubfunctorDegree c 0).toFunctor.obj (op T)) =
      ⟨(1 : (pullback c T.hom).Pic), h1⟩ :=
    Subtype.ext (mul_one (1 : (pullback c T.hom).Pic))
  exact left_eq_mul.mp ((congrArg (degreeZeroClass r T) e).symm.trans h)

theorem degreeZeroClass_eq_one_iff [SmoothOfRelativeDimension 1 c] [IsProper c]
    (hr : IsPicardZeroMul c r)
    (hc : ∀ T : Over (Spec (.of k)), IsIso (pushforwardUnitMap (pullback.snd c T.hom)))
    {T : Over (Spec (.of k))} (x : (picardSubfunctorDegree c 0).toFunctor.obj (op T)) :
    degreeZeroClass r T x = 1 ↔ x.1 ∈ (Scheme.Pic.mapHom (pullback.snd c T.hom)).range := by
  have h1 : (1 : (pullback c T.hom).Pic) ∈ (picardSubfunctorDegree c 0).obj (op T) :=
    (picardSubgroupDegreeZero c T).one_mem
  rw [← degreeZeroClass_one hr T h1, degreeZeroClass_eq_iff,
    range_pic_mapHom_snd_eq_ker_toPicardFunctorHom c hc T]
  have key : ∀ L : (pullback c T.hom).Pic,
      (toPicardFunctor c).app (op T) L =
          (toPicardFunctor c).app (op T) (1 : (pullback c T.hom).Pic) ↔
        L ∈ (toPicardFunctorHom c T).ker := fun L ↦
    ⟨fun h ↦ MonoidHom.mem_ker.2 (h.trans (toPicardFunctorHom c T).map_one),
      fun h ↦ (MonoidHom.mem_ker.1 h).trans (toPicardFunctorHom c T).map_one.symm⟩
  exact key x.1

omit [GrpObj J] in
/-- Every point of `J` is the class of a line bundle of fibrewise degree zero. -/
theorem exists_degreeZeroClass_eq [IsProper c] [LocallyOfFinitePresentation c]
    (σ : Spec (.of k) ⟶ C) (hσ : σ ≫ c = 𝟙 _)
    (hc : ∀ T : Over (Spec (.of k)), IsIso (pushforwardUnitMap (pullback.snd c T.hom)))
    {T : Over (Spec (.of k))} (y : T ⟶ J) :
    ∃ x : (picardSubfunctorDegree c 0).toFunctor.obj (op T), degreeZeroClass r T x = y := by
  obtain ⟨L, hL⟩ := surjective_toPicardFunctorHom c σ hσ hc T
    ((picardFunctorDegreeι c 0).hom.app _ (r.homEquiv y))
  have hdeg : L ∈ (picardSubfunctorDegree c 0).obj (op T) :=
    (mem_picardSubfunctorDegree_iff c 0 (T := T) L).2 fun t ↦
      (congrFun (picardDegree_toPicardFunctor c (T := T) L) t).symm.trans
        ((congrArg (picardDegree c · t) hL).trans
          (picardDegree_picardFunctorDegreeι c 0 (r.homEquiv y) t))
  refine ⟨⟨L, hdeg⟩, r.homEquiv.injective ?_⟩
  apply injective_picardFunctorDegreeι_app c 0 T
  rw [picardFunctorDegreeι_degreeZeroClass]
  exact hL

end DegreeZeroClass

end Langlands.AbelianScheme
