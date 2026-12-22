import Langlands.Endoscopy.Weighted.CoverInnerAction

/-! # Computing the generic action using local torus lifts -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.RationalLie.CoverLieMotion

open GroupScheme AutomorphicAction
universe u

set_option maxRecDepth 4096
set_option maxHeartbeats 1400000

section Generic
variable {R F : Type u} [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
  {H G : GroupScheme (Spec (CommRingCat.of F))}
  {N : IntegralModel R F H} {M : IntegralModel R F G}
  {T : Over (Spec (CommRingCat.of F))}

/-- Evaluate a generic point of the given group in its integral model,
    on the same test scheme considered over the integral base. -/
def modelPoint (M : IntegralModel R F G) (T : Over (Spec (CommRingCat.of F))) :
    (T ⟶ G.X) →* ((Over.map (Spec.algebraMap R F)).obj T ⟶ M.group.X) :=
  (baseChangePointsEquiv (Spec.algebraMap R F) M.group T).toMonoidHom.comp
    ((yonedaGrp.map M.genericIso.inv).app (Opposite.op T)).hom

theorem modelPoint_injective (M : IntegralModel R F G) (T : Over (Spec (CommRingCat.of F))) :
    Function.Injective (modelPoint M T) := by
  intro x y h
  have he : x ≫ M.genericIso.inv.hom.hom = y ≫ M.genericIso.inv.hom.hom :=
    (baseChangePointsEquiv (Spec.algebraMap R F) M.group T).injective h
  have := congrArg (fun z => z ≫ M.genericIso.hom.hom.hom) he
  simpa only [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom,
    Category.comp_id] using this

theorem modelPoint_comp {i : H ⟶ G} (j : N.Hom M i) (x : T ⟶ H.X) :
    modelPoint M T (x ≫ i.hom.hom) = modelPoint N T x ≫ j.hom.hom.hom := by
  have he : i ≫ M.genericIso.inv =
      N.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R F)).map j.hom := by
    apply (cancel_mono M.genericIso.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, j.generic_comm,
      Iso.inv_hom_id_assoc]
  change baseChangePointsEquiv (Spec.algebraMap R F) M.group T
    ((x ≫ i.hom.hom) ≫ M.genericIso.inv.hom.hom) =
    baseChangePointsEquiv (Spec.algebraMap R F) N.group T
      (x ≫ N.genericIso.inv.hom.hom) ≫ j.hom.hom.hom
  rw [Category.assoc, ← Grp.comp_hom_hom, he, Grp.comp_hom_hom, ← Category.assoc,
    baseChangePointsEquiv_comp]

theorem modelPoint_constant (M : IntegralModel R F G) (z : M.integralSections)
    (T : Over (Spec (CommRingCat.of F))) :
    modelPoint M T (G.constantPoint (M.integralPointMap z) T) =
      M.group.constantPoint z ((Over.map (Spec.algebraMap R F)).obj T) := by
  change baseChangePointsEquiv (Spec.algebraMap R F) M.group T
    (G.constantPoint (M.integralPointMap z) T ≫ M.genericIso.inv.hom.hom) = _
  rw [constantPoint_comp]
  have he : M.integralPointMap z ≫ M.genericIso.inv.hom.hom =
      baseChangeBasePoint (Spec.algebraMap R F) M.group z := by
    change (baseChangeBasePoint (Spec.algebraMap R F) M.group z ≫ M.genericIso.hom.hom.hom) ≫
      M.genericIso.inv.hom.hom = _
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
  rw [he]
  exact baseChangePointsEquiv_constantPoint _ _ _ _

end Generic

namespace CommonAdjoint

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H A : GroupScheme (Spec (CommRingCat.of F))}
  {i : H ⟶ G} {M : LocalFieldIntegralModel F G} {N : LocalFieldIntegralModel F H}
  {P : LocalFieldIntegralModel F A} {j : N.Hom M i}
  (D : CommonAdjoint j P) (z : P.integralSections)

theorem original_lift {T : Over (Spec (CommRingCat.of F))} (y x : T ⟶ G.X)
    (hy : y ≫ D.p.hom.hom = A.constantPoint (P.integralPointMap z) T) :
    x ≫ (D.originalIso z).hom.hom.hom = y * x * y⁻¹ := by
  have h : modelPoint M T y ≫ D.q.hom.hom.hom =
      P.group.constantPoint z ((Over.map (Spec.algebraMap ↥𝒪[F] F)).obj T) := by
    rw [← modelPoint_comp D.q, hy, modelPoint_constant]
  let e : M.Iso M (D.originalIso z) := IntegralModel.Iso.ofGroupIso M M _
  apply modelPoint_injective M T
  rw [modelPoint_comp e.toHom, map_mul, map_mul, map_inv]
  change modelPoint M T x ≫ (D.original.innerAction.basePointIso z).hom.hom.hom = _
  rw [comp_basePointIso_hom, ← h, act_center_quotient_lift D.original.innerAction_restrict]

/-- A flat surjection to a torus of the adjoint group whose composite
    into the group lifts through the Levi. -/
structure TorusLift {L S : GroupScheme (Spec (CommRingCat.of F))} (m : L ⟶ G) (t : S ⟶ A) where
  U : GroupScheme (Spec (CommRingCat.of F))
  f : U ⟶ S
  flat : Flat f.hom.hom.left
  surjective : Surjective f.hom.hom.left
  lift : U ⟶ L
  square : lift ≫ m ≫ D.p = f ≫ t

theorem fixes {L S : GroupScheme (Spec (CommRingCat.of F))} {m : L ⟶ G} {t : S ⟶ A}
    (B : D.TorusLift m t) {T : CommGroupScheme (Spec (CommRingCat.of F))} (a : T.toGrp ⟶ G)
    (ha : (torusCentralizer a).IsRepresentedBy m)
    (hz : P.integralPointMap z ∈ (rationalPoints.map t).range) :
    a ≫ (D.originalIso z).hom = a := by
  obtain ⟨s, hs⟩ := hz
  have := B.flat
  have := B.surjective
  apply hom_ext_points
  intro V x
  apply hom_ext_of_flat_surjective_local_lift B.f (S.constantPoint s V)
  intro W b w hw
  let y := w ≫ B.lift.hom.hom ≫ m.hom.hom
  have hy : y ≫ D.p.hom.hom = A.constantPoint (P.integralPointMap z) W := by
    change s ≫ t.hom.hom = P.integralPointMap z at hs
    have hb : b ≫ S.constantPoint s V = S.constantPoint s W := by
      unfold constantPoint
      rw [← Category.assoc]
      congr 1
      exact Over.OverMorphism.ext b.w
    dsimp [y]
    rw [Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, B.square,
      Grp.comp_hom_hom, ← Category.assoc, ← hw, hb, constantPoint_comp, hs]
  have hm : y ∈ (torusCentralizer a).carrier W := by
    rw [← ha.2]
    exact SubgroupFunctor.mem_range.mpr ⟨w ≫ B.lift.hom.hom, Category.assoc _ _ _⟩
  have hc := hm W (𝟙 W) (b ≫ x)
  rw [Category.id_comp] at hc
  rw [Grp.comp_hom_hom, ← Category.assoc x, ← Category.assoc b, D.original_lift z y _ hy,
    ← Category.assoc b x, hc.eq, mul_inv_cancel_right]

end CommonAdjoint
end Langlands.Endoscopy.Weighted.RationalLie.CoverLieMotion
