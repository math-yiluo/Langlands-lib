import Langlands.Endoscopy.Weighted.LeviIntersection
import Langlands.Endoscopy.Weighted.CentralizerModelReductionProof
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.Endoscopy.Weighted.IntegralFixedProof

/-! # Intersecting both models with the connected fixed groups -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme CentralizerModelReduction

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem integralTwistedAction {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {A : LocalFieldIntegralModel F G}
    {δ : G ≅ G} (d : A.Iso A δ) {x : rationalPoints G} (hx : x ∈ A.integralPoints) :
    ∃ a : A.Hom A (δ ≪≫ G.innerIso x).hom, IsIso a.hom := by
  obtain ⟨s, rfl⟩ := hx
  let c : A.Hom A (G.innerIso (A.integralPointMap s)).hom :=
    ⟨(A.group.innerIso s).hom, by
      rw [baseChange_innerIso_hom, innerIso_hom_comp]
      rfl⟩
  refine ⟨d.toHom.comp c, ?_⟩
  exact inferInstanceAs (IsIso (d.iso ≪≫ A.group.innerIso s).hom)

set_option maxHeartbeats 900000 in
/-- Both hyperspecial intersections of the twisted Levi pair, with an integral
lift of the map between them. -/
theorem leviIntersection : LeviIntersectionStatement.{u, v, w} := by
  intro F _ _ _ _ G M _ X B U m T H _ _ i j P
  have : CharZero F := T.charZero
  have hG := T.isConnectedReductive_ambient
  have hM := T.isConnectedReductive_levi
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have : Smooth M.X.hom := hM.smooth
  have : IsAffineHom M.X.hom := hM.isAffineHom
  have hm : m ≫ P.adjoint.hom = P.leviAdjoint.asIso.hom ≫ m := by
    change m ≫ T.δ.hom ≫ (G.innerIso (rationalPoints.map m P.x)).hom =
      (T.δM.hom ≫ (M.innerIso P.x).hom) ≫ m
    rw [← Category.assoc, T.preserves, Category.assoc, Category.assoc, innerIso_hom_comp]
    rfl
  refine ⟨hm, ?_⟩
  obtain ⟨n, hn, hc, hp⟩ := P.finite
  have hα := adjoint_pow_eq_one P hp
  have hβ : P.leviAdjoint ^ n = 1 := by
    have : Mono m.hom.hom := T.mono_hom
    have h := aut_pow_comm m P.leviAdjoint (Aut.of P.adjoint) hm n
    rw [hα] at h
    apply Aut.ext
    apply Iso.ext
    apply Grp.hom_ext
    apply (cancel_mono m.hom.hom).mp
    rw [← Grp.comp_hom_hom, ← h]
    change (m ≫ 𝟙 G).hom.hom = (𝟙 M ≫ m).hom.hom
    rw [Category.comp_id, Category.id_comp]
  have hx : rationalPoints.map m P.x ∈ T.ambient.integralPoints := by
    rw [← T.level]
    exact (show P.x ∈ U.K.comap (rationalPoints.map m) by rw [T.levelM]; exact P.integral)
  have hD : IsConnectedFixed (Aut.of P.adjoint) P.incl :=
    ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩
  obtain ⟨⟨N, a, hN, ha, levelD⟩, -⟩ := integralFixed F G hG T.ambient T.redG T.bound
    (Aut.of P.adjoint) n hn hc hα (integralTwistedAction T.act hx) P.D P.incl hD
  obtain ⟨C, c, hC, -, hs, haf⟩ := exists_smooth_fixed P.leviAdjoint.asIso
  let L := identityComponent C
  let l : L ⟶ M := identityComponentι C ≫ c
  have hL : IsConnectedFixed P.leviAdjoint l :=
    ⟨inferInstance, C, c, identityComponentι C, hC, inferInstance, rfl⟩
  have hbM := waldspurgerGroupBound_of_isClosedSubgroup m T.isClosedSubgroup_hom T.bound
  obtain ⟨⟨R, b, hR, hb, levelL⟩, -⟩ := integralFixed F M hM T.levi T.redM hbM
    P.leviAdjoint n hn hc hβ (integralTwistedAction T.actM P.integral) L l hL
  have hcfix : c ≫ P.leviAdjoint.asIso.hom = c :=
    (range_le_endomorphismFixedSubgroup_iff _ _).mp hC.2.le
  have hfix : (l ≫ m) ≫ P.adjoint.hom = l ≫ m := by
    rw [Category.assoc, hm]
    change (identityComponentι C ≫ c) ≫ _ = (identityComponentι C ≫ c) ≫ _
    rw [Category.assoc, ← Category.assoc c, hcfix, Category.assoc]
  let g := SubgroupFunctor.IsRepresentedBy.factorHom P.represents (l ≫ m)
    ((range_le_endomorphismFixedSubgroup_iff _ _).mpr hfix)
  let f : L ⟶ P.D := IdentityComponent.factor P.fixed g
  have hf : f ≫ P.incl = l ≫ m := by
    change f ≫ identityComponentι P.fixed ≫ P.fix = _
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι,
      SubgroupFunctor.IsRepresentedBy.factorHom_comp]
  have : IsClosedImmersion a.hom.hom.hom.left := ha
  have lift : Nonempty (R.Hom N f) := by
    apply exists_hom_of_isClosedImmersion a
    rw [hf]
    exact b.comp T.inclusion
  have hND : N.integralPoints = U.K.comap (rationalPoints.map P.incl) := by
    rw [T.level]
    exact levelD
  have hRL : R.integralPoints = T.levi.integralPoints.comap (rationalPoints.map l) := levelL
  refine ⟨L, l, f, hL, hf, N, R, a, b, hN, hR, ha, hb, lift, hND, hRL, ?_⟩
  change R.integralPoints = N.integralPoints.comap (rationalPoints.map f)
  rw [hRL, hND, ← T.levelM]
  ext y
  change (y ≫ l.hom.hom) ≫ m.hom.hom ∈ U.K ↔ (y ≫ f.hom.hom) ≫ P.incl.hom.hom ∈ U.K
  rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hf]

end Langlands.Endoscopy.Weighted
