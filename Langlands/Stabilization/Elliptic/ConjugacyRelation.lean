import Langlands.GroupScheme.LocalGroupIso
import Langlands.GroupScheme.PointCentralizer
import Langlands.AlgebraicGeometry.GeometricallyConnectedDescent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # The conjugacy relation on a family of geometric conjugates -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.ConjugacyRelation

open GroupScheme

variable {S : Scheme.{u}} {J G T : GroupScheme S} {U V W : Over S}

/-- A point and a conjugator give a pair of conjugate points. -/
def pairs (G : GroupScheme S) : G.X ⊗ G.X ⟶ G.X ⊗ G.X :=
  lift (fst _ _) (snd _ _ * fst _ _ * (snd _ _)⁻¹)

theorem comp_pairs (r : W ⟶ G.X ⊗ G.X) :
    r ≫ pairs G = lift (r ≫ fst _ _) ((r ≫ snd _ _) * (r ≫ fst _ _) * (r ≫ snd _ _)⁻¹) := by
  rw [pairs, comp_lift, MonObj.comp_mul, MonObj.comp_mul, GrpObj.comp_inv]

variable {i : T ⟶ J} {x : 𝟙_ (Over S) ⟶ J.X} (hi : (J.pointCentralizer x).IsRepresentedBy i)
    (e : LocalGroupIso J G U) (a : V ⟶ U) (g h : V ⟶ G.X)

private theorem comp_image (b : W ⟶ V) :
    b ≫ e.toFun a (toUnit V ≫ x) = e.toFun (b ≫ a) (toUnit W ≫ x) := by
  rw [← e.naturality, comp_toUnit_assoc]

private theorem transporter_iff {H : Type*} [Group H] (k g h z : H) :
    k * (g * z * g⁻¹) * k⁻¹ = h * z * h⁻¹ ↔
      h⁻¹ * k * g * z = z * (h⁻¹ * k * g) := by
  conv_rhs => rw [← mul_inv_eq_iff_eq_mul]
  constructor
  · intro he
    calc _ = h⁻¹ * (k * (g * z * g⁻¹) * k⁻¹) * h := by group
         _ = z := by rw [he]; group
  · intro he
    calc _ = h * (h⁻¹ * k * g * z * (h⁻¹ * k * g)⁻¹) * h⁻¹ := by group
         _ = _ := by rw [he]

include hi in
private theorem transporter_existsUnique (b : W ⟶ V) (k : W ⟶ G.X)
    (hk : k * (b ≫ (g * e.toFun a (toUnit V ≫ x) * g⁻¹)) * k⁻¹ =
      b ≫ (h * e.toFun a (toUnit V ≫ x) * h⁻¹)) :
    ∃! t : W ⟶ T.X, (b ≫ h) * e.toFun (b ≫ a) (t ≫ i.hom.hom) * (b ≫ g)⁻¹ = k := by
  simp only [MonObj.comp_mul, GrpObj.comp_inv, comp_image] at hk
  rw [transporter_iff] at hk
  let c := (e.toFun (b ≫ a)).symm ((b ≫ h)⁻¹ * k * (b ≫ g))
  have hc : c ∈ (J.pointCentralizer x).carrier W := by
    rw [mem_pointCentralizer]
    apply (e.toFun (b ≫ a)).injective
    simpa only [map_mul, c, MulEquiv.apply_symm_apply] using hk
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp (show c ∈ (SubgroupFunctor.range i).carrier W by
    rw [hi.2]; exact hc)
  have he : (b ≫ h) * e.toFun (b ≫ a) (t ≫ i.hom.hom) * (b ≫ g)⁻¹ = k := by
    rw [ht, show c = _ from rfl, MulEquiv.apply_symm_apply]
    group
  refine ⟨t, he, fun s hs => ?_⟩
  have : Mono i.hom.hom := hi.1
  exact (cancel_mono i.hom.hom).mp ((e.toFun (b ≫ a)).injective
    (mul_left_cancel (mul_right_cancel (hs.trans he.symm))))

include hi in
/-- After choosing conjugators from the same section to both points, the
transporter is the product with the centralizer of the section. -/
theorem trivialization (d : V ⟶ G.X ⊗ G.X)
    (hg : d ≫ fst _ _ = g * e.toFun a (toUnit V ≫ x) * g⁻¹)
    (hh : d ≫ snd _ _ = h * e.toFun a (toUnit V ≫ x) * h⁻¹) :
    ∃ r : V ⊗ T.X ⟶ G.X ⊗ G.X, IsPullback (fst V T.X) r d (pairs G) := by
  let p := fst V T.X
  let t := snd V T.X
  let k := (p ≫ h) * e.toFun (p ≫ a) (t ≫ i.hom.hom) * (p ≫ g)⁻¹
  let r := lift (p ≫ d ≫ fst _ _) k
  have he : p ≫ d = r ≫ pairs G := by
    rw [comp_pairs, show r ≫ fst _ _ = _ from lift_fst _ _,
      show r ≫ snd _ _ = k from lift_snd _ _]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc]
    rw [lift_snd, Category.assoc, hh, hg]
    simp only [MonObj.comp_mul, GrpObj.comp_inv, comp_image]
    symm
    rw [transporter_iff]
    have ht : t ≫ i.hom.hom ∈ (J.pointCentralizer x).carrier (V ⊗ T.X) := by
      rw [← hi.2]; exact SubgroupFunctor.mem_range.mpr ⟨t, rfl⟩
    rw [mem_pointCentralizer] at ht
    rw [show (p ≫ h)⁻¹ * k * (p ≫ g) = e.toFun (p ≫ a) (t ≫ i.hom.hom) by unfold k; group,
      ← map_mul, ← map_mul, ht]
  have kr {Z : Over S} (m : Z ⟶ V ⊗ T.X) : m ≫ r ≫ snd _ _ =
      ((m ≫ p) ≫ h) * e.toFun ((m ≫ p) ≫ a) ((m ≫ t) ≫ i.hom.hom) * ((m ≫ p) ≫ g)⁻¹ := by
    rw [show r ≫ snd _ _ = k from lift_snd _ _]
    simp only [k, MonObj.comp_mul, GrpObj.comp_inv, ← e.naturality, Category.assoc]
  refine ⟨r, IsPullback.of_isLimit (c := PullbackCone.mk _ _ he) ?_⟩
  apply PullbackCone.isLimitAux'
  intro s
  have h₁ := congrArg (fun q => q ≫ fst G.X G.X) s.condition
  have h₂ := congrArg (fun q => q ≫ snd G.X G.X) s.condition
  simp only [comp_pairs, lift_fst, lift_snd, Category.assoc] at h₁ h₂
  have hconj : (s.snd ≫ snd _ _) * (s.fst ≫ (g * e.toFun a (toUnit V ≫ x) * g⁻¹)) *
      (s.snd ≫ snd _ _)⁻¹ = s.fst ≫ (h * e.toFun a (toUnit V ≫ x) * h⁻¹) := by
    rw [← hg, ← hh, h₁, h₂]
  have hu₀ := transporter_existsUnique hi e a g h _ _ hconj
  let u := hu₀.choose
  obtain ⟨hu, hu'⟩ := hu₀.choose_spec
  refine ⟨lift s.fst u, lift_fst _ _, ?_, ?_⟩
  · change lift s.fst u ≫ r = s.snd
    apply CartesianMonoidalCategory.hom_ext
    · simp only [r, Category.assoc, lift_fst, lift_fst_assoc, h₁, p]
    rw [Category.assoc, kr, show lift s.fst u ≫ p = _ from lift_fst _ _,
      show lift s.fst u ≫ t = _ from lift_snd _ _, hu]
  · intro m hm hn
    change m ≫ p = s.fst at hm
    change m ≫ r = s.snd at hn
    apply CartesianMonoidalCategory.hom_ext
    · exact hm.trans (lift_fst _ _).symm
    rw [lift_snd]
    apply hu'
    have hmk := kr m
    rw [← Category.assoc, hn, hm] at hmk
    exact hmk.symm

include hi in
/-- Descent of the three geometric properties of the transporter projection. -/
theorem projection_of_cover [Smooth T.X.hom] [GeometricallyConnected T.X.hom]
    (d : W ⟶ G.X ⊗ G.X) (b : V ⟶ W)
    [Surjective b.left] [Flat b.left] [QuasiCompact b.left]
    (hg : (b ≫ d) ≫ fst _ _ = g * e.toFun a (toUnit V ≫ x) * g⁻¹)
    (hh : (b ≫ d) ≫ snd _ _ = h * e.toFun a (toUnit V ≫ x) * h⁻¹) :
    Smooth (pullback.fst d (pairs G)).left ∧ Surjective (pullback.fst d (pairs G)).left ∧
      GeometricallyConnected (pullback.fst d (pairs G)).left := by
  obtain ⟨r, hr⟩ := trivialization hi e a g h _ hg hh
  have sq := (IsPullback.of_bot' hr (IsPullback.of_hasPullback d (pairs G))).map (Over.forget S)
  simp only [Over.forget_map] at sq
  have hs : Smooth (fst V T.X).left :=
    inferInstanceAs (Smooth (pullback.fst V.hom T.X.hom))
  have hc : GeometricallyConnected (fst V T.X).left :=
    inferInstanceAs (GeometricallyConnected (pullback.fst V.hom T.X.hom))
  have ht : Surjective (fst V T.X).left := by
    have hsec : (lift (𝟙 V) (1 : V ⟶ T.X)).left ≫ (fst V T.X).left = 𝟙 V.left :=
      congrArg Over.Hom.left (lift_fst _ _)
    have : Surjective ((lift (𝟙 V) (1 : V ⟶ T.X)).left ≫ (fst V T.X).left) := by
      rw [hsec]; infer_instance
    exact Surjective.of_comp (lift (𝟙 V) (1 : V ⟶ T.X)).left _
  refine ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) sq ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩ hs,
    ?_, Langlands.AlgebraicGeometry.geometricallyConnected_of_surjective_isPullback _ _ sq.flip⟩
  exact ⟨fun w => by
    obtain ⟨v, rfl⟩ := b.left.surjective w
    obtain ⟨t, rfl⟩ := (fst V T.X).left.surjective v
    exact ⟨_, (congrArg (fun f : (V ⊗ T.X).left ⟶ W.left => f t) sq.w).symm⟩⟩

variable {O : Over S} (j : O ⟶ G.X)

/-- Record both images of an ordered pair of points in the orbit. -/
def inclusion : O ⊗ O ⟶ G.X ⊗ G.X := lift (fst _ _ ≫ j) (snd _ _ ≫ j)

include hi in
/-- It suffices to have fpqc local conjugacy to the image of the reference section
on every test over the splitting cover. -/
theorem projection [Smooth T.X.hom] [GeometricallyConnected T.X.hom]
    [Surjective U.hom] [Flat U.hom] [QuasiCompact U.hom]
    (hloc : ∀ (Y : Over S) (u : Y ⟶ U) (p : Y ⟶ O),
      ∃ (Z : Over S) (f : Z ⟶ Y) (k : Z ⟶ G.X),
        Surjective f.left ∧ Flat f.left ∧ QuasiCompact f.left ∧
        f ≫ p ≫ j = k * e.toFun (f ≫ u) (toUnit Z ≫ x) * k⁻¹) :
    Smooth (pullback.fst (inclusion j) (pairs G)).left ∧
    Surjective (pullback.fst (inclusion j) (pairs G)).left ∧
    GeometricallyConnected (pullback.fst (inclusion j) (pairs G)).left := by
  let q := fst (O ⊗ O) U
  let u := snd (O ⊗ O) U
  have : Surjective q.left := inferInstanceAs (Surjective (pullback.fst (O ⊗ O).hom U.hom))
  have : Flat q.left := inferInstanceAs (Flat (pullback.fst (O ⊗ O).hom U.hom))
  have : QuasiCompact q.left := inferInstanceAs (QuasiCompact (pullback.fst (O ⊗ O).hom U.hom))
  obtain ⟨Y, f, k, hf, hff, hfq, hk⟩ := hloc _ u (q ≫ fst _ _)
  obtain ⟨Z, l, m, hl, hlf, hlq, hm⟩ := hloc _ (f ≫ u) (f ≫ q ≫ snd _ _)
  let b := l ≫ f ≫ q
  have : Surjective b.left := by simp only [b, Over.comp_left]; infer_instance
  have : Flat b.left := by simp only [b, Over.comp_left]; infer_instance
  have : QuasiCompact b.left := by simp only [b, Over.comp_left]; infer_instance
  refine projection_of_cover hi e (l ≫ f ≫ u) (l ≫ k) m _ b ?_ ?_
  · have he := congrArg (fun t => l ≫ t) hk
    simpa only [b, inclusion, Category.assoc, lift_fst, MonObj.comp_mul, GrpObj.comp_inv,
      comp_image] using he
  · simpa only [b, inclusion, Category.assoc, lift_snd] using hm

end Langlands.Stabilization.Elliptic.ConjugacyRelation
