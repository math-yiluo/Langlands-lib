import Langlands.GroupScheme.Loop.GrassmannianInjective
import Langlands.GroupScheme.Loop.FrameBaseChange
import Langlands.GroupScheme.Loop.RigidityProof
import Langlands.GroupScheme.TorsorTwistProof
import Langlands.GroupScheme.TorsorTwistDescent

/-! # Reflection of framed isomorphisms by extension of coefficients -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor FppfTorsor.TwistBaseChange

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

private theorem extend_coordinates {D : CommRingCat.{u}} (f : A ⟶ B)
    (hf : Function.Injective f.hom)
    (x : D ⟶ CommRingCat.of (LaurentSeries A)) (y : D ⟶ CommRingCat.of (PowerSeries B))
    (h : x ≫ CommRingCat.ofHom (laurentMap f) =
      y ≫ CommRingCat.ofHom (algebraMap (PowerSeries B) (LaurentSeries B))) :
    ∃ z : D ⟶ CommRingCat.of (PowerSeries A),
      z ≫ CommRingCat.ofHom (algebraMap (PowerSeries A) (LaurentSeries A)) = x := by
  let inc := algebraMap (PowerSeries A) (LaurentSeries A)
  have hi : Function.Injective inc := HahnSeries.ofPowerSeries_injective
  have he (d : D) : ∃ p : PowerSeries A, inc p = x.hom d := by
    let v : LaurentSeries A := x.hom d
    have hv : laurentMap f v = (y.hom d : LaurentSeries B) :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) d
    refine ⟨PowerSeries.mk fun n => v.coeff n, ?_⟩
    change ((PowerSeries.mk (fun n => v.coeff n) : PowerSeries A) : LaurentSeries A) = v
    ext n
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_mk]
    split
    · rename_i hn
      apply hf
      rw [map_zero, ← laurentMap_coeff, hv, PowerSeries.coeff_coe, ite_eq_left hn]
    · rename_i hn
      rw [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hn)]
  choose z hz using he
  let u : D →+* PowerSeries A :=
    { toFun := z
      map_zero' := hi (by rw [hz, map_zero, map_zero])
      map_one' := hi (by rw [hz, map_one, map_one])
      map_add' := fun a b => hi (by rw [hz, map_add, map_add, hz, hz])
      map_mul' := fun a b => hi (by rw [hz, map_mul, map_mul, hz, hz]) }
  refine ⟨CommRingCat.ofHom u, ?_⟩
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro d
  exact hz d

private theorem puncture_cancel (g : (discSpec A).left ⟶ (discSpec A).left)
    (h : (puncture A).left ≫ g = (puncture A).left) : g = 𝟙 _ := by
  let D := CommRingCat.of (PowerSeries A)
  obtain ⟨u, rfl⟩ := Spec.map_surjective (show Spec D ⟶ Spec D from g)
  let i := CommRingCat.ofHom (algebraMap (PowerSeries A) (LaurentSeries A))
  change Spec.map i ≫ Spec.map u = Spec.map i at h
  rw [← Spec.map_comp] at h
  have hu : u = 𝟙 D := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro d
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := A)
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) d
  rw [hu, Spec.map_id]
  rfl

/-- A point of an affine scheme that becomes integral was already integral. -/
private theorem extend_point {Z : Over (discSpec A).left} [IsAffine Z.left]
    (f : A ⟶ B) (hf : Function.Injective f.hom)
    (x : Over.mk (puncture A).left ⟶ Z) (y : Over.mk (discSpecMap f).left ⟶ Z)
    (h : (puncturedSpecMap f).left ≫ x.left = (puncture B).left ≫ y.left) :
    ∃ z : Over.mk (𝟙 (discSpec A).left) ⟶ Z, (puncture A).left ≫ z.left = x.left := by
  let X := Spec.preimage (show Spec (CommRingCat.of (LaurentSeries A)) ⟶ _ from
    x.left ≫ Z.left.isoSpec.hom)
  let Y := Spec.preimage (show Spec (CommRingCat.of (PowerSeries B)) ⟶ _ from
    y.left ≫ Z.left.isoSpec.hom)
  have eq : X ≫ CommRingCat.ofHom (laurentMap f) =
      Y ≫ CommRingCat.ofHom (algebraMap (PowerSeries B) (LaurentSeries B)) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp]
    unfold X Y
    rw [Spec.map_preimage, Spec.map_preimage]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ Z.left.isoSpec.hom) h).trans (Category.assoc _ _ _))
  obtain ⟨u, hu⟩ := extend_coordinates f hf X Y eq
  let g : (discSpec A).left ⟶ Z.left := Spec.map u ≫ Z.left.isoSpec.inv
  have hg : (puncture A).left ≫ g = x.left := by
    change Spec.map (CommRingCat.ofHom (algebraMap (PowerSeries A) (LaurentSeries A))) ≫
      Spec.map u ≫ Z.left.isoSpec.inv = _
    rw [← Category.assoc, ← Spec.map_comp, hu]
    unfold X
    erw [Spec.map_preimage, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨Over.homMk g (puncture_cancel (A := A) _ (by
    rw [← Category.assoc, hg, Over.w]; rfl)), hg⟩

section Families

variable {S : Scheme.{u}} {H : GroupScheme S} {P Q : FppfTorsor H}
    {Z : Over S} (e : (Twist.sections P Q).RepresentableBy Z)

include e in
private theorem affine_families [IsAffineHom H.X.hom] : IsAffineHom Z.hom := by
  have : IsZariskiLocalAtTarget @IsAffineHom.{u} := by
    set_option backward.isDefEq.respectTransparency false in infer_instance
  have : MorphismProperty.DescendsAlong (@IsAffineHom.{u})
      (@Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u}) :=
    instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget
      @IsAffineHom
  have hq := Q.affine
  exact MorphismProperty.of_isPullback_of_descendsAlong (P := @IsAffineHom)
    (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
    (Twist.cartesian e) ⟨⟨P.surjective, P.flat⟩, P.lfp⟩ (by
      set_option backward.isDefEq.respectTransparency false in
        exact MorphismProperty.pullback_fst _ _ hq)

private theorem iso_of_section (z : Over.mk (𝟙 S) ⟶ Z)
    {V : Over S} (p : V ⟶ P.X) (q : V ⟶ Q.X)
    (h : V.hom ≫ z.left = (lift p q ≫ Twist.quotient e).left) :
    ∃ a : P ⟶ Q, p ≫ a.iso.hom = q := by
  let t (W : Over S) : W ⟶ Over.mk (𝟙 S) := Over.homMk W.hom
  let F : Twist.Family P Q (Over.mk (𝟙 S)) := e.homEquiv z
  have hn {W : Over S} (r : W ⟶ P.X) :
      r ≫ F.val (t P.X) (𝟙 _) = F.val (t W) r := by
    rw [F.naturality, Category.comp_id, show r ≫ t P.X = t W by
      apply Over.OverMorphism.ext
      exact Over.w r]
  let a : P.EquivariantMap Q.X :=
    ⟨F.val (t P.X) (𝟙 _), by intro W g r; rw [hn, hn, F.equivariant]⟩
  have hf : F.restrict (t V) = Twist.pair p q := by
    have he := e.homEquiv_comp (t V) z
    rw [show t V ≫ z = lift p q ≫ Twist.quotient e by
      apply Over.OverMorphism.ext; exact h, Twist.quotient_apply] at he
    exact he.symm
  refine ⟨a.toHom, (hn p).trans ?_⟩
  have hh := congrArg (fun u : Twist.Family P Q V => u.val (𝟙 _) p) hf
  change F.val (𝟙 _ ≫ t V) p = (Twist.pair p q).val (𝟙 _) p at hh
  rwa [Category.id_comp, Twist.pair_val] at hh

variable {T : Scheme.{u}} (b : T ⟶ S) {K : GroupScheme T}
    (i : (baseChange b).obj H ≅ K)

private theorem point_changed {W : Over T} (g : W ⟶ K.X)
    (p : W ⟶ ((P.pullback b).changeGroup i).X) :
    point b P.X W (g • p) =
      point b H.X W (g ≫ i.inv.hom.hom) • point b P.X W p := by
  rw [changeGroup_smul]
  exact point_smul b H P.X _ _

private theorem descend_class (R : FppfTorsor K)
    (F : ∀ {W : Over T}, (W ⟶ R.X) → ((Over.map b).obj W ⟶ Z))
    (hn : ∀ {W : Over T} (p : W ⟶ R.X), (Over.map b).map p ≫ F (𝟙 _) = F p)
    (hi : ∀ {W : Over T} (g : W ⟶ K.X) (p : W ⟶ R.X), F (g • p) = F p) :
    ∃ z : Over.mk b ⟶ Z, ∀ {W : Over T} (p : W ⟶ R.X), W.hom ≫ z.left = (F p).left := by
  let m := (point b Z R.X).symm (F (𝟙 _))
  have hm {W : Over T} (p : W ⟶ R.X) : point b Z W (p ≫ m) = F p := by
    unfold m
    rw [(Over.mapPullbackAdj b).homEquiv_naturality_left_symm, Equiv.apply_symm_apply]
    exact hn p
  let π : R.X ⟶ Over.mk (𝟙 T) := Over.homMk R.X.hom
  have : EffectiveEpi π.left := by
    change EffectiveEpi R.X.hom
    infer_instance
  obtain ⟨w, hw⟩ := CocycleTorsor.exists_desc π m (by
    intro W p p' _
    obtain ⟨g, rfl, _⟩ := R.simplyTransitive p p'
    apply (point b Z W).injective
    rw [hm, hm, hi])
  let z : Over.mk b ⟶ Z := Over.homMk (point b Z _ w).left (by
    rw [Over.w]
    exact Category.id_comp b)
  refine ⟨z, ?_⟩
  intro W p
  rw [← hm p, ← hw, ← Category.assoc, (Over.mapPullbackAdj b).homEquiv_naturality_left_symm]
  change W.hom ≫ (point b Z _ w).left = (p.left ≫ R.X.hom) ≫ (point b Z _ w).left
  rw [Over.w]

/-- The diagonal class of a point and its image is constant on the fibres
of the torsor, and so descends to the parameter scheme. -/
private theorem section_of_iso
    (a : (P.pullback b).changeGroup i ⟶ (Q.pullback b).changeGroup i) :
    ∃ z : Over.mk b ⟶ Z, ∀ {W : Over T} (p : W ⟶ ((P.pullback b).changeGroup i).X),
      W.hom ≫ z.left =
        (lift (point b P.X W p) (point b Q.X W (p ≫ a.iso.hom)) ≫ Twist.quotient e).left := by
  refine descend_class b ((P.pullback b).changeGroup i)
    (fun {W} p => lift (point b P.X W p) (point b Q.X W (p ≫ a.iso.hom)) ≫ Twist.quotient e)
    ?_ ?_
  · intro W p
    erw [Category.id_comp a.iso.hom, ← Category.assoc, comp_lift]
    erw [← (Over.mapPullbackAdj b).homEquiv_naturality_left_symm,
      ← (Over.mapPullbackAdj b).homEquiv_naturality_left_symm, Category.comp_id]
  · intro W g p
    have hq := (congrArg (fun q => point b Q.X W q) (a.equivariant g p)).trans
      (point_changed b i (P := Q) g (p ≫ a.iso.hom))
    exact (congrArg₂ (fun x y => lift x y ≫ Twist.quotient e)
      (point_changed b i (P := P) g p) hq).trans (Twist.invariant e _ _ _)

end Families

private theorem reflect_rel {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    [IsAffineHom G.X.hom] (f : A ⟶ B) (hf : Function.Injective f.hom)
    (x y : Framed G A) (h : (x.map f).Rel (y.map f)) : x.Rel y := by
  have : IsAffineHom (discGroup G A).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom (discSpec A).hom)
    set_option backward.isDefEq.respectTransparency false in
      exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›
  obtain ⟨Z, ⟨e⟩⟩ := Twist.representable x.P y.P
  have : IsAffineHom Z.hom := affine_families e
  have : IsAffine (discSpec A).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries A))))
  have : IsAffine Z.left := isAffine_of_isAffineHom Z.hom
  let i := Descent.pullbackComparison (discSpec A).hom (discSpecMap f).left
    (discSpec B).hom (Over.w (discSpecMap f)) G
  obtain ⟨a, ha⟩ := h
  obtain ⟨s, hs⟩ := section_of_iso e (discSpecMap f).left i a
  let u := lift x.frame y.frame ≫ Twist.quotient e
  have hc : (puncturedSpecMap f).left ≫ u.left = (puncture B).left ≫ s.left := by
    have hw := hs (x.map f).frame
    erw [ha, Framed.point_frame, Framed.point_frame, ← comp_lift, Category.assoc] at hw
    exact hw.symm
  obtain ⟨z, hz⟩ := extend_point f hf u s hc
  exact iso_of_section e z x.frame y.frame hz

/-- An injective coefficient map reflects equality of framed classes. -/
theorem grassmannianInjective : GrassmannianInjectiveStatement.{u} := by
  intro k G ha _ _ A B f hf x y
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      intro h
      apply Quotient.sound
      exact reflect_rel f hf x y (Quotient.exact h)

end Langlands.GroupScheme.Loop
