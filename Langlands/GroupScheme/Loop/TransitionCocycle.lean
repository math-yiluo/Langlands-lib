import Langlands.GroupScheme.Loop.IntegralAction
import Langlands.GroupScheme.Loop.FramedCocycle
import Langlands.GroupScheme.IntegralModel.LieLatticePointDescent
import Langlands.GroupScheme.Loop.DiscOverlap

/-! # The integral transition cocycle of a compatible loop class -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

namespace Transition

private theorem cocycle_of_puncture {H : GroupScheme (discSpec A).left} [IsSeparated H.X.hom]
    {U V : Over (discSpec A).left} [Flat U.hom] (j : V ⟶ U) (g : V ⟶ H.X)
    (hj : ∀ {W : Over (discSpec A).left}, (W ⟶ Over.mk (puncture A).left) →
      ∀ a : W ⟶ U, ∃ b : W ⟶ V, a = b ≫ j)
    (d : ∀ {Z : Over (discSpec A).left}, (Z ⟶ U) → (Z ⟶ U) → (Z ⟶ H.X))
    (hn : ∀ {Z Z' : Over (discSpec A).left} (t : Z' ⟶ Z) (a b : Z ⟶ U),
      t ≫ d a b = d (t ≫ a) (t ≫ b))
    (hd : ∀ {Z : Over (discSpec A).left} (a b : Z ⟶ V),
      d (a ≫ j) (b ≫ j) = (a ≫ g)⁻¹ * (b ≫ g)) :
    ∃ ξ : Cocycle H U, ∀ {Z : Over (discSpec A).left} (a b : Z ⟶ V),
      ξ.toFun (a ≫ j) (b ≫ j) = (a ≫ g)⁻¹ * (b ≫ g) := by
  refine ⟨⟨@d, fun t a b => (hn t a b).symm, ?_⟩, @hd⟩
  intro Z a b c
  have : Flat (U ⊗ U).hom := by rw [Over.tensorObj_hom]; infer_instance
  have : Flat (U ⊗ U ⊗ U).hom := by rw [Over.tensorObj_hom]; infer_instance
  let x := fst U (U ⊗ U)
  let y := snd U (U ⊗ U) ≫ fst U U
  let z := snd U (U ⊗ U) ≫ snd U U
  have he : d x z = d x y * d y z := by
    apply Framed.ext_on_puncture
    intro W t q
    obtain ⟨x', hx⟩ := hj t (q ≫ x)
    obtain ⟨y', hy⟩ := hj t (q ≫ y)
    obtain ⟨z', hz⟩ := hj t (q ≫ z)
    simp only [MonObj.comp_mul, hn, hx, hy, hz, hd]
    group
  simpa only [x, y, z, MonObj.comp_mul, hn, ← Category.assoc, lift_fst, lift_snd] using
    congrArg (fun f => lift a (lift b c) ≫ f) he

private theorem sections_naturality {S : Scheme.{u}} {D X Y : Over S} (G : GroupScheme S)
    (f : X ⟶ D) (h : Y ⟶ D) (p : X ⟶ Y) (hp : p ≫ h = f) (g : Y ⟶ G.X) :
    sectionsEquiv G f ((Over.homMk p.left (congrArg (fun q => q.left) hp) :
      Over.mk f.left ⟶ Over.mk h.left) ≫
      (sectionsEquiv G h).symm g) = p ≫ g := by
  apply Over.OverMorphism.ext
  exact (sectionsEquiv_left G f _).trans ((Category.assoc p.left
    ((sectionsEquiv G h).symm g).left (pullback.fst G.X.hom D.hom)).trans
    (congrArg (p.left ≫ ·) (sectionsEquiv_symm_fst G h g)))

private theorem exists_over_lift {S : Scheme.{u}} {U P : Over S} (p r : P ⟶ U)
    (hs : IsPullback p.left r.left U.hom U.hom) {Z : Over S} (a b : Z ⟶ U) :
    ∃! v : Z ⟶ P, v ≫ p = a ∧ v ≫ r = b := by
  have he : a.left ≫ U.hom = b.left ≫ U.hom := (Over.w a).trans (Over.w b).symm
  let t := hs.lift a.left b.left he
  have ht : t ≫ p.left = a.left := hs.lift_fst _ _ _
  have ht' : t ≫ r.left = b.left := hs.lift_snd _ _ _
  refine ⟨Over.homMk t (by rw [← Over.w p, ← Category.assoc, ht, Over.w]),
    ⟨Over.OverMorphism.ext ht, Over.OverMorphism.ext ht'⟩, ?_⟩
  rintro y ⟨h₁, h₂⟩
  apply Over.OverMorphism.ext
  exact hs.hom_ext ((congrArg (fun u => u.left) h₁).trans ht.symm)
    ((congrArg (fun u => u.left) h₂).trans ht'.symm)

private theorem cocycle_of_overlap {H : GroupScheme (discSpec A).left} [IsSeparated H.X.hom]
    {U V P P' : Over (discSpec A).left} [Flat U.hom] (j : V ⟶ U) [Mono j.left]
    (g : V ⟶ H.X) (p r : P ⟶ U) (t : P' ⟶ P) (m n : P' ⟶ V)
    (hs : IsPullback p.left r.left U.hom U.hom)
    (ht : IsPullback t.left m.left p.left j.left) (hn : t ≫ r = n ≫ j)
    (hj : ∀ {W : Over (discSpec A).left}, (W ⟶ Over.mk (puncture A).left) →
      ∀ a : W ⟶ U, ∃ b : W ⟶ V, a = b ≫ j)
    (d : P ⟶ H.X) (hd : t ≫ d = (m ≫ g)⁻¹ * (n ≫ g)) :
    ∃ ξ : Cocycle H U, ∀ {Z : Over (discSpec A).left} (a b : Z ⟶ V),
      ξ.toFun (a ≫ j) (b ≫ j) = (a ≫ g)⁻¹ * (b ≫ g) := by
  let l {Z : Over (discSpec A).left} (a b : Z ⟶ U) := (exists_over_lift p r hs a b).choose
  have hl {Z : Over (discSpec A).left} (a b : Z ⟶ U) : l a b ≫ p = a ∧ l a b ≫ r = b :=
    (exists_over_lift p r hs a b).choose_spec.1
  refine cocycle_of_puncture j g hj (fun a b => l a b ≫ d) ?_ ?_
  · intro Z Z' u a b
    rw [← Category.assoc]
    exact congrArg (· ≫ d) ((exists_over_lift p r hs _ _).choose_spec.2 (u ≫ l a b)
      (by simp only [Category.assoc, (hl a b).1, (hl a b).2, and_self]))
  intro Z a b
  let q := l (a ≫ j) (b ≫ j)
  have hq : q ≫ p = a ≫ j ∧ q ≫ r = b ≫ j := hl _ _
  have e : q.left ≫ p.left = a.left ≫ j.left := congrArg (fun u => u.left) hq.1
  let s : Z ⟶ P' := Over.homMk (ht.lift q.left a.left e) (by
    rw [← Over.w t, ← Category.assoc, ht.lift_fst, Over.w])
  have st : s ≫ t = q := Over.OverMorphism.ext (ht.lift_fst _ _ _)
  have sm : s ≫ m = a := Over.OverMorphism.ext (ht.lift_snd _ _ _)
  have sn : s ≫ n = b := by
    have eq : (s ≫ n) ≫ j = b ≫ j := by
      rw [Category.assoc, ← hn, ← Category.assoc, st, hq.2]
    exact Over.OverMorphism.ext ((cancel_mono j.left).mp (congrArg (fun u => u.left) eq))
  change q ≫ d = _
  rw [← st, Category.assoc, hd, MonObj.comp_mul, GrpObj.comp_inv, ← Category.assoc, sm,
    ← Category.assoc, sn]

private abbrev target (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    (i : A ⟶ B) (g : (loop G).obj B) : Prop :=
  let U := Over.mk (discSpecMap i).left
  let V := Over.mk (puncture B ≫ discSpecMap i).left
  let j : V ⟶ U := Over.homMk (puncture B).left rfl
  let g' := (sectionsEquiv G (puncture B ≫ discSpecMap i)).symm g
  ∃ ξ : Cocycle (discGroup G A) U, ∀ {Z : Over (discSpec A).left} (a b : Z ⟶ V),
    ξ.toFun (a ≫ j) (b ≫ j) = (a ≫ g')⁻¹ * (b ≫ g')

set_option maxHeartbeats 1000000 in
private theorem of_point (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] (i : A ⟶ B) (hflat : Flat (discSpecMap i).left)
    (g : (loop G).obj B) {P P' : Over (Spec (CommRingCat.of (PowerSeries k)))}
    (p r : P ⟶ discSpec B) (t : P' ⟶ P) (m n : P' ⟶ puncturedSpec B)
    (hs : IsPullback p.left r.left (discSpecMap i).left (discSpecMap i).left)
    (ht : IsPullback t.left m.left p.left (puncture B).left)
    (hn : t ≫ r = n ≫ puncture B) (d : P ⟶ G.X) (hd : t ≫ d = (m ≫ g)⁻¹ * (n ≫ g)) :
    target G i g := by
  let f := discSpecMap i
  let v := puncture B ≫ f
  let u := p ≫ f
  let w := t ≫ u
  have hm : m ≫ v = w := by
    have e : t ≫ p = m ≫ puncture B := Over.OverMorphism.ext ht.w
    dsimp only [v, w, u]
    rw [← Category.assoc, ← e, Category.assoc]
  have hr : r ≫ f = u := Over.OverMorphism.ext hs.w.symm
  have hn' : n ≫ v = w := by
    dsimp only [v, w]
    rw [← Category.assoc, ← hn, Category.assoc, hr]
  let j : Over.mk v.left ⟶ Over.mk f.left := Over.homMk (puncture B).left rfl
  let p' : Over.mk u.left ⟶ Over.mk f.left := Over.homMk p.left rfl
  let r' : Over.mk u.left ⟶ Over.mk f.left := Over.homMk r.left (congrArg (fun q => q.left) hr)
  let t' : Over.mk w.left ⟶ Over.mk u.left := Over.homMk t.left rfl
  let m' : Over.mk w.left ⟶ Over.mk v.left := Over.homMk m.left (congrArg (fun q => q.left) hm)
  let n' : Over.mk w.left ⟶ Over.mk v.left := Over.homMk n.left (congrArg (fun q => q.left) hn')
  have : Mono j.left := by
    have : IsOpenImmersion j.left :=
      IsOpenImmersion.of_isLocalization (R := PowerSeries B) (S := LaurentSeries B) PowerSeries.X
    infer_instance
  have : Flat (Over.mk f.left).hom := hflat
  refine cocycle_of_overlap (A := A) (H := discGroup G A) j ((sectionsEquiv G v).symm g)
    p' r' t' m' n' hs ht (Over.OverMorphism.ext (congrArg (fun q => q.left) hn)) ?_
    ((sectionsEquiv G u).symm d) ?_
  · intro W z a
    have e : a.left ≫ f.left = z.left ≫ (puncture A).left := (Over.w a).trans (Over.w z).symm
    let b := (puncture_isPullback i).flip.lift a.left z.left e
    have hb : b ≫ (puncture B).left = a.left := (puncture_isPullback i).flip.lift_fst _ _ _
    refine ⟨Over.homMk b ?_, Over.OverMorphism.ext hb.symm⟩
    change b ≫ (puncture B).left ≫ f.left = _
    rw [← Category.assoc, hb]
    exact Over.w a
  apply (sectionsEquiv G w).injective
  rw [map_mul, map_inv]
  exact (sections_naturality G w u t rfl d).trans (hd.trans (congrArg₂ (· * ·)
    (congrArg Inv.inv (sections_naturality G w v m hm g).symm)
    (sections_naturality G w v n hn' g).symm))

open PowerSeries

section Rings

variable {D L : Type u} [CommRing D] [CommRing L] [Algebra (PowerSeries k) D]
    [Algebra D L] [Algebra (PowerSeries k) L] [IsScalarTower (PowerSeries k) D L]

set_option maxHeartbeats 1000000 in
private theorem of_localization (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] (i : A ⟶ B) (hflat : Flat (discSpecMap i).left)
    (g : (loop G).obj B) (a b : PowerSeries B →ₐ[PowerSeries k] D)
    [IsLocalization.Away (a X) L] (m n : LaurentSeries B →ₐ[PowerSeries k] L)
    (hm : ∀ x : PowerSeries B, m x = algebraMap D L (a x))
    (hn : ∀ x : PowerSeries B, n x = algebraMap D L (b x))
    (hs : IsPushout (CommRingCat.ofHom (discMap i).toRingHom)
      (CommRingCat.ofHom (discMap i).toRingHom)
      (CommRingCat.ofHom a.toRingHom) (CommRingCat.ofHom b.toRingHom))
    (d : Lie.AffinePoints G D)
    (hd : Lie.affineMap G (IsScalarTower.toAlgHom (PowerSeries k) D L) d =
      (Lie.affineMap G m g)⁻¹ * Lie.affineMap G n g) : target G i g := by
  let R := CommRingCat.of (PowerSeries k)
  let j := IsScalarTower.toAlgHom (PowerSeries k) D L
  have : IsLocalization ((Submonoid.powers (X : PowerSeries B)).map a.toRingHom) L := by
    rw [Submonoid.map_powers]
    exact ‹IsLocalization.Away (a X) L›
  have ht := CommRingCat.isPushout_of_isLocalization a.toRingHom m.toRingHom
    (RingHom.ext hm) (Submonoid.powers (X : PowerSeries B))
  let D' := CommAlgCat.of R D
  let L' := CommAlgCat.of R L
  let a' : (disc k).obj B ⟶ D' := CommAlgCat.ofHom a
  let b' : (disc k).obj B ⟶ D' := CommAlgCat.ofHom b
  let m' : (punctured k).obj B ⟶ L' := CommAlgCat.ofHom m
  let n' : (punctured k).obj B ⟶ L' := CommAlgCat.ofHom n
  let j' : D' ⟶ L' := CommAlgCat.ofHom j
  have e : b' ≫ j' = (restrict k).app B ≫ n' :=
    CommAlgCat.hom_ext (DFunLike.ext _ _ fun x => (hn x).symm)
  have hnr : (algSpec R).map j'.op ≫ (algSpec R).map b'.op =
      (algSpec R).map n'.op ≫ (algSpec R).map ((restrict k).app B).op := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, e]
  exact of_point G i hflat g (P := (algSpec R).obj (op D')) (P' := (algSpec R).obj (op L'))
    ((algSpec R).map a'.op) ((algSpec R).map b'.op) ((algSpec R).map j'.op)
    ((algSpec R).map m'.op) ((algSpec R).map n'.op) (isPullback_SpecMap_of_isPushout _ _ _ _ hs)
    (isPullback_SpecMap_of_isPushout _ _ _ _ ht) hnr d hd

private theorem extended_maps (a b : PowerSeries B →ₐ[PowerSeries k] D)
    [IsLocalization.Away (a X) L] (hb : b X = a X) :
    ∃ m n : LaurentSeries B →ₐ[PowerSeries k] L,
      (∀ x : PowerSeries B, m x = algebraMap D L (a x)) ∧
      ∀ x : PowerSeries B, n x = algebraMap D L (b x) := by
  let j := IsScalarTower.toAlgHom (PowerSeries k) D L
  have ha' : IsUnit ((j.comp a) X) := IsLocalization.Away.algebraMap_isUnit (S := L) (a X)
  have hb' : IsUnit ((j.comp b) X) := by rwa [AlgHom.comp_apply, hb]
  have : IsScalarTower (PowerSeries k) (PowerSeries B) (LaurentSeries B) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact ⟨IsLocalization.Away.liftAlgHom X ha', IsLocalization.Away.liftAlgHom X hb',
    fun x => IsLocalization.Away.lift_eq X (g := (j.comp a).toRingHom) ha' x,
    fun x => IsLocalization.Away.lift_eq X (g := (j.comp b).toRingHom) hb' x⟩

omit [IsScalarTower (PowerSeries k) D L] in
private theorem extended_map_compatibility {C : CommAlgCat.{u} k}
    (a : PowerSeries B →ₐ[PowerSeries k] D) (m : LaurentSeries B →ₐ[PowerSeries k] L)
    (hm : ∀ x : PowerSeries B, m x = algebraMap D L (a x))
    (p : B ⟶ C) (v : L →ₐ[PowerSeries k] LaurentSeries C)
    (hv : ∀ x : PowerSeries B, v (algebraMap D L (a x)) = (discMap p x : LaurentSeries C)) :
    v.comp m = puncturedMap p := by
  suffices e : (v.comp m).toRingHom = (puncturedMap p).toRingHom from
    AlgHom.ext fun x => RingHom.congr_fun e x
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : PowerSeries B))
  apply RingHom.ext
  intro x
  change v (m (x : LaurentSeries B)) = laurentMap p x
  rw [hm, hv, laurentMap_coe]

set_option maxHeartbeats 800000 in
private theorem integral_transition (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] (g : (loop G).obj B)
    (a b : PowerSeries B →ₐ[PowerSeries k] D) [IsLocalization.Away (a X) L]
    (m n : LaurentSeries B →ₐ[PowerSeries k] L)
    (hm : ∀ x : PowerSeries B, m x = algebraMap D L (a x))
    (hn : ∀ x : PowerSeries B, n x = algebraMap D L (b x))
    (hi : Function.Injective (algebraMap D L)) [Algebra k D]
    (p q : B ⟶ CommAlgCat.of k D)
    (hg : ((loop G).map p g)⁻¹ * ((loop G).map q g) ∈ integral G (CommAlgCat.of k D))
    (w : D →+* PowerSeries D) (hw : w (a X) = X)
    (ha : w.comp a.toRingHom = (discMap p).toRingHom)
    (hb : w.comp b.toRingHom = (discMap q).toRingHom)
    (href : ∀ (r : ℕ) (x : D), X ^ r ∣ w x → a X ^ r ∣ x) :
    ∃ d : Lie.AffinePoints G D, Lie.affineMap G (IsScalarTower.toAlgHom (PowerSeries k) D L) d =
      (Lie.affineMap G m g)⁻¹ * Lie.affineMap G n g := by
  let W : D →ₐ[PowerSeries k] PowerSeries D :=
    { w with
      commutes' := fun x => by
        rw [← a.commutes]
        exact (RingHom.congr_fun ha _).trans ((discMap p).commutes x) }
  let j : PowerSeries D →ₐ[PowerSeries k] LaurentSeries D :=
    ((restrict k).app (CommAlgCat.of k D)).hom
  have hu : IsUnit ((j.comp W) (a X)) := by
    change IsUnit (algebraMap (PowerSeries D) (LaurentSeries D) (w (a X)))
    rw [hw]
    exact IsLocalization.Away.algebraMap_isUnit X
  let v : L →ₐ[PowerSeries k] LaurentSeries D := IsLocalization.Away.liftAlgHom (a X) hu
  have hv (x : D) : v (algebraMap D L x) = HahnSeries.ofPowerSeries ℤ D (w x) :=
    IsLocalization.Away.lift_eq (a X) (g := (j.comp W).toRingHom) hu x
  have vm : v.comp m = puncturedMap p := extended_map_compatibility a m hm p v fun x =>
    (hv (a x)).trans (congrArg (HahnSeries.ofPowerSeries ℤ D) (RingHom.congr_fun ha x))
  have vn : v.comp n = puncturedMap q := extended_map_compatibility b n hn q v fun x =>
    (hv (b x)).trans (congrArg (HahnSeries.ofPowerSeries ℤ D) (RingHom.congr_fun hb x))
  obtain ⟨z, hz⟩ := hg
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine AffinePointDescent.exists_affineMap_eq_of_square (G := G)
    (IsScalarTower.toAlgHom (PowerSeries k) D L) hi v j
    (fun x hx => exists_of_discOverlap_integral (a X) w hw href v.toRingHom hv x hx) _ z ?_
  erw [map_mul, map_inv, ← Lie.affineMap_comp G m v g, ← Lie.affineMap_comp G n v g, vm, vn]
  exact hz.symm

end Rings

private theorem coefficient_test (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (i : A ⟶ B) (g : (loop G).obj B)
    (hg : ∀ (C : CommAlgCat.{u} k) (a b : B ⟶ C), i ≫ a = i ≫ b →
      mapGrassmannian G a (Quotient.mk _ (ofLoop G g)) =
        mapGrassmannian G b (Quotient.mk _ (ofLoop G g)))
    (C : CommAlgCat.{u} k) (a b : B ⟶ C) (h : i ≫ a = i ≫ b) :
    ((loop G).map a g)⁻¹ * ((loop G).map b g) ∈ integral G C := by
  have rel : ((ofLoop G g).map a).Rel ((ofLoop G g).map b) := Quotient.exact (hg C a b h)
  exact (ofLoop_rel_iff G _ _).mp (((ofLoop_map_rel G a g).symm.trans rel).trans
    (ofLoop_map_rel G b g))

set_option maxHeartbeats 800000 in
private theorem of_ring (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] (i : A ⟶ B) (hflat : Flat (discSpecMap i).left)
    (g : (loop G).obj B)
    (hg : ∀ (C : CommAlgCat.{u} k) (a b : B ⟶ C), i ≫ a = i ≫ b →
      ((loop G).map a g)⁻¹ * ((loop G).map b g) ∈ integral G C)
    {D : Type u} [CommRing D] (a b : PowerSeries B →+* D)
    (hs : IsPushout (CommRingCat.ofHom (discMap i).toRingHom)
      (CommRingCat.ofHom (discMap i).toRingHom) (CommRingCat.ofHom a) (CommRingCat.ofHom b))
    (hinj : a X ∈ nonZeroDivisors D)
    (w : D →+* PowerSeries D) (ha : w.comp a = PowerSeries.map (a.comp C))
    (hb : w.comp b = PowerSeries.map (b.comp C)) (hw : w (a X) = X)
    (href : ∀ (r : ℕ) (x : D), X ^ r ∣ w x → a X ^ r ∣ x) : target G i g := by
  have e (x : PowerSeries A) : b (discMap i x) = a (discMap i x) :=
    (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hs.w) x).symm
  have hX : b X = a X := by
    simpa only [show discMap i X = X from PowerSeries.map_X _] using e X
  have ec (x : A) : b (C (i.hom x)) = a (C (i.hom x)) := by
    simpa only [show discMap i (C x) = C (i.hom x) from PowerSeries.map_C _ x] using e (C x)
  let : Algebra (PowerSeries k) D := (a.comp (algebraMap (PowerSeries k) (PowerSeries B))).toAlgebra
  let a' : PowerSeries B →ₐ[PowerSeries k] D := { a with commutes' := fun _ => rfl }
  let b' : PowerSeries B →ₐ[PowerSeries k] D :=
    { b with
      commutes' := fun x => by
        have eq := e (algebraMap (PowerSeries k) (PowerSeries A) x)
        rw [AlgHom.commutes] at eq
        exact eq }
  let : Algebra k D := ((a.comp C).comp (algebraMap k B)).toAlgebra
  let p : B ⟶ CommAlgCat.of k D :=
    CommAlgCat.ofHom ({ a.comp C with commutes' := fun _ => rfl } : B →ₐ[k] D)
  let q : B ⟶ CommAlgCat.of k D := CommAlgCat.ofHom
    ({ b.comp C with
       commutes' := fun x => by
         have eq := ec (algebraMap k A x)
         rw [AlgHom.commutes] at eq
         exact eq } : B →ₐ[k] D)
  have hpq : i ≫ p = i ≫ q := CommAlgCat.hom_ext (DFunLike.ext _ _ fun x => (ec x).symm)
  let L := Localization.Away (a X)
  have hi : Function.Injective (algebraMap D L) :=
    IsLocalization.injective L (Submonoid.powers_le.mpr hinj)
  obtain ⟨m, n, hm, hn⟩ := extended_maps (L := L) a' b' hX
  obtain ⟨d, hd⟩ := integral_transition G g a' b' m n hm hn hi p q (hg _ p q hpq) w hw ha hb href
  exact of_localization G i hflat g a' b' m n hm hn hs d hd

end Transition

open scoped TensorProduct
open PowerSeries

/-- A loop with compatible framed class gives an integral cocycle on the disc cover.
On the puncture it has the form `g₁⁻¹ * g₂` for the two pullbacks of the loop. -/
theorem exists_transition_cocycle (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {A B : CommAlgCat.{u} k} (i : A ⟶ B) (hflat : (discMap i).toRingHom.FaithfullyFlat)
    (g : (loop G).obj B)
    (hg : ∀ (C : CommAlgCat.{u} k) (a b : B ⟶ C), i ≫ a = i ≫ b →
      mapGrassmannian G a (Quotient.mk _ (ofLoop G g)) =
        mapGrassmannian G b (Quotient.mk _ (ofLoop G g))) :
    let U := Over.mk (discSpecMap i).left
    let V := Over.mk (puncture B ≫ discSpecMap i).left
    let j : V ⟶ U := Over.homMk (puncture B).left rfl
    let g' := (sectionsEquiv G (puncture B ≫ discSpecMap i)).symm g
    ∃ ξ : Cocycle (discGroup G A) U, ∀ {Z : Over (discSpec A).left} (a b : Z ⟶ V),
      ξ.toFun (a ≫ j) (b ≫ j) = (a ≫ g')⁻¹ * (b ≫ g') := by
  have hf : Flat (discSpecMap i).left :=
    (AffinePointDescent.flat_surjective ((disc k).map i) hflat).1
  let : Algebra (PowerSeries A) (PowerSeries B) := (discMap i).toRingHom.toAlgebra
  let D := PowerSeries B ⊗[PowerSeries A] PowerSeries B
  have : Module.Flat (PowerSeries A) (PowerSeries B) := hflat.flat
  have : Module.Flat (PowerSeries B) D :=
    Module.Flat.baseChange (PowerSeries A) (PowerSeries B) (PowerSeries B)
  have hX : (X : PowerSeries B) ∈ nonZeroDivisors (PowerSeries B) := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    exact X_mul_injective (hx.trans (mul_zero _).symm)
  have ht : algebraMap (PowerSeries B) D X ∈ nonZeroDivisors D := by
    rw [mem_nonZeroDivisors_iff_left]
    intro x hx
    apply Module.Flat.isSMulRegular_of_nonZeroDivisors (M := D) hX
    exact (Algebra.smul_def (X : PowerSeries B) x).trans
      (hx.trans (smul_zero (X : PowerSeries B)).symm)
  obtain ⟨w, ha, hb, hw, href⟩ := exists_discOverlap_map i.hom.toRingHom rfl
  exact Transition.of_ring G i hf g (Transition.coefficient_test G i g hg) (D := D)
    Algebra.TensorProduct.includeLeftRingHom Algebra.TensorProduct.includeRight.toRingHom
    (CommRingCat.isPushout_tensorProduct (PowerSeries A) (PowerSeries B) (PowerSeries B))
    ht w ha hb hw href

end Langlands.GroupScheme.Loop
