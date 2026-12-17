import Langlands.Ngo.CameralFamilyChart
import Langlands.Ngo.CameralFixed

/-! # Affine coordinates for a framed fixed family -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped TensorProduct
universe u v w z

namespace Langlands.Ngo.Cameral.FixedChart

section Affine
variable {B C : Scheme.{u}} {R L : Type u} [CommRing R] [CommRing L]

def coord (x : B ⟶ Spec (CommRingCat.of R)) : R →+* Γ(B, ⊤) :=
  ((Scheme.ΓSpecIso _).inv ≫ x.appTop).hom

theorem coord_pre (x : B ⟶ Spec (CommRingCat.of R)) (g : C ⟶ B) :
    coord (g ≫ x) = g.appTop.hom.comp (coord x) := by
  unfold coord
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]; rfl

theorem coord_post (x : B ⟶ Spec (CommRingCat.of R)) (l : L →+* R) :
    coord (x ≫ Spec.map (CommRingCat.ofHom l)) = (coord x).comp l := by
  unfold coord
  rw [Scheme.Hom.comp_appTop, ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality,
    Category.assoc]; rfl

theorem coord_inj : Function.Injective (coord (B := B) (R := R)) := by
  intro x y h
  apply (ΓSpec.adjunction.homEquiv B (op (CommRingCat.of R))).symm.injective
  apply Quiver.Hom.unop_inj
  exact CommRingCat.hom_ext h

def ofCoord (m : R →+* Γ(B, ⊤)) : B ⟶ Spec (CommRingCat.of R) :=
  (ΓSpec.adjunction.homEquiv B (op (CommRingCat.of R))) (CommRingCat.ofHom m).op

theorem coord_ofCoord (m : R →+* Γ(B, ⊤)) : coord (ofCoord m) = m :=
  congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (CommRingCat.ofHom m))

theorem coord_spec (x : B ⟶ C) : coord (x ≫ C.toSpecΓ) = x.appTop.hom := by
  rw [coord_pre]
  unfold coord
  rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]; rfl

end Affine

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] {ρ : EtaleRightTorsor S D} [Group E] {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {δ : Q.ChangeOfGroup ρ θ} {T U V : Over S} {c : T ⟶ A.base.bundle}


variable (s : ρ.F.obj (op T)) (c : T ⟶ A.base.bundle)

/-- The split quotient coordinate in the frame `s`. -/
def param : T.left ⟶ Spec (CommRingCat.of (toralInvariants k P)) :=
  (((Over.mapPullbackAdj f).homEquiv T _).symm ((A.base.chart s).symm c)).left

abbrev test : Test k P := ((algΓ _).obj (Over.mk (param s c))).unop

theorem test_map (b : toralInvariants k P) :
    algebraMap (toralInvariants k P) (test s c) b = coord (param s c) b := rfl

theorem param_pre (g : U ⟶ T) : param (ρ.F.map g.op s) (g ≫ c) = g.left ≫ param s c := by
  have h : (A.base.chart (ρ.F.map g.op s)).symm (g ≫ c) = g ≫ (A.base.chart s).symm c := by
    rw [Equiv.symm_apply_eq, A.base.naturality, Equiv.apply_symm_apply]
  unfold param
  rw [h, Adjunction.homEquiv_naturality_left_symm]; rfl

variable {c s}

def liftMap (p : Frame A δ c) : T.left ⟶ Spec (CommRingCat.of (toralAlgebra k X)) :=
  (((Over.mapPullbackAdj f).homEquiv T _).symm p.x).left

theorem lift_pre (g : U ⟶ T) {b : U ⟶ A.base.bundle} (h : g ≫ c = b) (p : Frame A δ c) :
    liftMap (p.restrict g h) = g.left ≫ liftMap p := by
  unfold liftMap
  change (((Over.mapPullbackAdj f).homEquiv U _).symm (g ≫ p.x)).left = _
  rw [Adjunction.homEquiv_naturality_left_symm]; rfl

theorem lift_weyl (p : Frame A δ c) (w : P.weylGroup) :
    liftMap (p.weyl w) = liftMap p ≫ Spec.map (CommRingCat.ofHom (toralAction k P w).toRingHom) := by
  unfold liftMap Frame.weyl
  dsimp only
  rw [Adjunction.homEquiv_naturality_right_symm, toralSpaceTransport_hom,
    show (w⁻¹).val⁻¹ = w.val from inv_inv w.val]; rfl

theorem lift_cover (p : Frame A δ c) :
    liftMap p ≫ (toralCover k P).left = param (δ.map.app _ p.s) c := by
  unfold param
  rw [show (A.base.chart (δ.map.app _ p.s)).symm c = p.x ≫ (Over.pullback f).map (toralCover k P)
    from (Equiv.symm_apply_eq _).mpr p.covers.symm, Adjunction.homEquiv_naturality_right_symm]; rfl

variable (s : Q.F.obj (op T)) (g : U ⟶ T) (p : Frame A δ (g ≫ c))
  (hp : p.s = Q.F.map g.op s)

include hp in
theorem eval_compat (b : toralInvariants k P) :
    coord (liftMap p) (algebraMap (toralInvariants k P) (toralAlgebra k X) b) =
      g.left.appTop.hom (coord (param (δ.map.app _ s) c) b) := by
  have h := lift_cover p
  rw [hp, NatTrans.naturality_apply δ.map, param_pre] at h
  change liftMap p ≫ Spec.map (CommRingCat.ofHom (algebraMap (toralInvariants k P)
    (toralAlgebra k X))) = _ at h
  have e := congrArg coord h
  rw [coord_post, coord_pre] at e
  exact DFunLike.congr_fun e b

/-- Simultaneous evaluation of the Cartan coordinates and test functions. -/
def joint (hp : p.s = Q.F.map g.op s) :
    coverRing k P (test (δ.map.app _ s) c) →+* Γ(U.left, ⊤) := by
  let := (g.left.appTop.hom.comp (coord (param (δ.map.app _ s) c))).toAlgebra
  let l : toralAlgebra k X →ₐ[toralInvariants k P] Γ(U.left, ⊤) :=
    { coord (liftMap p) with commutes' := eval_compat s g p hp }
  let r : test (δ.map.app _ s) c →ₐ[toralInvariants k P] Γ(U.left, ⊤) :=
    { g.left.appTop.hom with commutes' := fun _ => rfl }
  exact (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).toRingHom

theorem joint_tmul (hp : p.s = Q.F.map g.op s) (b : toralAlgebra k X) (t : test (δ.map.app _ s) c) :
    joint s g p hp (b ⊗ₜ[toralInvariants k P] t) = coord (liftMap p) b * g.left.appTop.hom t := by
  let := (g.left.appTop.hom.comp (coord (param (δ.map.app _ s) c))).toAlgebra
  let l : toralAlgebra k X →ₐ[toralInvariants k P] Γ(U.left, ⊤) :=
    { coord (liftMap p) with commutes' := eval_compat s g p hp }
  let r : test (δ.map.app _ s) c →ₐ[toralInvariants k P] Γ(U.left, ⊤) :=
    { g.left.appTop.hom with commutes' := fun _ => rfl }
  exact Algebra.TensorProduct.lift_tmul l r (fun _ _ => Commute.all _ _) b t


omit [Finite I] in
theorem tensor_ext {C : Type u} [CommRing C] {t : Test k P} {u v : coverRing k P t →+* C}
    (h : ∀ (b : toralAlgebra k X) (a : t), u (b ⊗ₜ[toralInvariants k P] a) =
      v (b ⊗ₜ[toralInvariants k P] a)) : u = v := by
  apply RingHom.ext
  intro x
  refine TensorProduct.inductionOn x h ?_
  · intro x y hx hy
    rw [u.map_add, v.map_add, hx, hy]

theorem joint_sub (hp : p.s = Q.F.map g.op s) (h : V ⟶ U) :
    joint s (h ≫ g) (subFrame g p h) (subFrame_s hp h) =
      h.left.appTop.hom.comp (joint s g p hp) := by
  apply tensor_ext
  intro b t
  rw [RingHom.comp_apply, joint_tmul, joint_tmul, map_mul, subFrame, lift_pre, coord_pre,
    RingHom.comp_apply]
  rfl

theorem joint_weyl (hp : p.s = Q.F.map g.op s) (w : P.weylGroup) :
    joint s g (p.weyl w) hp = (joint s g p hp).comp
      (FixedWeil.act (toralInvariantAction k P) _ w).toRingHom := by
  apply tensor_ext
  intro b t
  rw [joint_tmul, lift_weyl, coord_post, RingHom.comp_apply, RingHom.comp_apply]
  exact (joint_tmul s g p hp (toralAction k P w b) t).symm

theorem lift_inj {p p' : Frame A δ c} (hs : p.s = p'.s) (hx : liftMap p = liftMap p') : p = p' := by
  refine Frame.ext hs ?_
  apply ((Over.mapPullbackAdj f).homEquiv T _).symm.injective
  exact Over.OverMorphism.ext hx

theorem joint_injective {p' : Frame A δ (g ≫ c)}
    {hp : p.s = Q.F.map g.op s} {hp' : p'.s = Q.F.map g.op s}
    (h : joint s g p hp = joint s g p' hp') : p = p' := by
  refine lift_inj (hp.trans hp'.symm) (coord_inj ?_)
  apply RingHom.ext
  intro b
  have e := DFunLike.congr_fun h (b ⊗ₜ[toralInvariants k P] (1 : test (δ.map.app _ s) c))
  rw [joint_tmul, joint_tmul, map_one, mul_one, mul_one] at e
  exact e

theorem mkLift {t : ρ.F.obj (op T)} (x : T.left ⟶ (toralSpace k X).left)
    (h : x ≫ (toralCover k P).left = param t c) :
    ∃ y : T ⟶ (Over.pullback f).obj (toralSpace k X),
      (((Over.mapPullbackAdj f).homEquiv T _).symm y).left = x ∧
      A.base.chart t (y ≫ (Over.pullback f).map (toralCover k P)) = c := by
  let a := ((Over.mapPullbackAdj f).homEquiv T _).symm ((A.base.chart t).symm c)
  have hx : x ≫ (toralSpace k X).hom = ((Over.map f).obj T).hom := by
    rw [← Over.w (toralCover k P), ← Category.assoc, h]
    exact Over.w a
  let l : (Over.map f).obj T ⟶ toralSpace k X := Over.homMk x hx
  have hl : l ≫ toralCover k P = a := Over.OverMorphism.ext h
  refine ⟨(Over.mapPullbackAdj f).homEquiv T _ l, ?_, ?_⟩
  · rw [Equiv.symm_apply_apply]; rfl
  · rw [← Adjunction.homEquiv_naturality_right, hl]
    dsimp only [a]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

variable [IsAffine T.left]

theorem appTop_inj {B : Scheme.{u}} {x y : B ⟶ T.left} (h : x.appTop.hom = y.appTop.hom) :
    x = y := by
  apply (cancel_mono T.left.toSpecΓ).mp
  apply coord_inj
  rw [coord_spec, coord_spec, h]

theorem existsFrame (δ : Q.ChangeOfGroup ρ θ) (s : Q.F.obj (op T)) (c : T ⟶ A.base.bundle)
    (B : Scheme.{u}) (z : coverRing k P (test (δ.map.app _ s) c) →+* Γ(B, ⊤)) :
    ∃ (r : B ⟶ S) (g : Over.mk r ⟶ T) (p : Frame A δ (g ≫ c))
      (hp : p.s = Q.F.map g.op s), joint s g p hp = z := by
  let L := test (δ.map.app _ s) c
  let l : toralAlgebra k X →+* Γ(B, ⊤) := z.comp (Algebra.TensorProduct.includeLeft
    (S := toralInvariants k P) (R := toralInvariants k P) (B := L)).toRingHom
  let r : Γ(T.left, ⊤) →+* Γ(B, ⊤) := z.comp (Algebra.TensorProduct.includeRight
    (R := toralInvariants k P) (A := toralAlgebra k X) (B := L)).toRingHom
  let m := ofCoord r ≫ T.left.isoSpec.inv
  let g : Over.mk (m ≫ T.hom) ⟶ T := Over.homMk m rfl
  have hg : g.left.appTop.hom = r := by
    rw [← coord_spec]
    change coord ((ofCoord r ≫ T.left.isoSpec.inv) ≫ T.left.toSpecΓ) = _
    rw [Category.assoc, Scheme.isoSpec_inv_toSpecΓ]
    exact (congrArg coord (Category.comp_id (ofCoord r))).trans (coord_ofCoord _)
  have hx : ofCoord l ≫ (toralCover k P).left = param (δ.map.app _ (Q.F.map g.op s)) (g ≫ c) := by
    rw [NatTrans.naturality_apply δ.map, param_pre]
    apply coord_inj
    change coord (ofCoord l ≫ Spec.map (CommRingCat.ofHom (algebraMap (toralInvariants k P)
      (toralAlgebra k X)))) = _
    rw [coord_post, coord_ofCoord, coord_pre, hg]
    apply RingHom.ext
    intro b
    change z (algebraMap (toralInvariants k P) (toralAlgebra k X) b ⊗ₜ[toralInvariants k P] (1 : L)) =
      z ((1 : toralAlgebra k X) ⊗ₜ[toralInvariants k P] algebraMap (toralInvariants k P) L b)
    rw [← Algebra.TensorProduct.algebraMap_apply, ← Algebra.TensorProduct.algebraMap_apply']
  obtain ⟨y, hy, hc⟩ := mkLift (c := g ≫ c) (t := δ.map.app _ (Q.F.map g.op s)) (ofCoord l) hx
  let p : Frame A δ (g ≫ c) := ⟨Q.F.map g.op s, y, hc⟩
  refine ⟨_, g, p, rfl, ?_⟩
  apply tensor_ext
  intro b t
  rw [joint_tmul, show liftMap p = ofCoord l from hy, coord_ofCoord, hg]
  change z (b ⊗ₜ[toralInvariants k P] (1 : L)) * z ((1 : toralAlgebra k X) ⊗ₜ[toralInvariants k P] t) = _
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  rfl

/-- An equivariant point supplies the Weyl-compatible coordinates in the chosen frame. -/
def data (δ : Q.ChangeOfGroup ρ θ) (s : Q.F.obj (op T)) (c : T ⟶ A.base.bundle)
    (z : fixedPoints k P (test (δ.map.app _ s) c)) : FamilyChart.Data A δ c s where
  value g p hp := (Units.map (joint s g p hp).toMonoidHom).comp z.val
  nat g p hp h := by
    dsimp only
    rw [joint_sub]
    rfl
  weyl g p hp w χ := by
    change Units.map (joint s g (p.weyl w) hp).toMonoidHom (z.val _) =
      Units.map (joint s g p hp).toMonoidHom (z.val (.ofAdd (Local.characterAction P w χ)))
    rw [joint_weyl, z.property w χ]
    rfl

variable {s} {g} {p}

theorem specialize {g' : V ⟶ T} {p' : Frame A δ (g' ≫ c)}
    {hp : p.s = Q.F.map g.op s} {hp' : p'.s = Q.F.map g'.op s} (h : V.left ⟶ U.left)
    (he : joint s g' p' hp' = h.appTop.hom.comp (joint s g p hp)) (y : families A δ c) (χ : X) :
    y.val _ g' p' (.ofAdd χ) = Units.map h.appTop.hom.toMonoidHom (y.val _ g p (.ofAdd χ)) := by
  have hg : h ≫ g.left = g'.left := by
    apply appTop_inj (T := T)
    apply RingHom.ext
    intro t
    have e := DFunLike.congr_fun he ((1 : toralAlgebra k X) ⊗ₜ[toralInvariants k P]
      (show test (δ.map.app _ s) c from t))
    rw [RingHom.comp_apply, joint_tmul, joint_tmul, map_one, map_one, one_mul, one_mul] at e
    exact e.symm
  obtain ⟨j, rfl, rfl⟩ : ∃ j : V ⟶ U, j.left = h ∧ j ≫ g = g' :=
    ⟨Over.homMk h (by rw [← Over.w g, ← Category.assoc, hg, Over.w]), rfl, Over.OverMorphism.ext hg⟩
  have he' : subFrame g p j = p' := by
    refine lift_inj ((subFrame_s hp j).trans hp'.symm) ?_
    apply coord_inj
    rw [subFrame, lift_pre, coord_pre]
    apply RingHom.ext
    intro b
    have e := DFunLike.congr_fun he (b ⊗ₜ[toralInvariants k P] (1 : test (δ.map.app _ s) c))
    rw [RingHom.comp_apply, joint_tmul, joint_tmul, map_one, map_one, mul_one, mul_one] at e
    exact e.symm
  rw [← he']
  exact y.property.1 g p j χ

/-- The affine point and the family give the same value at every lift in `s`. -/
def Matches (s : Q.F.obj (op T)) (y : families A δ c)
    (z : fixedPoints k P (test (δ.map.app _ s) c)) : Prop :=
  ∀ {U : Over S} (g : U ⟶ T) (p : Frame A δ (g ≫ c)) (hp : p.s = Q.F.map g.op s) (χ : X),
    y.val _ g p (.ofAdd χ) = Units.map (joint s g p hp).toMonoidHom (z.val (.ofAdd χ))

theorem matches_unique (s : Q.F.obj (op T)) (y : families A δ c) :
    ∃! z, Matches s y z := by
  let R := CommRingCat.of (coverRing k P (test (δ.map.app _ s) c))
  let i := Scheme.ΓSpecIso R
  obtain ⟨r, g, p, hp, he⟩ := existsFrame δ s c (Spec R) i.inv.hom
  let z := (Units.map i.hom.hom.toMonoidHom).comp (y.val _ g p)
  have hz {V : Over S} (g' : V ⟶ T) (p' : Frame A δ (g' ≫ c))
      (hp' : p'.s = Q.F.map g'.op s) (χ : X) :
      y.val _ g' p' (.ofAdd χ) = Units.map (joint s g' p' hp').toMonoidHom (z (.ofAdd χ)) := by
    let t := joint s g' p' hp'
    have e : t = (ofCoord t).appTop.hom.comp (joint s g p hp) := by
      rw [he]
      exact (coord_ofCoord t).symm
    refine (specialize (hp' := hp') (hp := hp) (ofCoord t) e y χ).trans ?_
    apply Units.ext
    have h : (ofCoord t).appTop = i.hom ≫ CommRingCat.ofHom t := by
      rw [← Iso.inv_comp_eq]
      exact CommRingCat.hom_ext (coord_ofCoord t)
    rw [Units.coe_map, Units.coe_map]
    change (ofCoord t).appTop.hom _ = _
    rw [h]; rfl
  have eq (x : Rˣ) : Units.map i.hom.hom.toMonoidHom (Units.map (joint s g p hp).toMonoidHom x) = x := by
    rw [he]
    apply Units.ext
    exact ConcreteCategory.congr_hom i.inv_hom_id (x : R)
  have hfix : z ∈ FixedWeil.points (toralInvariantAction k P) (Local.characterAction P)
      (test (δ.map.app _ s) c) := by
    intro w χ
    have hw : y.val _ g (p.weyl w) (.ofAdd χ) = y.val _ g p (.ofAdd (Local.characterAction P w χ)) :=
      (FamilyChart.read s y).weyl g p hp w χ
    rw [← eq (Units.map _ _)]
    change Units.map i.hom.hom.toMonoidHom (y.val _ g p _) = _
    rw [← hw, hz g (p.weyl w) hp, joint_weyl]
    rfl
  refine ⟨⟨z, hfix⟩, fun g' p' hp' => hz g' p' hp', ?_⟩
  intro z' hz'
  apply Subtype.ext
  apply MonoidHom.ext
  intro χ
  change z'.val χ = Units.map i.hom.hom.toMonoidHom (y.val _ g p (.ofAdd χ.toAdd))
  rw [hz' g p hp]
  exact (eq _).symm

omit [IsAffine T.left] in
theorem matches_family (δ : Q.ChangeOfGroup ρ θ) (s : Q.F.obj (op T)) (c : T ⟶ A.base.bundle)
    (z : fixedPoints k P (test (δ.map.app _ s) c)) : ∃! y : families A δ c, Matches s y z := by
  obtain ⟨y, hy, hu⟩ := FamilyChart.existsUnique (data δ s c z)
  refine ⟨y, ?_, fun y' h => hu y' ?_⟩
  · intro U g p hp χ
    rw [hy g p hp]; rfl
  · intro U g p hp
    exact MonoidHom.ext fun χ => h g p hp χ.toAdd

omit [IsAffine T.left] in
theorem Matches.mul {y y' : families A δ c} {z z' : fixedPoints k P (test (δ.map.app _ s) c)}
    (h : Matches s y z) (h' : Matches s y' z') : Matches s (y * y') (z * z') := by
  intro U g p hp χ
  change y.val _ g p (.ofAdd χ) * y'.val _ g p (.ofAdd χ) =
    Units.map (joint s g p hp).toMonoidHom (z.val (.ofAdd χ) * z'.val (.ofAdd χ))
  rw [h g p hp, h' g p hp, map_mul]

/-- On an affine test with a chosen section of the auxiliary torsor the fixed
families are precisely the equivariant points on the split tensor product. -/
def equiv (δ : Q.ChangeOfGroup ρ θ) (s : Q.F.obj (op T)) (c : T ⟶ A.base.bundle) :
    families A δ c ≃* fixedPoints k P (test (δ.map.app _ s) c) where
  toFun y := (matches_unique s y).exists.choose
  invFun z := (matches_family δ s c z).exists.choose
  left_inv y := (matches_family δ s c _).unique
    (matches_family δ s c (matches_unique s y).exists.choose).exists.choose_spec
    (matches_unique s y).exists.choose_spec
  right_inv z := (matches_unique s _).unique
    (matches_unique s (matches_family δ s c z).exists.choose).exists.choose_spec
    (matches_family δ s c z).exists.choose_spec
  map_mul' y y' := (matches_unique s (y * y')).unique (matches_unique s (y * y')).exists.choose_spec
    (Matches.mul (matches_unique s y).exists.choose_spec (matches_unique s y').exists.choose_spec)

theorem equiv_spec (s : Q.F.obj (op T)) (y : families A δ c) : Matches s y (equiv δ s c y) :=
  (matches_unique s y).exists.choose_spec

end Langlands.Ngo.Cameral.FixedChart

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] {ρ : EtaleRightTorsor S D} [Group E] {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {δ : Q.ChangeOfGroup ρ θ} {T U V : Over S} {c : T ⟶ A.base.bundle}



variable {b : U ⟶ A.base.bundle}

def Frame.relabel {c' : T ⟶ A.base.bundle} (p : Frame A δ c) (e : c = c') : Frame A δ c' :=
  ⟨p.s, p.x, p.covers.trans e⟩

theorem value_congr (y : families A δ c) {g g' : U ⟶ T} {p : Frame A δ (g ≫ c)}
    {p' : Frame A δ (g' ≫ c)} (h : g = g') (hs : p.s = p'.s) (hx : p.x = p'.x) :
    y.val U g p = y.val U g' p' := by
  subst g'; rw [Frame.ext hs hx]

/-- Restriction of a family along a compatible map of parameters. -/
def familyRes (g : U ⟶ T) (h : g ≫ c = b) : families A δ c →* families A δ b where
  toFun y := ⟨fun _ l p => y.val _ (l ≫ g) (p.relabel (by rw [Category.assoc, h])), by
    constructor
    · intro V W l p m χ
      let p' := p.relabel (c' := (l ≫ g) ≫ c) (by rw [Category.assoc, h])
      refine Eq.trans ?_ (y.property.1 (l ≫ g) p' m χ)
      dsimp only
      refine DFunLike.congr_fun (value_congr y (Category.assoc m l g) ?_ ?_) _ <;> rfl
    · intro V l p q χ
      exact y.property.2 (l ≫ g) (p.relabel (by rw [Category.assoc, h])) q χ⟩
  map_one' := rfl
  map_mul' _ _ := rfl

namespace FixedChart

variable {s : Q.F.obj (op T)} {t : Q.F.obj (op U)}

def testMap {s : ρ.F.obj (op T)} {t : ρ.F.obj (op U)} (g : U ⟶ T)
    (hs : ρ.F.map g.op s = t) (hc : g ≫ c = b) : test s c ⟶ test t b := by
  subst t b
  exact (algΓ _).map (Over.homMk g.left (param_pre s c g).symm :
    Over.mk (param (ρ.F.map g.op s) (g ≫ c)) ⟶ Over.mk (param s c)) |>.unop

theorem testMap_hom {s : ρ.F.obj (op T)} {t : ρ.F.obj (op U)} (g : U ⟶ T)
    (hs : ρ.F.map g.op s = t) (hc : g ≫ c = b) :
    (testMap g hs hc).hom.toRingHom = g.left.appTop.hom := by subst t b; rfl

theorem equiv_naturality [IsAffine T.left] [IsAffine U.left] (g : U ⟶ T)
    (hs : Q.F.map g.op s = t) (hc : g ≫ c = b) (y : families A δ c) :
    equiv δ t b (familyRes g hc y) = (fixed k P).map
      (testMap g ((NatTrans.naturality_apply δ.map g.op s).symm.trans (congrArg (δ.map.app _) hs)) hc)
      (equiv δ s c y) := by
  let ht := (NatTrans.naturality_apply δ.map g.op s).symm.trans (congrArg (δ.map.app _) hs)
  let m := testMap g ht hc
  apply (matches_unique t _).unique (equiv_spec t (familyRes g hc y))
  intro V l p hp χ
  let p' := p.relabel (c' := (l ≫ g) ≫ c) (by rw [Category.assoc, hc])
  have hp' : p'.s = Q.F.map (l ≫ g).op s := by rw [frame_map, hs]; exact hp
  have e : joint s (l ≫ g) p' hp' = (joint t l p hp).comp (coverMap m) := by
    apply tensor_ext
    intro u v
    rw [joint_tmul, RingHom.comp_apply]
    change _ = joint t l p hp (u ⊗ₜ[toralInvariants k P] (m.hom.toRingHom v))
    rw [joint_tmul, testMap_hom]
    rfl
  refine (equiv_spec s y (l ≫ g) p' hp' χ).trans ?_
  rw [e]; rfl

theorem equiv_reframe [IsAffine T.left] (δ : Q.ChangeOfGroup ρ θ) (s : Q.F.obj (op T))
    (y : families A (.id ρ) c) :
    equiv δ s c (reframe δ c y) = equiv (.id ρ) (δ.map.app _ s) c y := by
  apply (matches_unique s _).unique (equiv_spec s (reframe δ c y))
  intro U g p hp χ
  have ho : p.outer.s = ρ.F.map g.op (δ.map.app _ s) := by
    change δ.map.app _ p.s = _
    rw [hp, NatTrans.naturality_apply δ.map]
  have he : joint s g p hp = joint (δ.map.app _ s) g p.outer ho := by
    apply tensor_ext
    intro u v
    exact (joint_tmul s g p hp u v).trans (joint_tmul (δ.map.app _ s) g p.outer ho u v).symm
  rw [he]
  exact equiv_spec _ y g p.outer ho χ

end FixedChart
end Langlands.Ngo.Cameral
