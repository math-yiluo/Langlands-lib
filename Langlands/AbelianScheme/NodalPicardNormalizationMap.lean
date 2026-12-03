import Langlands.AbelianScheme.NodalPicardKernelStatement
import Langlands.AbelianScheme.PicardClassMap
import Langlands.AbelianScheme.FiniteProductAbelianScheme
import Langlands.GroupScheme.RelativeIdentityComponent.OverField
import Langlands.GroupScheme.Multiplicative
import WeilConjectures.AlgebraicGeometry.Picard.Degree

/-! # The normalization map on the identity component of the Picard scheme of a nodal curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

namespace NodalNormalization

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (D : NodalNormalization p)

instance smoothOfRelativeDimension_c (j : Fin D.numComponents) :
    SmoothOfRelativeDimension 1 (D.c j) :=
  (D.isSmoothProperCurve j).1

instance isProper_c (j : Fin D.numComponents) : IsProper (D.c j) :=
  (D.isSmoothProperCurve j).2.1

instance geometricallyConnected_c (j : Fin D.numComponents) : GeometricallyConnected (D.c j) :=
  (D.isSmoothProperCurve j).2.2

instance smooth_c (j : Fin D.numComponents) : Smooth (D.c j) :=
  SmoothOfRelativeDimension.smooth 1 (D.c j)

theorem baseChange_snd (j : Fin D.numComponents) (T : Over (Spec (.of k))) :
    D.baseChange j T ≫ pullback.snd p T.hom = pullback.snd (D.c j) T.hom := by
  simp [baseChange]

theorem baseChangeMap_comp_baseChange (j : Fin D.numComponents) {T T' : Over (Spec (.of k))}
    (a : T' ⟶ T) :
    baseChangeMap (D.c j) a ≫ D.baseChange j T = D.baseChange j T' ≫ baseChangeMap p a := by
  apply pullback.hom_ext <;> simp [baseChange]

/-- Pulling back to the normalization commutes with base change. -/
theorem pic_map_baseChange_baseChangeMap (j : Fin D.numComponents) {T T' : Over (Spec (.of k))}
    (a : T' ⟶ T) (L : (pullback p T.hom).Pic) :
    Scheme.Pic.map (D.baseChange j T') (Scheme.Pic.map (baseChangeMap p a) L) =
      Scheme.Pic.map (baseChangeMap (D.c j) a) (Scheme.Pic.map (D.baseChange j T) L) := by
  rw [← Scheme.Pic.map_comp, ← Scheme.Pic.map_comp, baseChangeMap_comp_baseChange]

/-- Line bundles pulled back from the base stay pulled back from the base on the normalization. -/
theorem pic_map_baseChange_snd (j : Fin D.numComponents) (T : Over (Spec (.of k)))
    (N : T.left.Pic) :
    Scheme.Pic.map (D.baseChange j T) (Scheme.Pic.map (pullback.snd p T.hom) N) =
      Scheme.Pic.map (pullback.snd (D.c j) T.hom) N := by
  rw [← Scheme.Pic.map_comp, baseChange_snd]

end NodalNormalization

/-- The data entering the description of the identity component `P` of the Picard scheme `Q` of
a proper curve `p : X ⟶ Spec k` with a `NodalNormalization` `D`: the representation of the
Picard functor by `Q`, Jacobians `J j` of the components of the normalization, rational points
of `X` and of the components, the cohomological condition `𝒪_T ≅ f_{T,*} 𝒪` for `X` and the
components, and the torus family `𝓛` of `NodalPicardKernelStatement`. -/
structure NodalPicardData {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) where
  /-- The Picard scheme. -/
  Q : CommGroupScheme (Spec (.of k))
  /-- The representation of the Picard functor by `Q`. -/
  e : (picardFunctor p).obj.RepresentableBy Q.X
  he : IsPicardMul p e
  /-- The identity component. -/
  P : CommGroupScheme (Spec (.of k))
  /-- The inclusion of the identity component. -/
  i : P ⟶ Q
  hi : GroupScheme.IsRelativeIdentityComponent Q.toGrp (CommGroupScheme.groupHom i)
  /-- The normalization. -/
  D : NodalNormalization p
  /-- A rational point of `X`. -/
  σ : Spec (.of k) ⟶ X
  hσ : σ ≫ p = 𝟙 _
  hf : ∀ T : Over (Spec (.of k)), IsIso (pushforwardUnitMap (pullback.snd p T.hom))
  /-- Rational points of the components. -/
  σC : ∀ j, Spec (.of k) ⟶ D.C j
  hσC : ∀ j, σC j ≫ D.c j = 𝟙 _
  hc : ∀ j (T : Over (Spec (.of k))), IsIso (pushforwardUnitMap (pullback.snd (D.c j) T.hom))
  /-- The Jacobians of the components. -/
  J : Fin D.numComponents → AbelianScheme (Spec (.of k))
  /-- The representations of `Pic⁰` of the components. -/
  rJ : ∀ j, (picardFunctorDegree (D.c j) 0).obj.RepresentableBy (J j).X
  hrJ : ∀ j, IsPicardZeroMul (D.c j) (rJ j)
  /-- The rank of the torus. -/
  r : ℕ
  /-- The torus family of line bundles. -/
  𝓛 : (pullback p (GroupScheme.splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X.hom).Pic
  map_mul : ∀ (T : Over (Spec (.of k)))
    (x y : T ⟶ (GroupScheme.splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X),
    Scheme.Pic.map (baseChangeMap p (x * y)) 𝓛 =
      Scheme.Pic.map (baseChangeMap p x) 𝓛 * Scheme.Pic.map (baseChangeMap p y) 𝓛
  map_baseChange : ∀ (T : Over (Spec (.of k)))
    (x : T ⟶ (GroupScheme.splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X)
    (j : Fin D.numComponents),
    Scheme.Pic.map (D.baseChange j T) (Scheme.Pic.map (baseChangeMap p x) 𝓛) = 1
  exists_eq : ∀ (T : Over (Spec (.of k))) (L : (pullback p T.hom).Pic),
    (∀ j : Fin D.numComponents, Scheme.Pic.map (D.baseChange j T) L ∈
      (Scheme.Pic.mapHom (pullback.snd (D.c j) T.hom)).range) →
    ∃ (x : T ⟶ (GroupScheme.splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X) (M : T.left.Pic),
      L = Scheme.Pic.map (baseChangeMap p x) 𝓛 * Scheme.Pic.map (pullback.snd p T.hom) M
  eq_one : ∀ (T : Over (Spec (.of k)))
    (x : T ⟶ (GroupScheme.splitTorus (Spec (.of k)) (ULift.{u} (Fin r))).X),
    Scheme.Pic.map (baseChangeMap p x) 𝓛 ∈ (Scheme.Pic.mapHom (pullback.snd p T.hom)).range →
      x = 1

namespace NodalPicardData

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)}
  (S : NodalPicardData p)

/-- The inclusion of the identity component, as a morphism of schemes over `k`. -/
abbrev incl : S.P.X ⟶ S.Q.X := (CommGroupScheme.groupHom S.i).hom.hom

/-- A line bundle on `X ×_k P` whose class is the inclusion `P ⟶ Q`. -/
def universalBundle : (pullback p S.P.X.hom).Pic :=
  (picardClass_surjective (e := S.e) S.σ S.hσ S.hf S.P.X S.incl).choose

theorem picardClass_universalBundle : picardClass S.e S.P.X S.universalBundle = S.incl :=
  (picardClass_surjective (e := S.e) S.σ S.hσ S.hf S.P.X S.incl).choose_spec

theorem picardClass_map_universalBundle {T : Over (Spec (.of k))} (y : T ⟶ S.P.X) :
    picardClass S.e T (Scheme.Pic.map (baseChangeMap p y) S.universalBundle) = y ≫ S.incl := by
  rw [picardClass_map, picardClass_universalBundle]

/-- A line bundle with the class of a point of `P` is the pullback of the universal bundle,
twisted by a line bundle from the base. -/
theorem exists_eq_universalBundle {T : Over (Spec (.of k))} (y : T ⟶ S.P.X)
    (L : (pullback p T.hom).Pic) (hL : picardClass S.e T L = y ≫ S.incl) :
    ∃ N : T.left.Pic, L = Scheme.Pic.map (baseChangeMap p y) S.universalBundle *
      Scheme.Pic.map (pullback.snd p T.hom) N :=
  (picardClass_eq_iff S.he S.hf L _).1 (hL.trans (S.picardClass_map_universalBundle y).symm)

/-- Line bundles pulled back from the base have fibrewise degree zero. -/
theorem picardPresheafDegree_map_snd (j : Fin S.D.numComponents) {T : Over (Spec (.of k))}
    (N : T.left.Pic) (t : T.left) :
    picardPresheafDegree (S.D.c j) (T := T)
      (Scheme.Pic.map (pullback.snd (S.D.c j) T.hom) N) t = 0 := by
  have h1 : (1 : (pullback (S.D.c j) T.hom).Pic) ∈
      (picardSubfunctorDegree (S.D.c j) 0).obj (op T) :=
    (picardSubgroupDegreeZero (S.D.c j) T).one_mem
  have h := picardPresheafDegree_mul_map_snd (S.D.c j) (T := T) 1 N
  rw [one_mul] at h
  rw [h]
  exact (mem_picardSubfunctorDegree_iff (S.D.c j) 0 _).1 h1 t

/-- The pullback of the universal bundle to every component of the normalization has fibrewise
degree zero: the degree is locally constant on the connected scheme `P`, and at the identity
the universal bundle comes from the base. -/
theorem picardPresheafDegree_universalBundle (j : Fin S.D.numComponents) (t : S.P.X.left) :
    picardPresheafDegree (S.D.c j) (T := S.P.X)
      (Scheme.Pic.map (S.D.baseChange j S.P.X) S.universalBundle) t = 0 := by
  have : ConnectedSpace S.P.X.left :=
    GroupScheme.RelativeIdentityComponent.connectedSpace_of_isRelativeIdentityComponent S.hi
  have hlc := isLocallyConstant_picardPresheafDegree (S.D.c j) (T := S.P.X)
    (Scheme.Pic.map (S.D.baseChange j S.P.X) S.universalBundle)
  let η₀ : 𝟙_ (Over (Spec (.of k))) ⟶ S.P.X := η[S.P.X]
  let b : (𝟙_ (Over (Spec (.of k)))).left := GroupScheme.IdentityComponent.basePoint k
  rw [hlc.apply_eq_of_preconnectedSpace t (η₀.left b)]
  have hmap := picardPresheafDegree_map (S.D.c j) η₀
    (Scheme.Pic.map (S.D.baseChange j S.P.X) S.universalBundle) b
  change picardPresheafDegree (S.D.c j) (Scheme.Pic.map (baseChangeMap (S.D.c j) η₀)
    (Scheme.Pic.map (S.D.baseChange j S.P.X) S.universalBundle)) b = _ at hmap
  rw [← hmap, ← S.D.pic_map_baseChange_baseChangeMap]
  have hone : η₀ ≫ S.incl = 1 := by
    rw [Hom.one_def, CartesianMonoidalCategory.toUnit_unique (CartesianMonoidalCategory.toUnit _) (𝟙 _),
      Category.id_comp]
    exact IsMonHom.one_hom (f := S.incl)
  obtain ⟨N, hN⟩ := (picardClass_eq_one_iff S.he S.hf _).1
    ((S.picardClass_map_universalBundle η₀).trans hone)
  rw [← hN, Scheme.Pic.mapHom_apply, S.D.pic_map_baseChange_snd]
  exact S.picardPresheafDegree_map_snd j N b

/-- The pullback of the universal bundle to the component `C j` of the normalization, as a
class of fibrewise degree zero. -/
def universalBundleDegreeZero (j : Fin S.D.numComponents) :
    (picardSubfunctorDegree (S.D.c j) 0).toFunctor.obj (op S.P.X) :=
  ⟨Scheme.Pic.map (S.D.baseChange j S.P.X) S.universalBundle,
    (mem_picardSubfunctorDegree_iff (S.D.c j) 0 _).2
      (S.picardPresheafDegree_universalBundle j)⟩

/-- The `j`-th component `P ⟶ J j` of the normalization map: the class of the pullback of the
universal bundle to `C j ×_k P`. -/
def φ (j : Fin S.D.numComponents) : S.P.X ⟶ (S.J j).X :=
  degreeZeroClass (S.rJ j) S.P.X (S.universalBundleDegreeZero j)

/-- Twisting by a line bundle from the base does not change the degree-zero class. -/
theorem degreeZeroClass_mul_map_snd (j : Fin S.D.numComponents) {T : Over (Spec (.of k))}
    (L : (pullback (S.D.c j) T.hom).Pic)
    (hL : L ∈ (picardSubfunctorDegree (S.D.c j) 0).obj (op T)) (N : T.left.Pic)
    (h : L * Scheme.Pic.map (pullback.snd (S.D.c j) T.hom) N ∈
      (picardSubfunctorDegree (S.D.c j) 0).obj (op T)) :
    degreeZeroClass (S.rJ j) T ⟨L * Scheme.Pic.map (pullback.snd (S.D.c j) T.hom) N, h⟩ =
      degreeZeroClass (S.rJ j) T ⟨L, hL⟩ := by
  rw [degreeZeroClass_eq_iff]
  have hN : Scheme.Pic.map (pullback.snd (S.D.c j) T.hom) N ∈
      (toPicardFunctorHom (S.D.c j) T).ker := by
    rw [← range_pic_mapHom_snd_eq_ker_toPicardFunctorHom (S.D.c j) (S.hc j) T]
    exact ⟨N, rfl⟩
  change toPicardFunctorHom (S.D.c j) T (L * Scheme.Pic.map (pullback.snd (S.D.c j) T.hom) N) =
    toPicardFunctorHom (S.D.c j) T L
  rw [_root_.map_mul, MonoidHom.mem_ker.1 hN, mul_one]

/-- **The normalization map on points.** If `L` has the class of a point `y` of `P`, then the
pullback of `L` to `C j ×_k T` has fibrewise degree zero and its class is `y ≫ φ j`. -/
theorem exists_degreeZeroClass_eq (j : Fin S.D.numComponents) {T : Over (Spec (.of k))}
    (y : T ⟶ S.P.X) (L : (pullback p T.hom).Pic) (hL : picardClass S.e T L = y ≫ S.incl) :
    ∃ h : Scheme.Pic.map (S.D.baseChange j T) L ∈ (picardSubfunctorDegree (S.D.c j) 0).obj (op T),
      degreeZeroClass (S.rJ j) T ⟨_, h⟩ = y ≫ S.φ j := by
  obtain ⟨N, hN⟩ := S.exists_eq_universalBundle y L hL
  let L₀ : (pullback (S.D.c j) T.hom).Pic := Scheme.Pic.map (baseChangeMap (S.D.c j) y)
    (Scheme.Pic.map (S.D.baseChange j S.P.X) S.universalBundle)
  have hL₀ : L₀ ∈ (picardSubfunctorDegree (S.D.c j) 0).obj (op T) :=
    ((picardSubfunctorDegree (S.D.c j) 0).toFunctor.map y.op (S.universalBundleDegreeZero j)).2
  have hL₀φ : degreeZeroClass (S.rJ j) T ⟨L₀, hL₀⟩ = y ≫ S.φ j :=
    degreeZeroClass_map (S.rJ j) y (S.universalBundleDegreeZero j)
  have hL' : Scheme.Pic.map (S.D.baseChange j T) L =
      L₀ * Scheme.Pic.map (pullback.snd (S.D.c j) T.hom) N := by
    rw [hN, Scheme.Pic.map_mul, S.D.pic_map_baseChange_baseChangeMap,
      S.D.pic_map_baseChange_snd]
  have hmem : L₀ * Scheme.Pic.map (pullback.snd (S.D.c j) T.hom) N ∈
      (picardSubfunctorDegree (S.D.c j) 0).obj (op T) :=
    (mem_picardSubfunctorDegree_iff (S.D.c j) 0 _).2 fun t ↦
      (congrFun (picardPresheafDegree_mul_map_snd (S.D.c j) (T := T) L₀ N) t).trans
        ((mem_picardSubfunctorDegree_iff (S.D.c j) 0 _).1 hL₀ t)
  refine ⟨hL' ▸ hmem, ?_⟩
  have e : (⟨Scheme.Pic.map (S.D.baseChange j T) L, hL' ▸ hmem⟩ :
      (picardSubfunctorDegree (S.D.c j) 0).toFunctor.obj (op T)) = ⟨_, hmem⟩ := Subtype.ext hL'
  rw [e, S.degreeZeroClass_mul_map_snd j L₀ hL₀ N hmem, hL₀φ]

theorem mul_comp_φ (j : Fin S.D.numComponents) {T : Over (Spec (.of k))} (y y' : T ⟶ S.P.X) :
    (y * y') ≫ S.φ j = (y ≫ S.φ j) * (y' ≫ S.φ j) := by
  let L := Scheme.Pic.map (baseChangeMap p y) S.universalBundle
  let L' := Scheme.Pic.map (baseChangeMap p y') S.universalBundle
  have h : picardClass S.e T (L * L') = (y * y') ≫ S.incl := by
    rw [picardClass_mul S.he, S.picardClass_map_universalBundle,
      S.picardClass_map_universalBundle, MonObj.mul_comp]
  obtain ⟨hx, hxy⟩ := S.exists_degreeZeroClass_eq j y L (S.picardClass_map_universalBundle y)
  obtain ⟨hx', hxy'⟩ :=
    S.exists_degreeZeroClass_eq j y' L' (S.picardClass_map_universalBundle y')
  obtain ⟨hx'', hxy''⟩ := S.exists_degreeZeroClass_eq j (y * y') (L * L') h
  have hm := Scheme.Pic.map_mul (S.D.baseChange j T) L L'
  have hmem : Scheme.Pic.map (S.D.baseChange j T) L * Scheme.Pic.map (S.D.baseChange j T) L' ∈
      (picardSubfunctorDegree (S.D.c j) 0).obj (op T) := hm ▸ hx''
  have e : (⟨Scheme.Pic.map (S.D.baseChange j T) (L * L'), hx''⟩ :
      (picardSubfunctorDegree (S.D.c j) 0).toFunctor.obj (op T)) = ⟨_, hmem⟩ := Subtype.ext hm
  rw [← hxy'', ← hxy, ← hxy', e]
  exact degreeZeroClass_mul (S.hrJ j) _ _ hx hx' hmem

theorem φ_naturality (j : Fin S.D.numComponents) {T T' : Over (Spec (.of k))} (a : T' ⟶ T)
    (y : T ⟶ S.P.X) :
    (MonoidHom.mk' (fun y : T' ⟶ S.P.X ↦ y ≫ S.φ j) (S.mul_comp_φ j)) (a ≫ y) =
      a ≫ (MonoidHom.mk' (fun y : T ⟶ S.P.X ↦ y ≫ S.φ j) (S.mul_comp_φ j)) y := by
  simp only [MonoidHom.mk'_apply, Category.assoc]

/-- The `j`-th component of the normalization map, as a homomorphism of group schemes. -/
def φHom (j : Fin S.D.numComponents) : S.P.toGrp ⟶ (S.J j).toGrp :=
  GroupScheme.homOfPoints (fun _ ↦ MonoidHom.mk' (fun y ↦ y ≫ S.φ j) (S.mul_comp_φ j))
    (S.φ_naturality j)

theorem comp_φHom (j : Fin S.D.numComponents) {T : Over (Spec (.of k))} (y : T ⟶ S.P.X) :
    y ≫ (S.φHom j).hom.hom = y ≫ S.φ j :=
  GroupScheme.comp_homOfPoints _ (S.φ_naturality j) T y

/-- The product of the Jacobians of the components of the normalization. -/
abbrev jacobian : AbelianScheme (Spec (.of k)) :=
  AbelianScheme.pi fun j : ULift.{u} (Fin S.D.numComponents) ↦ S.J j.down

/-- The projection from the product of the Jacobians to the Jacobian of one component. -/
def jacobianπ (j : ULift.{u} (Fin S.D.numComponents)) : S.jacobian.X ⟶ (S.J j.down).X :=
  (Pi.π (fun j : ULift.{u} (Fin S.D.numComponents) ↦ (S.J j.down).toGrp) j).hom.hom

/-- **The normalization map** `P ⟶ ∏ⱼ J j`. -/
def normalizationMap : S.P ⟶ S.jacobian.toCommGroupScheme :=
  Additive.ofMul (Pi.lift fun j : ULift.{u} (Fin S.D.numComponents) ↦ S.φHom j.down)

theorem comp_normalizationMap_π {T : Over (Spec (.of k))} (y : T ⟶ S.P.X)
    (j : ULift.{u} (Fin S.D.numComponents)) :
    y ≫ (CommGroupScheme.groupHom S.normalizationMap).hom.hom ≫ S.jacobianπ j =
      y ≫ S.φ j.down := by
  have h := congrArg (fun f : S.P.toGrp ⟶ (S.J j.down).toGrp ↦ y ≫ f.hom.hom)
    (Pi.lift_comp_π (fun j : ULift.{u} (Fin S.D.numComponents) ↦ S.φHom j.down) j)
  exact h.trans (S.comp_φHom j.down y)

/-- Points of the product of the Jacobians are determined by their components. -/
theorem jacobian_ext {T : Over (Spec (.of k))} {a b : T ⟶ S.jacobian.X}
    (h : ∀ j : ULift.{u} (Fin S.D.numComponents), a ≫ S.jacobianπ j = b ≫ S.jacobianπ j) :
    a = b :=
  (GroupScheme.piPointsEquiv (fun j : ULift.{u} (Fin S.D.numComponents) ↦ (S.J j.down).toGrp)
    T).injective (funext h)

/-- The projections of the product of the Jacobians are homomorphisms. -/
theorem one_comp_jacobianπ {T : Over (Spec (.of k))} (j : ULift.{u} (Fin S.D.numComponents)) :
    (1 : T ⟶ S.jacobian.X) ≫ S.jacobianπ j = 1 :=
  congrFun (map_one (GroupScheme.piPointsEquiv
    (fun j : ULift.{u} (Fin S.D.numComponents) ↦ (S.J j.down).toGrp) T)) j

end NodalPicardData

end Langlands.AbelianScheme
