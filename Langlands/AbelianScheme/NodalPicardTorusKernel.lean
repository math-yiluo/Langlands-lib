import Langlands.AbelianScheme.NodalPicardNormalizationMap
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.SmoothProducts
import Langlands.GroupScheme.Torus.KernelCocharacters

/-! # The torus in the identity component of the Picard scheme of a nodal curve -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme.NodalPicardData

open Langlands.GroupScheme

variable {k : Type u} [Field k] {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} (S : NodalPicardData p)

/-- The split torus `𝔾ₘʳ` parametrizing the torus family. -/
abbrev torus : GroupScheme (Spec (.of k)) := splitTorus (Spec (.of k)) (ULift.{u} (Fin S.r))

/-- The pullback of the torus family along a point of the torus. -/
abbrev torusBundle {T : Over (Spec (.of k))} (z : T ⟶ S.torus.X) : (pullback p T.hom).Pic :=
  Scheme.Pic.map (baseChangeMap p z) S.𝓛

theorem torusBundle_comp {T T' : Over (Spec (.of k))} (a : T' ⟶ T) (z : T ⟶ S.torus.X) :
    S.torusBundle (a ≫ z) = Scheme.Pic.map (baseChangeMap p a) (S.torusBundle z) := by
  rw [torusBundle, baseChangeMap_comp, Scheme.Pic.map_comp]

theorem picardClass_torusBundle_mul {T : Over (Spec (.of k))} (z z' : T ⟶ S.torus.X) :
    picardClass S.e T (S.torusBundle (z * z')) =
      picardClass S.e T (S.torusBundle z) * picardClass S.e T (S.torusBundle z') := by
  rw [torusBundle, S.map_mul, picardClass_mul S.he]

theorem picardClass_torusBundle_naturality {T T' : Over (Spec (.of k))} (a : T' ⟶ T)
    (z : T ⟶ S.torus.X) :
    (MonoidHom.mk' (fun z : T' ⟶ S.torus.X ↦ picardClass S.e T' (S.torusBundle z))
      S.picardClass_torusBundle_mul) (a ≫ z) =
      a ≫ (MonoidHom.mk' (fun z : T ⟶ S.torus.X ↦ picardClass S.e T (S.torusBundle z))
        S.picardClass_torusBundle_mul) z := by
  simp only [MonoidHom.mk'_apply]
  rw [torusBundle_comp, picardClass_map]

/-- The homomorphism from the torus to the Picard scheme classifying the torus family. -/
def torusToPicard : S.torus ⟶ S.Q.toGrp :=
  homOfPoints (fun T ↦ MonoidHom.mk' (fun z : T ⟶ S.torus.X ↦ picardClass S.e T (S.torusBundle z))
    S.picardClass_torusBundle_mul) S.picardClass_torusBundle_naturality

theorem comp_torusToPicard {T : Over (Spec (.of k))} (z : T ⟶ S.torus.X) :
    z ≫ S.torusToPicard.hom.hom = picardClass S.e T (S.torusBundle z) :=
  comp_homOfPoints _ S.picardClass_torusBundle_naturality T z

instance isOpenImmersion_incl : IsOpenImmersion (CommGroupScheme.groupHom S.i).hom.hom.left :=
  S.hi.isOpenImmersion

instance mono_incl : Mono S.incl :=
  IdentityComponent.mono_hom_hom (CommGroupScheme.groupHom S.i)

/-- The torus lands in the identity component: its image is connected and contains the
identity point. -/
theorem range_torusToPicard_subset :
    Set.range S.torusToPicard.hom.hom.left ⊆
      Set.range (CommGroupScheme.groupHom S.i).hom.hom.left := by
  rw [RelativeIdentityComponent.range_eq_connectedComponent S.hi]
  refine (isConnected_range S.torusToPicard.hom.hom.left.continuous).isPreconnected
    |>.subset_connectedComponent ⟨IdentityComponent.identityPoint S.torus, ?_⟩
  simp only [IdentityComponent.identityPoint]
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, IsMonHom.one_hom]

/-- The homomorphism from the torus to the identity component `P` of the Picard scheme. -/
def torusMap : S.torus ⟶ S.P.toGrp :=
  IdentityComponent.liftHom (CommGroupScheme.groupHom S.i) S.torusToPicard
    S.range_torusToPicard_subset

theorem torusMap_incl : S.torusMap.hom.hom ≫ S.incl = S.torusToPicard.hom.hom :=
  IdentityComponent.liftHomOver_fac _ _ _

theorem comp_torusMap_incl {T : Over (Spec (.of k))} (z : T ⟶ S.torus.X) :
    (z ≫ S.torusMap.hom.hom) ≫ S.incl = picardClass S.e T (S.torusBundle z) := by
  rw [Category.assoc, torusMap_incl, comp_torusToPicard]

/-- The torus is killed by the normalization map: the torus family is trivial on every
component of the normalization. -/
theorem torusMap_comp_normalizationMap {T : Over (Spec (.of k))} (z : T ⟶ S.torus.X) :
    (z ≫ S.torusMap.hom.hom) ≫ (CommGroupScheme.groupHom S.normalizationMap).hom.hom = 1 := by
  apply S.jacobian_ext
  intro j
  rw [Category.assoc, S.comp_normalizationMap_π, S.one_comp_jacobianπ]
  obtain ⟨h, hφ⟩ := S.exists_degreeZeroClass_eq j.down (z ≫ S.torusMap.hom.hom)
    (S.torusBundle z) (S.comp_torusMap_incl z).symm
  rw [← hφ]
  have h1 : (1 : (pullback (S.D.c j.down) T.hom).Pic) ∈
      (picardSubfunctorDegree (S.D.c j.down) 0).obj (op T) :=
    (picardSubgroupDegreeZero (S.D.c j.down) T).one_mem
  have e : (⟨_, h⟩ : (picardSubfunctorDegree (S.D.c j.down) 0).toFunctor.obj (op T)) =
      ⟨(1 : (pullback (S.D.c j.down) T.hom).Pic), h1⟩ :=
    Subtype.ext (S.map_baseChange T z j.down)
  rw [e]
  exact degreeZeroClass_one (S.hrJ j.down) T h1

/-- The torus map on points, as a homomorphism into the kernel of the normalization map. -/
def torusKernelHom (T : Over (Spec (.of k))) :
    (T ⟶ S.torus.X) →*
      ((yonedaGrp.map (CommGroupScheme.groupHom S.normalizationMap)).app (op T)).hom.ker where
  toFun z := ⟨z ≫ S.torusMap.hom.hom, MonoidHom.mem_ker.2 (S.torusMap_comp_normalizationMap z)⟩
  map_one' := Subtype.ext (MonObj.one_comp _)
  map_mul' _ _ := Subtype.ext (MonObj.mul_comp _ _ _)

theorem torusKernelHom_injective (T : Over (Spec (.of k))) :
    Function.Injective (S.torusKernelHom T) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  have h1 : z ≫ S.torusMap.hom.hom = 1 := congrArg Subtype.val hz
  have h2 : picardClass S.e T (S.torusBundle z) = 1 := by
    rw [← S.comp_torusMap_incl, h1, MonObj.one_comp]
  exact S.eq_one T z ((picardClass_eq_one_iff S.he S.hf _).1 h2)

theorem torusKernelHom_surjective (T : Over (Spec (.of k))) :
    Function.Surjective (S.torusKernelHom T) := by
  intro x
  let y : T ⟶ S.P.X := x.1
  have hy' : y ≫ (CommGroupScheme.groupHom S.normalizationMap).hom.hom = 1 := x.2
  obtain ⟨L, hL⟩ := picardClass_surjective (e := S.e) S.σ S.hσ S.hf T (y ≫ S.incl)
  have hj : ∀ j : Fin S.D.numComponents, Scheme.Pic.map (S.D.baseChange j T) L ∈
      (Scheme.Pic.mapHom (pullback.snd (S.D.c j) T.hom)).range := by
    intro j
    obtain ⟨h, hφ⟩ := S.exists_degreeZeroClass_eq j y L hL
    have h1 : y ≫ S.φ j = 1 := (S.comp_normalizationMap_π y ⟨j⟩).symm.trans (by
      rw [← Category.assoc, hy', S.one_comp_jacobianπ])
    exact (degreeZeroClass_eq_one_iff (S.hrJ j) (S.hc j) ⟨_, h⟩).1 (hφ.trans h1)
  obtain ⟨z, M, hzM⟩ := S.exists_eq T L hj
  refine ⟨z, Subtype.ext ?_⟩
  apply (cancel_mono S.incl).1
  change (z ≫ S.torusMap.hom.hom) ≫ S.incl = y ≫ S.incl
  rw [S.comp_torusMap_incl, ← hL, hzM, picardClass_mul S.he,
    (picardClass_eq_one_iff S.he S.hf (Scheme.Pic.map (pullback.snd p T.hom) M)).2 ⟨M, rfl⟩,
    mul_one]

/-- The torus map identifies the points of the torus with the points of the kernel of the
normalization map. -/
def torusKernelEquiv (T : Over (Spec (.of k))) :
    (T ⟶ S.torus.X) ≃*
      (T ⟶ (GroupScheme.kernel (CommGroupScheme.groupHom S.normalizationMap)).X) :=
  (MulEquiv.ofBijective (S.torusKernelHom T)
    ⟨S.torusKernelHom_injective T, S.torusKernelHom_surjective T⟩).trans
    (kernelPointsEquiv _ T).symm

theorem torusKernelEquiv_kernelι {T : Over (Spec (.of k))} (z : T ⟶ S.torus.X) :
    S.torusKernelEquiv T z ≫
        (GroupScheme.kernelι (CommGroupScheme.groupHom S.normalizationMap)).hom.hom =
      z ≫ S.torusMap.hom.hom :=
  congrArg Subtype.val ((kernelPointsEquiv _ T).apply_symm_apply _)

theorem torusKernelEquiv_naturality {T T' : Over (Spec (.of k))} (a : T' ⟶ T)
    (z : T ⟶ S.torus.X) :
    S.torusKernelEquiv T' (a ≫ z) = a ≫ S.torusKernelEquiv T z := by
  apply (cancel_mono
    (GroupScheme.kernelι (CommGroupScheme.groupHom S.normalizationMap)).hom.hom).1
  simp only [Category.assoc, S.torusKernelEquiv_kernelι]

/-- The torus is the kernel of the normalization map. -/
def torusIsoKernel :
    S.torus ≅ GroupScheme.kernel (CommGroupScheme.groupHom S.normalizationMap) :=
  isoOfPoints S.torusKernelEquiv S.torusKernelEquiv_naturality

/-- The torus is the kernel of the normalization map, as commutative group schemes. -/
def torusIso : splitTorus.commGroupScheme (Spec (.of k)) (ULift.{u} (Fin S.r)) ≅
    CommGroupScheme.kernel S.normalizationMap where
  hom := Additive.ofMul S.torusIsoKernel.hom
  inv := Additive.ofMul S.torusIsoKernel.inv
  hom_inv_id := congrArg Additive.ofMul S.torusIsoKernel.hom_inv_id
  inv_hom_id := congrArg Additive.ofMul S.torusIsoKernel.inv_hom_id

/-- The kernel of the normalization map is smooth, being a split torus. -/
theorem smooth_kernel :
    Smooth (GroupScheme.kernel (CommGroupScheme.groupHom S.normalizationMap)).X.hom :=
  smooth_of_over_iso ((Grp.forget _).mapIso S.torusIsoKernel.symm) (smooth_splitTorus _)

end Langlands.AbelianScheme.NodalPicardData
