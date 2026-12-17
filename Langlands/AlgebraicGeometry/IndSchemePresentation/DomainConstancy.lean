import Langlands.AlgebraicGeometry.IndSchemePresentation.Dimension
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Constant families on integral tests and the topology of an ind-scheme -/

noncomputable section
set_option autoImplicit false

universe u v

open AlgebraicGeometry CategoryTheory Opposite

namespace Langlands.IndSchemePresentation

variable {K : Type u} [Field K] {F : CommAlgCat.{u} K ⥤ Type v}

/-- The unique map from the coefficient field as a coefficient algebra. -/
def fromGround (A : CommAlgCat.{u} K) : CommAlgCat.of K K ⟶ A :=
  CommAlgCat.ofHom (Algebra.ofId K A)

@[simp]
theorem fromGround_comp {A B : CommAlgCat.{u} K} (f : A ⟶ B) :
    fromGround A ≫ f = fromGround B := by
  ext

/-- On each integral affine test every family is defined over the ground field. -/
def ConstantOnDomains (F : CommAlgCat.{u} K ⥤ Type v) : Prop :=
  ∀ (A : CommAlgCat.{u} K) [IsDomain A], Function.Surjective (F.map (fromGround A))

variable (P : IndSchemePresentation (k := CommRingCat.of K) F)

open CategoryTheory.Limits

private theorem spec_appTop_injective {R S : CommRingCat.{u}} (i : R ⟶ S)
    (hi : Function.Injective i) : Function.Injective (Spec.map i).appTop := by
  suffices Function.Injective ((Spec.map i).appTop ≫ (Scheme.ΓSpecIso S).hom) from
    fun _ _ h => this (congrArg (Scheme.ΓSpecIso S).hom h)
  rw [Scheme.ΓSpecIso_naturality]
  exact hi.comp (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso R).hom).1

/-- A section over a point is a closed immersion. Its inverse image under a family
is the whole affine test if the family restricts to this section along an injection. -/
private theorem eq_section {Y S : Scheme.{u}} [Subsingleton S] (q : Y ⟶ S)
    (s : S ⟶ Y) (hs : s ≫ q = 𝟙 _) {R T : CommRingCat.{u}}
    (i : R ⟶ T) (hi : Function.Injective i) (x : Spec R ⟶ Y)
    (h : Spec.map i ≫ x = (Spec.map i ≫ x ≫ q) ≫ s) : x = (x ≫ q) ≫ s := by
  have := isClosedImmersion_of_comp_eq_id q s hs
  let j := pullback.fst x s
  let l := pullback.snd x s
  let a := pullback.lift (Spec.map i) (Spec.map i ≫ x ≫ q) h
  have haj : a ≫ j = Spec.map i := pullback.lift_fst ..
  have hj : Function.Injective j.appTop := by
    have ha := spec_appTop_injective i hi
    rw [← haj, Scheme.Hom.comp_appTop] at ha
    exact fun _ _ e => ha (congrArg a.appTop e)
  have : IsIso j := IsClosedImmersion.isIso_of_injective_of_isAffine hj
  have hjl : j ≫ x = l ≫ s := pullback.condition
  apply (cancel_epi j).mp
  rw [← Category.assoc, ← Category.assoc, hjl, Category.assoc l s q, hs, Category.comp_id]

private theorem points_mono {A : CommAlgCat.{u} K} {n m : ℕ} (h : n ≤ m) :
    Set.range (P.points n A) ⊆ Set.range (P.points m A) := by
  induction h with
  | refl => exact Set.Subset.rfl
  | @step j _ ih =>
    intro x hx
    obtain ⟨a, rfl⟩ := ih hx
    exact ⟨a ≫ P.step j, P.compatible j A a⟩

include P in
theorem eq_fromGround_of_injective {A B : CommAlgCat.{u} K} (i : A ⟶ B)
    (hi : Function.Injective i) (x : F.obj A) (y : F.obj (CommAlgCat.of K K))
    (h : F.map i x = F.map (fromGround B) y) :
    x = F.map (fromGround A) y := by
  obtain ⟨n, hn⟩ := P.exhaustive A x
  obtain ⟨m, hm⟩ := P.exhaustive _ y
  obtain ⟨a, rfl⟩ := P.points_mono (le_max_left n m) hn
  obtain ⟨b, rfl⟩ := P.points_mono (le_max_right n m) hm
  rw [P.natural, P.natural] at h
  rw [P.natural]
  apply congrArg (P.points _ A)
  apply Over.OverMorphism.ext
  have hs : b.left ≫ (P.X (max n m)).hom = 𝟙 (Spec (CommRingCat.of K)) := by
    rw [Over.w, algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  have hab := congrArg Over.Hom.left (P.injective _ _ h)
  rw [Over.comp_left, Over.comp_left] at hab
  rw [Over.comp_left]
  have hb : ((algSpec _).map i.op).left ≫ a.left =
      (((algSpec _).map i.op).left ≫ a.left ≫ (P.X (max n m)).hom) ≫ b.left := by
    rw [Over.w a, Over.w]
    exact hab
  refine Eq.trans (eq_section (S := Spec (CommRingCat.of K)) (P.X (max n m)).hom
    b.left hs (CommRingCat.ofHom i.hom.toRingHom) hi a.left hb) ?_
  exact congrArg (· ≫ b.left) (Over.w a)

include P in
/-- Base change to algebraically closed extensions detects constancy on domains. -/
theorem constantOnDomains_of_fields
    (hc : ∀ (L : Type u) [Field L] [Algebra K L] [IsAlgClosed L],
      Function.Surjective (F.map (fromGround (CommAlgCat.of K L)))) :
    ConstantOnDomains F := by
  intro A _ x
  let L := AlgebraicClosure (FractionRing A)
  let j := (algebraMap (FractionRing A) L).comp (algebraMap A (FractionRing A))
  let := (j.comp (algebraMap K A)).toAlgebra
  let i : A ⟶ CommAlgCat.of K L := CommAlgCat.ofHom
    ({ j with commutes' := fun _ => rfl } : A →ₐ[K] L)
  have hi : Function.Injective i :=
    (algebraMap (FractionRing A) L).injective.comp (IsFractionRing.injective A (FractionRing A))
  obtain ⟨y, hy⟩ := hc L (F.map i x)
  exact ⟨y, (P.eq_fromGround_of_injective i hi x y hy.symm).symm⟩

theorem ConstantOnDomains.dim_le_zero (hc : ConstantOnDomains F) : P.dim ≤ 0 := by
  rw [dim_le_iff]
  intro A _ x hx
  obtain ⟨y, rfl⟩ := hc A x
  have h (B : CommAlgCat.{u} K) (f g : A ⟶ B) : f = g := by
    apply hx B
    change F.map f (F.map (fromGround A) y) = F.map g (F.map (fromGround A) y)
    have hfg := congrArg F.map (show fromGround A ≫ f = fromGround A ≫ g by simp)
    rw [F.map_comp, F.map_comp] at hfg
    exact ConcreteCategory.congr_hom hfg y
  let Y := (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))
  let T := (algSpec (CommRingCat.of K)).rightOp ⋙ yoneda.obj Y
  let Q : IndSchemePresentation (k := CommRingCat.of K) T :=
    ofScheme Y (fun _ => Equiv.refl _) (fun _ _ => rfl)
  have ht : IsMonicFamily (F := T) ((algSpec _).map (fromGround A).op) :=
    fun B f g _ => h B f g
  refine (ht.ringKrullDim_le Q).trans ?_
  dsimp only [Q]
  erw [dim_ofScheme]
  exact topologicalKrullDim_zero_of_discreteTopology (PrimeSpectrum K)

/-- In a finite-type presentation over an algebraically closed field, constancy
on integral tests implies that the stages have finitely many geometric points. -/
theorem ConstantOnDomains.finite_stagePoints [IsAlgClosed K] (hc : ConstantOnDomains F)
    (hP : P.FiniteType) (n : ℕ) : Finite (P.StagePoints n) := by
  have hdim : topologicalKrullDim (P.X n).left ≤ 0 :=
    (le_iSup (fun m => topologicalKrullDim (P.X m).left) n).trans (hc.dim_le_zero P)
  obtain ⟨hft, hqc⟩ := hP n
  have : IsLocallyNoetherian (P.X n).left := LocallyOfFiniteType.isLocallyNoetherian (P.X n).hom
  have : IsLocallyArtinian (P.X n).left := IsLocallyArtinian.of_topologicalKrullDim_le_zero hdim
  have : CompactSpace (P.X n).left := QuasiCompact.compactSpace_of_compactSpace (P.X n).hom
  have : Finite (P.X n).left := finite_of_compact_of_discrete
  apply Finite.of_injective (P.stageValue n)
  intro x y h
  have hK : ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K))).hom =
      𝟙 (Spec (CommRingCat.of K)) := by
    rw [algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  apply Over.OverMorphism.ext
  exact ext_of_apply_closedPoint_eq (P.X n).hom ((Over.w x).trans hK) ((Over.w y).trans hK) h

end Langlands.IndSchemePresentation
