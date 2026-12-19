import Langlands.GroupScheme.Reductive.SemisimpleCentralRigidity
import Langlands.GroupScheme.Descent.FppfCoverHomDescent
import Langlands.GroupScheme.LocalGroupIsoBaseChangeEquivalence
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.Reductive.RelativeCommutatorBaseChange

/-! # Fppf descent of lifts through central kernels -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.CentralLift

variable {S : Scheme.{u}} {C D G H : GroupScheme S}

/-- A homomorphism `e : G ⟶ H` lifts through `πC : C ⟶ G` and `πD : D ⟶ H` when some
homomorphism `ψ : C ⟶ D` satisfies `ψ ≫ πD = πC ≫ e`. -/
def HasLift (πC : C ⟶ G) (πD : D ⟶ H) (e : G ⟶ H) : Prop :=
  ∃ ψ : C ⟶ D, ψ ≫ πD = πC ≫ e

open LocalGroupIso

/-- The values on points of a homomorphism defined after base change to `U`, at a test
scheme with a chosen point of `U`. -/
def localValue {U : Over S} (a : (baseChange U.hom).obj C ⟶ (baseChange U.hom).obj D)
    {Z : Over S} (u : Z ⟶ U) : (Z ⟶ C.X) →* (Z ⟶ D.X) :=
  (coverPointsEquiv D u).toMonoidHom.comp
    (((yonedaGrp.map a).app (op (coverTest u))).hom.comp
      (coverPointsEquiv C u).symm.toMonoidHom)

theorem localValue_apply {U : Over S} (a : (baseChange U.hom).obj C ⟶ (baseChange U.hom).obj D)
    {Z : Over S} (u : Z ⟶ U) (x : Z ⟶ C.X) :
    localValue a u x = coverPointsEquiv D u ((coverPointsEquiv C u).symm x ≫ a.hom.hom) :=
  rfl

theorem localValue_naturality {U : Over S}
    (a : (baseChange U.hom).obj C ⟶ (baseChange U.hom).obj D)
    {Z Z' : Over S} (t : Z' ⟶ Z) (u : Z ⟶ U) (x : Z ⟶ C.X) :
    localValue a (t ≫ u) (t ≫ x) = t ≫ localValue a u x := by
  rw [localValue_apply, localValue_apply, coverPointsEquiv_symm_naturality, Category.assoc,
    coverPointsEquiv_naturality]

/-- A lift after base change gives a pointwise lift. -/
theorem localValue_comp {U : Over S} (πC : C ⟶ G) (πD : D ⟶ H) (e : G ⟶ H)
    (a : (baseChange U.hom).obj C ⟶ (baseChange U.hom).obj D)
    (ha : a ≫ (baseChange U.hom).map πD = (baseChange U.hom).map (πC ≫ e))
    {Z : Over S} (u : Z ⟶ U) (x : Z ⟶ C.X) :
    localValue a u x ≫ πD.hom.hom = x ≫ (πC ≫ e).hom.hom := by
  rw [localValue_apply, ← coverPointsEquiv_comp, Category.assoc]
  have h := congrArg (fun k => k.hom.hom) ha
  change a.hom.hom ≫ ((baseChange U.hom).map πD).hom.hom =
    ((baseChange U.hom).map (πC ≫ e)).hom.hom at h
  rw [h, coverPointsEquiv_comp, MulEquiv.apply_symm_apply]

/-- **Pointwise rigidity.** Two lifts, defined after base change to possibly different
schemes, have the same values at every point, provided every point of the source is
fppf-locally a product of commutators and the target covering map has central kernel. -/
theorem localValue_eq (πC : C ⟶ G) (πD : D ⟶ H) (e : G ⟶ H)
    (hC : ∀ (Z : Over S) (x : Z ⟶ C.X), RelativeDerived.LocallyCommutator x)
    (hq : IsCentral (kernelι πD)) {U₁ U₂ : Over S}
    (a₁ : (baseChange U₁.hom).obj C ⟶ (baseChange U₁.hom).obj D)
    (a₂ : (baseChange U₂.hom).obj C ⟶ (baseChange U₂.hom).obj D)
    (h₁ : a₁ ≫ (baseChange U₁.hom).map πD = (baseChange U₁.hom).map (πC ≫ e))
    (h₂ : a₂ ≫ (baseChange U₂.hom).map πD = (baseChange U₂.hom).map (πC ≫ e))
    {Z : Over S} (u₁ : Z ⟶ U₁) (u₂ : Z ⟶ U₂) (x : Z ⟶ C.X) :
    localValue a₁ u₁ x = localValue a₂ u₂ x := by
  obtain ⟨𝒰, h𝒰⟩ := hC Z x
  apply RelativeDerived.fppfCover_hom_ext 𝒰
  intro i
  let V : Over S := Over.mk (𝒰.f i ≫ Z.hom)
  let v : V ⟶ Z := Over.homMk (𝒰.f i) rfl
  change v ≫ localValue a₁ u₁ x = v ≫ localValue a₂ u₂ x
  rw [← localValue_naturality, ← localValue_naturality]
  let F := localValue a₁ (v ≫ u₁)
  let F' := localValue a₂ (v ≫ u₂)
  have hc (y : V ⟶ C.X) : F y * (F' y)⁻¹ ∈ Subgroup.center (V ⟶ D.X) := by
    have hk : (F y * (F' y)⁻¹) ≫ πD.hom.hom = 1 := by
      rw [MonObj.mul_comp, GrpObj.inv_comp]
      change localValue a₁ (v ≫ u₁) y ≫ πD.hom.hom *
        (localValue a₂ (v ≫ u₂) y ≫ πD.hom.hom)⁻¹ = 1
      rw [localValue_comp πC πD e a₁ h₁, localValue_comp πC πD e a₂ h₂, mul_inv_cancel]
    obtain ⟨z, hz⟩ := (mem_range_kernelι_iff πD _).mpr hk
    rw [← hz]
    exact Subgroup.mem_center_iff.mpr
      (fun c => (commute_of_mem_center (hq V z) c).eq.symm)
  exact SL2CentralExtension.eq_on_commutator_of_centralDifference F F' hc (v ≫ x) (h𝒰 i)

/-- The underlying morphism of the inverse point equivalence is the pullback point. -/
theorem coverPointsEquiv_symm_left {U : Over S} {Z : Over S} (u : Z ⟶ U) (x : Z ⟶ C.X)
    (y : Z.left ⟶ pullback C.X.hom U.hom) (h₁ : y ≫ pullback.fst C.X.hom U.hom = x.left)
    (h₂ : y ≫ pullback.snd C.X.hom U.hom = u.left) :
    ((coverPointsEquiv C u).symm x).left = y := by
  apply pullback.hom_ext
  · rw [h₁, ← coverPointsEquiv_left, MulEquiv.apply_symm_apply]
  · rw [h₂]
    exact Over.w ((coverPointsEquiv C u).symm x)

/-- **Fppf descent of lifts.** If every point of `C` is fppf-locally a product of
commutators and `πD` has central kernel, a lift of `e` exists as soon as one exists after
base change to each member of an fppf covering family. -/
theorem hasLift_of_cover (πC : C ⟶ G) (πD : D ⟶ H) (e : G ⟶ H)
    (hC : ∀ (Z : Over S) (x : Z ⟶ C.X), RelativeDerived.LocallyCommutator x)
    (hq : IsCentral (kernelι πD))
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S)
    (h : ∀ i, ∃ a : (baseChange (𝒰.f i)).obj C ⟶ (baseChange (𝒰.f i)).obj D,
      a ≫ (baseChange (𝒰.f i)).map πD = (baseChange (𝒰.f i)).map (πC ≫ e)) :
    HasLift πC πD e := by
  choose a ha using h
  have hcompat : Descent.FppfCoverHomDescent.Compatible 𝒰 a := by
    intro Z i j x y hxy
    let Z' : Over S := Over.mk ((x ≫ pullback.fst C.X.hom (𝒰.f i)) ≫ C.X.hom)
    let p : Z' ⟶ C.X := Over.homMk (x ≫ pullback.fst C.X.hom (𝒰.f i)) rfl
    let u₁ : Z' ⟶ Over.mk (𝒰.f i) := Over.homMk (x ≫ pullback.snd C.X.hom (𝒰.f i)) (by
      change (x ≫ pullback.snd C.X.hom (𝒰.f i)) ≫ 𝒰.f i =
        (x ≫ pullback.fst C.X.hom (𝒰.f i)) ≫ C.X.hom
      rw [Category.assoc, Category.assoc, pullback.condition])
    let u₂ : Z' ⟶ Over.mk (𝒰.f j) := Over.homMk (y ≫ pullback.snd C.X.hom (𝒰.f j)) (by
      change (y ≫ pullback.snd C.X.hom (𝒰.f j)) ≫ 𝒰.f j =
        (x ≫ pullback.fst C.X.hom (𝒰.f i)) ≫ C.X.hom
      rw [hxy, Category.assoc, Category.assoc, pullback.condition])
    have hv := congrArg (fun k => k.left)
      (localValue_eq πC πD e hC hq (U₁ := Over.mk (𝒰.f i)) (U₂ := Over.mk (𝒰.f j))
        (a i) (a j) (ha i) (ha j) u₁ u₂ p)
    simp only [localValue_apply, coverPointsEquiv_left, Over.comp_left] at hv
    rw [coverPointsEquiv_symm_left u₁ p x rfl rfl,
      coverPointsEquiv_symm_left u₂ p y hxy.symm rfl] at hv
    simp only [Category.assoc, Over.mk_hom] at hv
    exact hv
  refine ⟨Descent.FppfCoverHomDescent.hom 𝒰 a hcompat, ?_⟩
  apply Descent.FppfCoverHomDescent.groupHom_ext 𝒰
  intro i
  rw [Functor.map_comp, Functor.map_comp, Descent.FppfCoverHomDescent.baseChange_hom, ha i,
    Functor.map_comp]

/-- The covering family with a single member, an fppf surjection. -/
def singleCover {V : Scheme.{u}} (p : V ⟶ S) [Flat p] [Surjective p]
    [LocallyOfFinitePresentation p] :
    Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S :=
  Scheme.Cover.mkOfCovers PUnit (fun _ => V) (fun _ => p)
    (fun t => by
      obtain ⟨v, hv⟩ := (show Function.Surjective p from Scheme.Hom.surjective p) t
      exact ⟨PUnit.unit, v, hv⟩)
    (fun _ => ⟨inferInstance, inferInstance⟩)

/-- Descent of lifts along a single fppf surjection. -/
theorem hasLift_of_fppf (πC : C ⟶ G) (πD : D ⟶ H) (e : G ⟶ H)
    (hC : ∀ (Z : Over S) (x : Z ⟶ C.X), RelativeDerived.LocallyCommutator x)
    (hq : IsCentral (kernelι πD)) {V : Scheme.{u}} (p : V ⟶ S) [Flat p] [Surjective p]
    [LocallyOfFinitePresentation p]
    (h : ∃ a : (baseChange p).obj C ⟶ (baseChange p).obj D,
      a ≫ (baseChange p).map πD = (baseChange p).map (πC ≫ e)) :
    HasLift πC πD e :=
  hasLift_of_cover πC πD e hC hq (singleCover p) (fun _ => h)

/-- Lifts compose. -/
theorem HasLift.comp {E K : GroupScheme S} {πC : C ⟶ G} {πD : D ⟶ H} {πE : E ⟶ K}
    {e : G ⟶ H} {e' : H ⟶ K} (h : HasLift πC πD e) (h' : HasLift πD πE e') :
    HasLift πC πE (e ≫ e') := by
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨ψ', hψ'⟩ := h'
  exact ⟨ψ ≫ ψ', by rw [Category.assoc, hψ', ← Category.assoc, hψ, Category.assoc]⟩

/-- Fppf-local commutator points persist under base change. -/
theorem locallyCommutator_baseChange {S' : Scheme.{u}} (b : S' ⟶ S)
    (hC : ∀ (Z : Over S) (x : Z ⟶ C.X), RelativeDerived.LocallyCommutator x)
    (Z : Over S') (x : Z ⟶ ((baseChange b).obj C).X) : RelativeDerived.LocallyCommutator x :=
  (RelativeDerived.locallyCommutator_baseChange_iff b C Z x).mpr (hC _ _)

/-- **Lifting through an inner twist.** Suppose `πD` is a central isogeny, every point of
`C` is fppf-locally a product of commutators, and `πC ≫ φ = d ≫ πD ≫ inn(t)` for some
homomorphism `d : C ⟶ D` and some point `t` of `H` over the base. Then `φ` lifts: after the
fppf base change that lifts `t` to a point `t̃` of `D`, the map `d ≫ inn(t̃)` is a lift. -/
theorem hasLift_of_conj (πC : C ⟶ G) (πD : D ⟶ H) (φ : G ⟶ H)
    (hC : ∀ (Z : Over S) (x : Z ⟶ C.X), RelativeDerived.LocallyCommutator x)
    (hD : IsCentralIsogeny πD) (d : C ⟶ D) (t : Over.mk (𝟙 S) ⟶ H.X)
    (h : πC ≫ φ = d ≫ πD ≫ (H.innerIso t).hom) : HasLift πC πD φ := by
  have hiso := hD.isIsogeny
  have : Flat πD.hom.hom.left := hiso.2.1
  have : Surjective πD.hom.hom.left := hiso.2.2
  have : LocallyOfFinitePresentation πD.hom.hom.left := hD.locallyOfFinitePresentation
  let p : pullback t.left πD.hom.hom.left ⟶ S := pullback.fst t.left πD.hom.hom.left
  have : Flat p := MorphismProperty.pullback_fst _ _ inferInstance
  have : Surjective p := MorphismProperty.pullback_fst _ _ inferInstance
  have : LocallyOfFinitePresentation p := MorphismProperty.pullback_fst _ _ inferInstance
  apply hasLift_of_fppf πC πD φ hC hD.isCentral_kernelι p
  have hsec : pullback.snd t.left πD.hom.hom.left ≫ D.X.hom = 𝟙 _ ≫ p := by
    have hw : πD.hom.hom.left ≫ H.X.hom = D.X.hom := Over.w πD.hom.hom
    have ht : t.left ≫ H.X.hom = 𝟙 S := by simp
    rw [← hw, ← Category.assoc, ← pullback.condition, Category.assoc, ht]
    simp [p]
  let s : Over.mk (𝟙 (pullback t.left πD.hom.hom.left)) ⟶ ((baseChange p).obj D).X :=
    Over.homMk (pullback.lift (pullback.snd t.left πD.hom.hom.left) (𝟙 _) hsec)
      (by change _ ≫ pullback.snd D.X.hom p = _; exact pullback.lift_snd _ _ _)
  have hs : s ≫ ((baseChange p).map πD).hom.hom = baseChangeBasePoint p H t := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · rw [baseChangeBasePoint_fst]
      change (pullback.lift (pullback.snd t.left πD.hom.hom.left) (𝟙 _) hsec ≫
          ((baseChange p).map πD).hom.hom.left) ≫ pullback.fst H.X.hom p = p ≫ t.left
      rw [Category.assoc]
      erw [pullback.lift_fst]
      rw [← Category.assoc, pullback.lift_fst]
      exact pullback.condition.symm
    · have h₁ := Over.w (s ≫ ((baseChange p).map πD).hom.hom)
      have h₂ := Over.w (baseChangeBasePoint p H t)
      change (s ≫ ((baseChange p).map πD).hom.hom).left ≫ pullback.snd H.X.hom p = 𝟙 _ at h₁
      change (baseChangeBasePoint p H t).left ≫ pullback.snd H.X.hom p = 𝟙 _ at h₂
      exact h₁.trans h₂.symm
  refine ⟨(baseChange p).map d ≫ (((baseChange p).obj D).innerIso s).hom, ?_⟩
  rw [Category.assoc, innerIso_hom_comp, hs, ← baseChange_innerIso_hom, ← Functor.map_comp,
    ← Functor.map_comp, ← h]

/-- Values of a base-changed homomorphism are its values on the original group. -/
theorem localValue_baseChange_map {U : Over S} (q : C ⟶ D) {Z : Over S} (u : Z ⟶ U)
    (x : Z ⟶ C.X) : localValue ((baseChange U.hom).map q) u x = x ≫ q.hom.hom := by
  rw [localValue_apply, coverPointsEquiv_comp, MulEquiv.apply_symm_apply]

/-- Values of a composite are composites of values. -/
theorem localValue_comp_hom {E : GroupScheme S} {U : Over S}
    (a : (baseChange U.hom).obj C ⟶ (baseChange U.hom).obj D)
    (b : (baseChange U.hom).obj D ⟶ (baseChange U.hom).obj E) {Z : Over S} (u : Z ⟶ U)
    (x : Z ⟶ C.X) : localValue (a ≫ b) u x = localValue b u (localValue a u x) := by
  rw [localValue_apply, localValue_apply, localValue_apply, MulEquiv.symm_apply_apply]
  rfl

/-- Homomorphisms defined after base change to `U` are determined by their values at the
points of the original group. -/
theorem baseChange_hom_ext {U : Over S}
    {a b : (baseChange U.hom).obj C ⟶ (baseChange U.hom).obj D}
    (h : ∀ (Z : Over S) (u : Z ⟶ U) (x : Z ⟶ C.X), localValue a u x = localValue b u x) :
    a = b := by
  apply hom_ext_points
  intro W y
  let Z : Over S := Over.mk (W.hom ≫ U.hom)
  let u : Z ⟶ U := Over.homMk W.hom rfl
  have hu := h Z u (coverPointsEquiv C u y)
  rw [localValue_apply, localValue_apply, MulEquiv.symm_apply_apply] at hu
  exact (coverPointsEquiv D u).injective hu

/-- Values of conjugation by a base point after base change, when the base point comes from
a point `s` of the original group. -/
theorem localValue_innerIso {U : Over S}
    (s' : Over.mk (𝟙 U.left) ⟶ ((baseChange U.hom).obj D).X) (s : U ⟶ D.X)
    (hs : s'.left ≫ pullback.fst D.X.hom U.hom = s.left) {Z : Over S} (u : Z ⟶ U)
    (y : Z ⟶ D.X) :
    localValue (((baseChange U.hom).obj D).innerIso s').hom u y = (u ≫ s) * y * (u ≫ s)⁻¹ := by
  have hc : coverPointsEquiv D u
      (((baseChange U.hom).obj D).constantPoint s' (coverTest u)) = u ≫ s := by
    apply Over.OverMorphism.ext
    rw [coverPointsEquiv_left]
    simp only [GroupScheme.constantPoint, Over.comp_left, Over.homMk_left, Category.assoc, hs]
    rfl
  rw [localValue_apply, comp_innerIso_hom, map_mul, map_mul, map_inv,
    MulEquiv.apply_symm_apply, hc]

/-- **Lifting through local conjugations.** Suppose every point of `C` is fppf-locally a
product of commutators, `πD` is a central isogeny and `d : C ⟶ D` is a homomorphism. Suppose
that on each member `U_k` of an fppf covering family there is a point `t_k` of `H` such that
`πC ≫ φ` is `d ≫ πD` followed by conjugation by `t_k`, on all points over `U_k`. Then `φ`
lifts through `πC` and `πD`. -/
theorem hasLift_of_cover_conj (πC : C ⟶ G) (πD : D ⟶ H) (φ : G ⟶ H)
    (hC : ∀ (Z : Over S) (x : Z ⟶ C.X), RelativeDerived.LocallyCommutator x)
    (hD : IsCentralIsogeny πD) (d : C ⟶ D)
    (𝒰 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S)
    (h : ∀ k, ∃ t : Over.mk (𝒰.f k) ⟶ H.X, ∀ (Z : Over S) (a : Z ⟶ Over.mk (𝒰.f k))
      (x : Z ⟶ C.X), x ≫ (πC ≫ φ).hom.hom = (a ≫ t) * (x ≫ (d ≫ πD).hom.hom) * (a ≫ t)⁻¹) :
    HasLift πC πD φ := by
  choose t ht using h
  have hiso := hD.isIsogeny
  have : Flat πD.hom.hom.left := hiso.2.1
  have : Surjective πD.hom.hom.left := hiso.2.2
  have : LocallyOfFinitePresentation πD.hom.hom.left := hD.locallyOfFinitePresentation
  have (k : 𝒰.I₀) : Flat (𝒰.f k) := (𝒰.map_prop k).1
  have (k : 𝒰.I₀) : LocallyOfFinitePresentation (𝒰.f k) := (𝒰.map_prop k).2
  let V (k : 𝒰.I₀) := pullback (t k).left πD.hom.hom.left
  have hsurj (k : 𝒰.I₀) : Surjective (pullback.fst (t k).left πD.hom.hom.left) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  let 𝒱 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S :=
    Scheme.Cover.mkOfCovers 𝒰.I₀ V (fun k => pullback.fst (t k).left πD.hom.hom.left ≫ 𝒰.f k)
      (fun x => by
        obtain ⟨k, y, rfl⟩ := 𝒰.exists_eq x
        obtain ⟨v, rfl⟩ := (pullback.fst (t k).left πD.hom.hom.left).surjective y
        exact ⟨k, v, rfl⟩)
      (fun k => by
        have : Flat (pullback.fst (t k).left πD.hom.hom.left) :=
          MorphismProperty.pullback_fst _ _ inferInstance
        have : LocallyOfFinitePresentation (pullback.fst (t k).left πD.hom.hom.left) :=
          MorphismProperty.pullback_fst _ _ inferInstance
        exact ⟨inferInstance, inferInstance⟩)
  apply hasLift_of_cover πC πD φ hC hD.isCentral_kernelι 𝒱
  intro k
  let U : Over S := Over.mk (pullback.fst (t k).left πD.hom.hom.left ≫ 𝒰.f k)
  have hw : pullback.snd (t k).left πD.hom.hom.left ≫ D.X.hom = U.hom := by
    have hπ : πD.hom.hom.left ≫ H.X.hom = D.X.hom := Over.w πD.hom.hom
    have ht' : (t k).left ≫ H.X.hom = 𝒰.f k := Over.w (t k)
    rw [← hπ, ← Category.assoc, ← pullback.condition, Category.assoc, ht']
    rfl
  let s : U ⟶ D.X := Over.homMk (pullback.snd (t k).left πD.hom.hom.left) hw
  let v : U ⟶ Over.mk (𝒰.f k) := Over.homMk (pullback.fst (t k).left πD.hom.hom.left) rfl
  have hs : s ≫ πD.hom.hom = v ≫ t k := by
    apply Over.OverMorphism.ext
    exact pullback.condition.symm
  have hsec : s.left ≫ D.X.hom = 𝟙 U.left ≫ U.hom := by
    rw [Category.id_comp]
    exact hw
  let s' : Over.mk (𝟙 U.left) ⟶ ((baseChange U.hom).obj D).X :=
    Over.homMk (pullback.lift s.left (𝟙 _) hsec)
      (by change _ ≫ pullback.snd D.X.hom U.hom = _; exact pullback.lift_snd _ _ _)
  have hs' : s'.left ≫ pullback.fst D.X.hom U.hom = s.left := pullback.lift_fst _ _ _
  refine ⟨(baseChange U.hom).map d ≫ (((baseChange U.hom).obj D).innerIso s').hom, ?_⟩
  change _ ≫ (baseChange U.hom).map πD = (baseChange U.hom).map (πC ≫ φ)
  apply baseChange_hom_ext
  intro Z u x
  rw [localValue_comp_hom, localValue_comp_hom, localValue_baseChange_map,
    localValue_innerIso s' s hs', localValue_baseChange_map, localValue_baseChange_map,
    ht k Z (u ≫ v) x, MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
    hs, ← Category.assoc]
  rfl

end Langlands.GroupScheme.CentralLift
