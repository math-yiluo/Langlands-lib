import Langlands.Ngo.Hitchin.FirstJetStatement
import Langlands.Ngo.Hitchin.LinearDiscTrivializationProof
import Langlands.AlgebraicGeometry.Modules.CechResolution.QuasicoherentBaseChange
import Langlands.AlgebraicGeometry.Modules.FieldGlobalFunctions
import Langlands.AlgebraicGeometry.Modules.FinitePresentation
import Langlands.AlgebraicGeometry.Picard.TensorRankOneProof
import Langlands.AlgebraicGeometry.Picard.LineHom.AffineExtension

/-! # Coordinates on families of sections over a field -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.Scheme.Modules Langlands.AlgebraicGeometry.Modules
open Langlands.AlgebraicGeometry.Modules.DerivedSections
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open scoped ChangeOfRings TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Ngo.Hitchin.SectionCoordinates

variable {k : Type u} [Field k] {X Y T : Scheme.{u}}
  {J : Type u} [Fintype J] (f : X ⟶ Spec (CommRingCat.of k)) (M : X.Modules)

/-- Top-open pullback with codomain written using the top open. -/
abbrev pullTop (g : Y ⟶ X) (s : Γ(M, ⊤)) : Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
  sectionPullback g M ⊤ s

/-- Linear combinations using functions on the test scheme as coefficients. -/
def combination (b : J → Γ(M, ⊤)) (g : Y ⟶ X) (p : Y ⟶ T) (v : J → Γ(T, ⊤)) :
    Γ((Scheme.Modules.pullback g).obj M, ⊤) :=
  ∑ i, p.appTop (v i) • pullTop M g (b i)

lemma finite_sections [IsProper f] [M.IsQuasicoherent] (h : HasFiniteAffineSections M) :
    Module.Finite k ((relativeGlobalSections f).obj M) := by
  have hf := properCoherentCohomologyFinite k X f inferInstance M inferInstance h
  let := hf.1 0
  exact Module.Finite.equiv ((relativeCohomologyZeroIso f).app M).toLinearEquiv

lemma coherent_twist {r : ℕ} (h : IsLocallyFreeOfRank M r) (D : LineBundle X) (w : ℕ) :
    (tensorObj M (tensorPow D.obj w)).IsQuasicoherent ∧
      HasFiniteAffineSections (tensorObj M (tensorPow D.obj w)) := by
  have := h.isLocallyFree
  have := h.isFiniteType
  have hD := tensorPow_isLocallyFreeRankOne X D w
  exact ⟨QuasicoherentLocal.isQuasicoherent_tensor_lineBundle _ _ hD,
    (hasFiniteAffineSections_of_isFiniteType M).tensor_lineBundle hD⟩

section BaseChange

variable [IsProper f] [M.IsQuasicoherent]
  (b : Module.Basis J k ((relativeGlobalSections f).obj M))

lemma combination_spec {R : CommRingCat.{u}} (φ : CommRingCat.of k ⟶ R)
    (g : Y ⟶ X) (p : Y ⟶ Spec R) (h : IsPullback g p f (Spec.map φ)) :
    Function.Bijective (fun v : J → R =>
      combination M b g p (fun i => (Scheme.ΓSpecIso R).inv (v i))) := by
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : IsAffineHom g := MorphismProperty.of_isPullback (P := @IsAffineHom) h.flip inferInstance
  have hc := CechResolution.isIso_scalarBaseChangeMap_quasicoherent g φ f p h.w M h
    (RingHom.Flat.of_isField (Field.toIsField k) φ.hom) 0
  rw [scalarBaseChangeMap_zero] at hc
  have : IsIso (scalarSectionsBaseChangeMap φ f p g h.w M) := by
    simpa only [isIso_comp_left_iff, isIso_comp_right_iff] using hc
  let : Algebra k R := φ.hom.toAlgebra
  let b' : Module.Basis J R ((relativeGlobalSections p).obj ((Scheme.Modules.pullback g).obj M)) :=
    (b.baseChange R).map (asIso (scalarSectionsBaseChangeMap φ f p g h.w M)).toLinearEquiv
  have hb (i : J) : b' i = pullTop M g (b i) := by
    unfold b'
    rw [Module.Basis.map_apply, Module.Basis.baseChange_apply]
    exact scalarSectionsBaseChangeMap_one_tmul φ f p g h.w M (b i)
  have he : (fun v : J → R => combination M b g p
      (fun i => (Scheme.ΓSpecIso R).inv (v i))) = b'.equivFun.symm := by
    funext v
    rw [Module.Basis.equivFun_symm_apply]
    unfold combination
    apply Finset.sum_congr rfl
    intro i _
    rw [hb]
    rfl
  rw [he]
  exact b'.equivFun.symm.bijective

/-- On an affine test the pulled basis gives unique coefficients. -/
lemma combination_bijective [IsAffine T] {t : T ⟶ Spec (CommRingCat.of k)}
    (g : Y ⟶ X) (p : Y ⟶ T) (h : IsPullback g p f t) :
    Function.Bijective (combination M b g p) := by
  let φ := Spec.preimage (T.isoSpec.inv ≫ t)
  have hs : IsPullback t T.isoSpec.hom (𝟙 _) (Spec.map φ) :=
    IsPullback.of_vert_isIso ⟨by simp [φ]⟩
  have h' := h.paste_vert hs
  rw [Category.comp_id] at h'
  have hc := combination_spec f M b φ g _ h'
  have he (x : Γ(T, ⊤)) : (p ≫ T.isoSpec.hom).appTop ((Scheme.ΓSpecIso Γ(T, ⊤)).inv x) =
      p.appTop x := by
    rw [Scheme.Hom.comp_appTop]
    change p.appTop (T.toSpecΓ.appTop _) = _
    rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id_apply]
  simp only [combination, he] at hc
  exact hc

end BaseChange

/-- Test for an isomorphism on the affine part of the slice. -/
lemma isIso_of_affine {B : Scheme.{u}} {P Q : Over B} (u : P ⟶ Q)
    (h : ∀ S : Over B, IsAffine S.left → Function.Bijective (fun a : S ⟶ P => a ≫ u)) :
    IsIso u := by
  have : IsIso ((schemeYoneda B).map u) := by
    apply LineHom.isIso_of_bijective_affine ((schemeSheaf B).obj P).property
      ((schemeSheaf B).obj Q).property
    intro S hS
    exact Equiv.ulift.symm.bijective.comp ((h S hS).comp Equiv.ulift.bijective)
  exact isIso_of_reflects_iso u (schemeYoneda B)

/-- Bases for a linear surjection in which the first block is killed and
    the second block is carried to the target basis. -/
structure Adapted {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (e : V →ₗ[k] W) where
  K : Type u
  J : Type u
  [finK : Fintype K]
  [finJ : Fintype J]
  src : Module.Basis (K ⊕ J) k V
  tgt : Module.Basis J k W
  kill : ∀ i, e (src (.inl i)) = 0
  lift : ∀ i, e (src (.inr i)) = tgt i

attribute [local instance] Adapted.finK Adapted.finJ

lemma adapted {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    [Module.Finite k V] (e : V →ₗ[k] W) (he : Function.Surjective e) : Nonempty (Adapted e) := by
  classical
  obtain ⟨s, hs⟩ := e.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr he)
  have h (w : W) : e (s w) = w := LinearMap.congr_fun hs w
  let d : (LinearMap.ker e × W) ≃ₗ[k] V :=
    { toLinearMap := (LinearMap.ker e).subtype.coprod s
      invFun := fun v => (⟨v - s (e v), by simp [LinearMap.mem_ker, h]⟩, e v)
      left_inv := by
        rintro ⟨⟨v, hv⟩, w⟩
        change e v = 0 at hv
        simp [hv, h]
      right_inv := by intro v; simp }
  have : Module.Finite k W := Module.Finite.of_surjective e he
  let b₁ := Module.Free.chooseBasis k (LinearMap.ker e)
  let b₂ := Module.Free.chooseBasis k W
  refine ⟨⟨_, _, (b₁.prod b₂).map d, b₂, ?_, ?_⟩⟩
  · intro i
    rw [Module.Basis.map_apply]
    change e ((b₁.prod b₂ (.inl i)).1.val + s (b₁.prod b₂ (.inl i)).2) = 0
    rw [map_add, h, Module.Basis.prod_apply_inl_snd, add_zero]
    exact (b₁.prod b₂ (.inl i)).1.property
  · intro i
    rw [Module.Basis.map_apply]
    change e ((b₁.prod b₂ (.inr i)).1.val + s (b₁.prod b₂ (.inr i)).2) = _
    rw [map_add, h, Module.Basis.prod_apply_inr_snd]
    exact (congrArg (· + b₂ i) (show e (b₁.prod b₂ (.inr i)).1.val = 0 from
      (b₁.prod b₂ (.inr i)).1.property)).trans (zero_add _)


lemma map_pullTop {U V : Over X} (g : U ⟶ V) (s : Γ(M, ⊤)) :
    LinearDisc.mapLinear M g (pullTop M V.hom s) = pullTop M U.hom s := by
  have h {a b : U.left ⟶ X} (e : a = b) :
      ((Scheme.Modules.pullbackCongr e).hom.app M).app ⊤ (pullTop M a s) = pullTop M b s := by
    subst e
    rfl
  refine Eq.trans (LinearDisc.map_eq M g _) ?_
  refine Eq.trans ?_ (h g.w)
  exact congrArg (fun z => ((Scheme.Modules.pullbackCongr g.w).hom.app M).app ⊤ z)
    (sectionPullback_comp g.left V.hom M ⊤ s)

lemma combination_natural {U V : Over X} (g : U ⟶ V) {T' : Scheme.{u}}
    (p : V.left ⟶ T) (p' : U.left ⟶ T') (a : T' ⟶ T) (w : g.left ≫ p = p' ≫ a)
    (c : J → Γ(M, ⊤)) (v : J → Γ(T, ⊤)) :
    PulledSection.map M g (combination M c V.hom p v) =
      combination M c U.hom p' (fun i => a.appTop (v i)) := by
  change LinearDisc.mapLinear M g _ = _
  unfold combination
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.map_smulₛₗ, map_pullTop]
  have h := congrArg (fun f => f.appTop (v i)) w
  exact congrArg (· • pullTop M U.hom (c i)) h

/-- Restriction to a rational point, as a linear map over the ground field. -/
def restrict (x : Spec (CommRingCat.of k) ⟶ X) (hx : x ≫ f = 𝟙 _) :
    (relativeGlobalSections f).obj M →ₗ[k]
      (relativeGlobalSections (𝟙 (Spec (CommRingCat.of k)))).obj ((Scheme.Modules.pullback x).obj M) :=
  (sectionsBaseChangeMap (𝟙 _) f (𝟙 _) x (by simp [hx]) M).hom

lemma pullTop_id_surjective : Function.Surjective (pullTop M (𝟙 X)) := by
  intro s
  refine ⟨((Scheme.Modules.pullbackId X).hom.app M).app ⊤ s, ?_⟩
  apply (ConcreteCategory.bijective_of_isIso
    ((globalSections X).map ((Scheme.Modules.pullbackId X).hom.app M))).injective
  exact sectionPullback_id M ⊤ _


section Fibre

variable (x : Spec (CommRingCat.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
  (d : Adapted (restrict f M x hx)) (t : T ⟶ Spec (CommRingCat.of k))

/-- The coordinates at the mark use the lifts of the target basis. -/
def fibreCombination (v : d.J → Γ(T, ⊤)) : Γ((Scheme.Modules.pullback (t ≫ x)).obj M, ⊤) :=
  combination M (fun j => d.src (.inr j)) (t ≫ x) (𝟙 T) v

lemma fibreCombination_bijective [IsAffine T] [M.IsQuasicoherent] :
    Function.Bijective (fibreCombination f M x hx d t) := by
  have h : IsPullback t (𝟙 _) (𝟙 _) t := IsPullback.of_vert_isIso ⟨by simp⟩
  let N := (Scheme.Modules.pullback x).obj M
  have hb := combination_bijective (𝟙 _) N d.tgt t (𝟙 T) h
  let c := (globalSections T).map ((Scheme.Modules.pullbackComp t x).hom.app M)
  have hc := (ConcreteCategory.bijective_of_isIso c).comp hb
  have he : fibreCombination f M x hx d t = c ∘ combination N d.tgt t (𝟙 T) := by
    funext v
    rw [Function.comp_apply]
    unfold fibreCombination combination
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, ← d.lift i]
    exact congrArg (fun z : Γ((Scheme.Modules.pullback (t ≫ x)).obj M, ⊤) => (𝟙 T : T ⟶ T).appTop (v i) • z) (sectionPullback_comp t x M ⊤ (d.src (.inr i))).symm
  rw [he]
  exact hc

lemma combination_at_mark (v : d.K ⊕ d.J → Γ(T, ⊤)) :
    combination M d.src (t ≫ x) (𝟙 T) v =
      fibreCombination f M x hx d t (fun j => v (.inr j)) := by
  have h (i : d.K) : pullTop M (t ≫ x) (d.src (.inl i)) = 0 := by
    let N := (Scheme.Modules.pullback x).obj M
    let c := (globalSections T).map ((Scheme.Modules.pullbackComp t x).hom.app M)
    have h' : pullTop M x (d.src (.inl i)) = 0 := d.kill i
    refine (sectionPullback_comp t x M ⊤ (d.src (.inl i))).symm.trans ?_
    change c (pullTop N t (pullTop M x (d.src (.inl i)))) = 0
    rw [h', show pullTop N t 0 = 0 from map_zero (sectionPullback t N ⊤), map_zero]
  unfold fibreCombination combination
  rw [Fintype.sum_sum_type]
  simp only [h, smul_zero, Finset.sum_const_zero, zero_add]

end Fibre

section Interpolation

variable {I : Type u} {E : I → X.Modules} {C : Over X} (L : LinearStructure C E)

include L in
lemma restrict_surjective (x : Spec (CommRingCat.of k) ⟶ X) (hx : x ≫ f = 𝟙 _)
    (h : ∀ y : Over.mk x ⟶ C, ∃ s : Over.mk (𝟙 X) ⟶ C, Over.homMk x (by simp) ≫ s = y)
    (i : I) : Function.Surjective (restrict f (E i) x hx) := by
  classical
  intro w
  let v : ∀ j, PulledSection (E j) (Over.mk x) := Pi.single i w
  obtain ⟨s, hs⟩ := h ((L.equiv _).symm v)
  let g : Over.mk x ⟶ Over.mk (𝟙 X) := Over.homMk x (by simp)
  obtain ⟨a, ha⟩ := pullTop_id_surjective (E i) (L.equiv _ s i)
  refine ⟨a, ?_⟩
  calc
    restrict f (E i) x hx a = pullTop (E i) (Over.mk x).hom a := rfl
    _ = PulledSection.map (E i) g (pullTop (E i) (𝟙 X) a) := (map_pullTop (E i) g a).symm
    _ = w := by
      rw [ha, ← L.natural, show g ≫ s = _ from hs, Equiv.apply_symm_apply]
      exact Pi.single_eq_same _ _

end Interpolation


section Charts

variable {B : Scheme.{u}} {I : Type u} (K J : I → Type u)

/-- The target affine space, with a block for each summand. -/
abbrev target (B : Scheme.{u}) := Over.mk (𝔸(Σ i, J i; B) ↘ B)

/-- Adjoin the kernel coordinates over the target space. -/
abbrev source (B : Scheme.{u}) : Over B :=
  Over.mk ((𝔸(Σ i, K i; (target J B).left) ↘ (target J B).left) ≫ (target J B).hom)

def forgetKernel : source K J B ⟶ target J B :=
  Over.homMk (𝔸(Σ i, K i; (target J B).left) ↘ (target J B).left) rfl

def targetCoords (S : Over B) : (S ⟶ target J B) ≃ (∀ i, J i → Γ(S.left, ⊤)) :=
  (LinearDisc.affineEquiv S).trans (Equiv.piCurry (fun i (_ : J i) => Γ(S.left, ⊤)))

def sourceCoords (S : Over B) : (S ⟶ source K J B) ≃ (∀ i, K i ⊕ J i → Γ(S.left, ⊤)) where
  toFun a i := Sum.elim (fun k => a.left.appTop (AffineSpace.coord (target J B).left ⟨i,k⟩))
    (targetCoords J S (a ≫ forgetKernel K J) i)
  invFun v :=
    let b := (targetCoords J S).symm (fun i j => v i (.inr j))
    Over.homMk (AffineSpace.homOfVector b.left (fun k : Σ i, K i => v k.1 (.inl k.2))) (by
      exact (AffineSpace.homOfVector_over_assoc _ _ _).trans b.w)
  left_inv a := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · simp only [Over.homMk_left, AffineSpace.homOfVector_over]
      exact congrArg (fun b => b.left) ((targetCoords J S).symm_apply_apply (a ≫ forgetKernel K J))
    · rintro ⟨i, k⟩
      simp only [Over.homMk_left, AffineSpace.homOfVector_appTop_coord, Sum.elim_inl]
      rfl
  right_inv v := by
    let b := (targetCoords J S).symm (fun i j => v i (.inr j))
    let a : S ⟶ source K J B :=
      Over.homMk (AffineSpace.homOfVector b.left (fun k : Σ i, K i => v k.1 (.inl k.2))) (by
        exact (AffineSpace.homOfVector_over_assoc _ _ _).trans b.w)
    have h : a ≫ forgetKernel K J = b := by
      apply Over.OverMorphism.ext
      exact AffineSpace.homOfVector_over _ _
    funext i l
    cases l with
    | inl k => exact AffineSpace.homOfVector_appTop_coord _ _ (Sigma.mk i k)
    | inr j =>
      change targetCoords J S (a ≫ forgetKernel K J) i j = _
      rw [h, show targetCoords J S b = _ from (targetCoords J S).apply_symm_apply
        (fun i j => v i (.inr j))]

lemma sourceCoords_natural {S S' : Over B} (a : S ⟶ source K J B) (g : S' ⟶ S)
    (i : I) (l : K i ⊕ J i) :
    sourceCoords K J S' (g ≫ a) i l = g.left.appTop (sourceCoords K J S a i l) := by
  cases l with
  | inl => rfl
  | inr j =>
    change ((g.left ≫ a.left) ≫ (forgetKernel K J (B := B)).left).appTop
      (AffineSpace.coord B ⟨i,j⟩) = _
    rw [Category.assoc]
    rfl

lemma bijective_in_coords {P A : Over B} (q : P ⟶ A) {S : Over B}
    {U V : I → Type u} (c : (S ⟶ P) ≃ ∀ i, U i) (e : (S ⟶ A) ≃ ∀ i, V i)
    (b : ∀ i, U i → V i) (hb : ∀ i, Function.Bijective (b i))
    (he : ∀ a : S ⟶ P, ∀ i, e (a ≫ q) i = b i (c a i)) :
    Function.Bijective (fun a : S ⟶ P => a ≫ q) := by
  let d := Equiv.piCongrRight (fun i => Equiv.ofBijective _ (hb i))
  have h : (fun a : S ⟶ P => a ≫ q) = (c.trans d).trans e.symm := by
    funext a
    apply e.injective
    rw [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact funext (he a)
  rw [h]
  exact Equiv.bijective _

end Charts


section Representation

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (e : (schemeYoneda B).obj A ≅ base X C) {I : Type u} {E : I → X.left.Modules}
  (L : LinearStructure C E) (x : B ⟶ X.left) (hx : x ≫ X.hom = 𝟙 B)

/-- The bijection defined by the specified representing isomorphism. -/
def sections (S : Over B) : (S ⟶ A) ≃ (∀ i, PulledSection (E i) (family X S)) :=
  (Equiv.mk (fun a => (Over.pullback X.hom).map a ≫ evaluation X e)
    (classify X e) (classify_evaluation X e) (evaluation_classify X e)).trans
      (L.equiv (family X S))

lemma sections_natural {S S' : Over B} (g : S' ⟶ S) (a : S ⟶ A) (i : I) :
    sections X e L S' (g ≫ a) i =
      PulledSection.map (E i) ((Over.pullback X.hom).map g) (sections X e L S a i) := by
  change L.equiv _ ((Over.pullback X.hom).map (g ≫ a) ≫ evaluation X e) i = _
  rw [Functor.map_comp, Category.assoc, L.natural]
  rfl

/-- The pullback adjunction gives the corresponding bijection for the fibre. -/
def values (S : Over B) : (S ⟶ (Over.pullback x).obj C) ≃
    (∀ i, PulledSection (E i) ((Over.map x).obj S)) :=
  ((Over.mapPullbackAdj x).homEquiv S C).symm.trans (L.equiv _)

lemma values_natural {S S' : Over B} (g : S' ⟶ S) (a : S ⟶ (Over.pullback x).obj C) (i : I) :
    values X L x S' (g ≫ a) i =
      PulledSection.map (E i) ((Over.map x).map g) (values X L x S a i) := by
  unfold values
  rw [Equiv.trans_apply, Adjunction.homEquiv_naturality_left_symm, L.natural]
  rfl

/-- The graph of the constant mark as a morphism over the curve. -/
def graph (S : Over B) : (Over.map x).obj S ⟶ family X S :=
  Over.homMk (mark X (constantMark X x hx S)) (pullback.lift_snd _ _ _)

def ev : A ⟶ (Over.pullback x).obj C :=
  Over.homMk (pointEvaluation X x hx (evaluation X e)) (pointEvaluation_snd _ _ _ _)

lemma values_ev {S : Over B} (a : S ⟶ A) (i : I) :
    values X L x S (a ≫ ev X e x hx) i =
      PulledSection.map (E i) (graph X x hx S) (sections X e L S a i) := by
  have h : ((Over.mapPullbackAdj x).homEquiv S C).symm (a ≫ ev X e x hx) =
      graph X x hx S ≫ (Over.pullback X.hom).map a ≫ evaluation X e := by
    apply Over.OverMorphism.ext
    change (a.left ≫ pointEvaluation X x hx (evaluation X e)) ≫ pullback.fst C.hom x =
      mark X (constantMark X x hx S) ≫ ((Over.pullback X.hom).map a).left ≫ (evaluation X e).left
    rw [Category.assoc, pointEvaluation_fst, ← Category.assoc, ← Category.assoc]
    congr 1
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, (family_isPullback X a).w]
      simp only [mark, projection, pullback.lift_fst, pullback.lift_fst_assoc,
        Category.id_comp, Category.comp_id]
    · rw [Category.assoc, Category.assoc, show ((Over.pullback X.hom).map a).left ≫
        pullback.snd A.hom X.hom = pullback.snd S.hom X.hom from Over.w _]
      simp [mark, constantMark]
  unfold values
  rw [Equiv.trans_apply, h, L.natural]
  rfl

end Representation


section Identification

variable (X : Over (Spec (CommRingCat.of k))) {A : Over (Spec (CommRingCat.of k))}
  {C : Over X.left} (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
  {I : Type u} {E : I → X.left.Modules} (L : LinearStructure C E)
  (x : Spec (CommRingCat.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)
  (d : ∀ i, Adapted (restrict X.hom (E i) x hx))

local notation "B₀" => Spec (CommRingCat.of k)
local notation "K₁" => (fun i => Adapted.K (d i))
local notation "J₁" => (fun i => Adapted.J (d i))
local notation "P₁" => source K₁ J₁ B₀
local notation "P₂" => target J₁ B₀

/-- Classify the family with the universal coordinate functions as coefficients. -/
def sourceChart : P₁ ⟶ A :=
  (sections X e L P₁).symm fun i =>
    combination (E i) (d i).src (family X P₁).hom (projection X P₁)
      (sourceCoords K₁ J₁ P₁ (𝟙 _) i)

/-- Map the target affine space to the fibre using the lifted basis. -/
def targetChart : P₂ ⟶ (Over.pullback x).obj C :=
  (values X L x P₂).symm fun i =>
    fibreCombination X.hom (E i) x hx (d i) (P₂).hom (targetCoords J₁ P₂ (𝟙 _) i)

lemma sourceChart_apply {S : Over B₀} (a : S ⟶ P₁) (i : I) :
    sections X e L S (a ≫ sourceChart X e L x hx d) i =
      combination (E i) (d i).src (family X S).hom (projection X S) (sourceCoords K₁ J₁ S a i) := by
  rw [sections_natural, sourceChart, Equiv.apply_symm_apply]
  refine (combination_natural (E i) ((Over.pullback X.hom).map a) (projection X P₁)
    (projection X S) a.left (family_isPullback X a).w (d i).src
    (sourceCoords K₁ J₁ P₁ (𝟙 _) i)).trans ?_
  apply congrArg (combination (E i) (d i).src (family X S).hom (projection X S))
  funext l
  rw [← sourceCoords_natural, Category.comp_id]

lemma targetChart_apply {S : Over B₀} (a : S ⟶ P₂) (i : I) :
    values X L x S (a ≫ targetChart X L x hx d) i =
      fibreCombination X.hom (E i) x hx (d i) S.hom (targetCoords J₁ S a i) := by
  rw [values_natural, targetChart, Equiv.apply_symm_apply]
  refine (combination_natural (E i) ((Over.map x).map a) (𝟙 (P₂).left) (𝟙 S.left)
    a.left (by simp) (fun j => (d i).src (.inr j)) (targetCoords J₁ P₂ (𝟙 _) i)).trans ?_
  apply congrArg (fibreCombination X.hom (E i) x hx (d i) S.hom)
  funext j
  change a.left.appTop ((𝟙 (P₂).left : (P₂).left ⟶ (P₂).left).appTop (AffineSpace.coord B₀ ⟨i,j⟩)) = _
  rw [Scheme.Hom.id_appTop]
  rfl

/-- These charts intertwine evaluation and the projection dropping kernel coordinates. -/
lemma chart_square : sourceChart X e L x hx d ≫ ev X e x hx =
    forgetKernel K₁ J₁ ≫ targetChart X L x hx d := by
  apply (values X L x P₁).injective
  funext i
  rw [values_ev, targetChart_apply, sourceChart, Equiv.apply_symm_apply]
  refine (combination_natural (E i) (graph X x hx P₁) (projection X P₁) (𝟙 (P₁).left)
    (𝟙 (P₁).left) ((mark_projection X (constantMark X x hx P₁)).trans
      (Category.id_comp (𝟙 (P₁).left)).symm)
      (d i).src (sourceCoords K₁ J₁ P₁ (𝟙 _) i)).trans ?_
  refine (combination_at_mark X.hom (E i) x hx (d i) (P₁).hom _).trans ?_
  apply congrArg (fibreCombination X.hom (E i) x hx (d i) (P₁).hom)
  funext j
  rw [Scheme.Hom.id_appTop]
  change targetCoords J₁ P₁ (𝟙 P₁ ≫ forgetKernel K₁ J₁) i j = _
  rw [Category.id_comp]

lemma sourceChart_isIso [IsProper X.hom] [∀ i, (E i).IsQuasicoherent] :
    IsIso (sourceChart X e L x hx d) := by
  apply isIso_of_affine
  intro S hS
  exact bijective_in_coords _ (sourceCoords K₁ J₁ S) (sections X e L S)
    (fun i => combination (E i) (d i).src (family X S).hom (projection X S))
    (fun i => combination_bijective X.hom (E i) (d i).src _ _
      (IsPullback.of_hasPullback S.hom X.hom).flip) (sourceChart_apply X e L x hx d)

lemma targetChart_isIso [∀ i, (E i).IsQuasicoherent] :
    IsIso (targetChart X L x hx d) := by
  apply isIso_of_affine
  intro S hS
  exact bijective_in_coords _ (targetCoords J₁ S) (values X L x S)
    (fun i => fibreCombination X.hom (E i) x hx (d i) S.hom)
    (fun i => fibreCombination_bijective X.hom (E i) x hx (d i) S.hom)
    (targetChart_apply X L x hx d)

lemma geometric_of_square {S T U V : Scheme.{u}} (p : S ⟶ T) (q : U ⟶ V)
    (a : S ⟶ U) (b : T ⟶ V) [IsIso a] [IsIso b] (h : a ≫ q = p ≫ b)
    [Smooth p] [Surjective p] [GeometricallyIrreducible p] :
    Smooth q ∧ Surjective q ∧ GeometricallyIrreducible q := by
  have H (P : MorphismProperty Scheme.{u}) [P.RespectsIso] (hp : P p) : P q := by
    rw [← P.cancel_left_of_respectsIso a, h, P.cancel_right_of_respectsIso]
    exact hp
  exact ⟨H @Smooth inferInstance, H @Surjective inferInstance,
    H @GeometricallyIrreducible inferInstance⟩

include L d in
lemma geometry [IsProper X.hom] [Finite I] [∀ i, (E i).IsQuasicoherent] :
    let q := pointEvaluation X x hx (evaluation X e)
    Smooth q ∧ Surjective q ∧ GeometricallyIrreducible q := by
  have := sourceChart_isIso X e L x hx d
  have := targetChart_isIso X L x hx d
  exact geometric_of_square (𝔸(Σ i, K₁ i; (P₂).left) ↘ (P₂).left) _
    ((Over.forget B₀).map (sourceChart X e L x hx d))
    ((Over.forget B₀).map (targetChart X L x hx d))
    (congrArg (fun f => f.left) (chart_square X e L x hx d))

end Identification

/-- For a linear family, surjectivity of restriction on sections suffices for the
    three geometric properties, with any given representation of the section functor. -/
theorem of_surjective (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
    {A : Over (Spec (CommRingCat.of k))} {C : Over X.left}
    (e : (schemeYoneda (Spec (CommRingCat.of k))).obj A ≅ base X C)
    {I : Type u} [Finite I] {E : I → X.left.Modules} (L : LinearStructure C E)
    (hE : ∀ i, (E i).IsQuasicoherent ∧ HasFiniteAffineSections (E i))
    (x : Spec (CommRingCat.of k) ⟶ X.left) (hx : x ≫ X.hom = 𝟙 _)
    (h : ∀ y : Over.mk x ⟶ C, ∃ s : Over.mk (𝟙 X.left) ⟶ C, Over.homMk x (by simp) ≫ s = y) :
    let q := pointEvaluation X x hx (evaluation X e)
    Smooth q ∧ Surjective q ∧ GeometricallyIrreducible q := by
  have : ∀ i, (E i).IsQuasicoherent := fun i => (hE i).1
  have : ∀ i, Module.Finite k ((relativeGlobalSections X.hom).obj (E i)) :=
    fun i => finite_sections X.hom (E i) (hE i).2
  exact geometry X e L x hx fun i =>
    (adapted _ (restrict_surjective X.hom L x hx h i)).some

/-- The length-one specialization of first-jet interpolation gives the evaluation theorem. -/
theorem of_firstJet (jet : FirstJetStatement.{u}) : PointEvaluationStatement.{u} := by
  intro k _ X _ _ _ D hD C hC A e x hx
  have : IsClosedImmersion (x ≫ X.hom) := by rw [hx]; infer_instance
  have := IsClosedImmersion.of_comp x X.hom
  have h := jet k X D hD C hC k (by simp) x (by rw [hx]; simp)
  obtain ⟨I, hI, E, r, w, hr, _, _, ⟨L⟩⟩ := hC
  exact of_surjective X e L (fun i => coherent_twist (E i) (hr i) D (w i)) x hx h

end Langlands.Ngo.Hitchin.SectionCoordinates
