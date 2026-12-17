import Langlands.Ngo.EtaleTwist
import Mathlib.CategoryTheory.ShrinkYoneda
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent
import Langlands.AlgebraicGeometry.FaithfullyFlatAffineDescent
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationProperties
import Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart
import Langlands.GroupScheme.Descent.AffineEtaleRefinement

/-! # Affine twists by discrete étale torsors -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.Limits

universe u v

namespace Langlands.Ngo.AffineTwist

variable {X : Scheme.{u}} {D : Type v} [Group D] {Y T S U : Over X}

section Action

variable (a : D →* Aut Y)

private def fiber (d : LocallyConstant T.left D) (i : D) : T.left.Opens :=
  ⟨{x | d x = i}, d.isLocallyConstant.isOpen_fiber i⟩

private abbrev cover (d : LocallyConstant T.left D) : T.left.OpenCover.{v} :=
  T.left.openCoverOfIsOpenCover (fiber (T := T) d) (by
    apply eq_top_iff.mpr
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨d x, rfl⟩)

omit [Group D] in
private theorem eq_of_const (d : LocallyConstant T.left D) {x y : T ⟶ Y}
    (h : ∀ {S : Over X} (f : S ⟶ T) (i : D), d.comap f.left.base.hom =
      LocallyConstant.const S.left i → f ≫ x = f ≫ y) : x = y := by
  apply Over.OverMorphism.ext
  apply (cover (T := T) d).hom_ext
  intro i
  let f : Over.mk ((fiber (T := T) d i).ι ≫ T.hom) ⟶ T := Over.homMk _ rfl
  exact congrArg (fun g => g.left) (h f i (by ext z; exact z.2))

/-- Act on a point by a locally constant label, by gluing the constant actions. -/
private theorem exists_action (d : LocallyConstant T.left D) (x : T ⟶ Y) :
    ∃ y : T ⟶ Y, ∀ {S : Over X} (f : S ⟶ T) (i : D), d.comap f.left.base.hom =
      LocallyConstant.const S.left i → f ≫ y = f ≫ x ≫ (a i).asIso.hom := by
  let C := cover (T := T) d
  let m (i : D) := C.f i ≫ (x ≫ (a i).asIso.hom).left
  have hm (i j : D) : pullback.fst (C.f i) (C.f j) ≫ m i =
      pullback.snd (C.f i) (C.f j) ≫ m j := by
    by_cases h : i = j
    · subst j
      exact pullback.condition_assoc _
    apply Scheme.hom_ext_of_forall
    intro z
    have hi : d (C.f i (pullback.fst (C.f i) (C.f j) z)) = i :=
      (pullback.fst (C.f i) (C.f j) z).2
    have hj : d (C.f j (pullback.snd (C.f i) (C.f j) z)) = j :=
      (pullback.snd (C.f i) (C.f j) z).2
    rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply] at hi
    exact (h (hi.symm.trans hj)).elim
  let y := C.glueMorphisms m hm
  have hy (i : D) : C.f i ≫ y = m i := C.ι_glueMorphisms m hm i
  have hw : y ≫ Y.hom = T.hom := by
    apply C.hom_ext
    intro i
    rw [← Category.assoc, hy i]
    exact (Category.assoc _ _ _).trans (congrArg (C.f i ≫ ·) (Over.w (x ≫ (a i).asIso.hom)))
  refine ⟨Over.homMk y hw, ?_⟩
  intro S f i hf
  have hr : Set.range f.left ⊆ Set.range (C.f i) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨⟨f.left z, DFunLike.congr_fun hf z⟩, rfl⟩
  apply Over.OverMorphism.ext
  change f.left ≫ y = f.left ≫ (x ≫ (a i).asIso.hom).left
  have : IsOpenImmersion (C.f i) := C.map_prop i
  have he := congrArg (IsOpenImmersion.lift (C.f i) f.left hr ≫ ·) (hy i)
  simpa only [m, ← Category.assoc, IsOpenImmersion.lift_fac] using he

private def act (d : LocallyConstant T.left D) (x : T ⟶ Y) : T ⟶ Y :=
  (exists_action a d x).choose

private theorem act_spec (d : LocallyConstant T.left D) (x : T ⟶ Y) (f : S ⟶ T) (i : D)
    (hf : d.comap f.left.base.hom = LocallyConstant.const S.left i) :
    f ≫ act a d x = f ≫ x ≫ (a i).asIso.hom := (exists_action a d x).choose_spec f i hf

private theorem act_natural (d : LocallyConstant T.left D) (x : T ⟶ Y) (f : S ⟶ T) :
    f ≫ act a d x = act a (d.comap f.left.base.hom) (f ≫ x) := by
  apply eq_of_const (d.comap f.left.base.hom)
  intro U g i hi
  rw [act_spec _ _ _ g i hi, ← Category.assoc, act_spec _ _ _ (g ≫ f) i hi, Category.assoc,
    Category.assoc]

private theorem act_const (i : D) (x : T ⟶ Y) :
    act a (LocallyConstant.const T.left i) x = x ≫ (a i).asIso.hom := by
  simpa only [Category.id_comp] using act_spec a (LocallyConstant.const T.left i) x (𝟙 T) i rfl

private theorem act_one (x : T ⟶ Y) : act a 1 x = x := by
  change act a (LocallyConstant.const T.left 1) x = x
  rw [act_const, map_one]
  exact Category.comp_id _

private theorem act_mul (d d' : LocallyConstant T.left D) (x : T ⟶ Y) :
    act a (d * d') x = act a d (act a d' x) := by
  apply eq_of_const d
  intro S f i hi
  apply eq_of_const (d'.comap f.left.base.hom)
  intro U g j hj
  have hi' : d.comap (g ≫ f).left.base.hom = LocallyConstant.const U.left i :=
    congrArg (fun k : LocallyConstant S.left D => k.comap g.left.base.hom) hi
  have hp : (d * d').comap (g ≫ f).left.base.hom = LocallyConstant.const U.left (i * j) := by
    ext z
    exact congrArg₂ (· * ·) (DFunLike.congr_fun hi' z) (DFunLike.congr_fun hj z)
  rw [← Category.assoc, ← Category.assoc, act_spec _ _ _ _ _ hp, act_spec _ _ _ _ _ hi',
    ← Category.assoc _ (act a d' x), act_spec _ _ _ (g ≫ f) j hj, map_mul]
  simp only [Category.assoc]
  rfl

end Action

variable (ρ : EtaleRightTorsor X D) (a : D →* Aut Y)

private def ratio (e e' : ρ.F.obj (op T)) : LocallyConstant T.left D :=
  (ρ.simply_transitive e e').choose

private theorem ratio_spec (e e' : ρ.F.obj (op T)) : ρ.act e (ratio ρ e e') = e' :=
  (ρ.simply_transitive e e').choose_spec.1

private theorem ratio_self (e : ρ.F.obj (op T)) : ratio ρ e e = 1 :=
  (ρ.simply_transitive e e).unique (ratio_spec ρ e e) (ρ.act_one e)

private theorem ratio_trans (e e' e'' : ρ.F.obj (op T)) :
    ratio ρ e e'' = ratio ρ e e' * ratio ρ e' e'' := by
  apply (ρ.simply_transitive e e'').unique (ratio_spec ρ e e'')
  rw [← ρ.act_mul, ratio_spec, ratio_spec]

private theorem ratio_map (e e' : ρ.F.obj (op T)) (f : S ⟶ T) :
    (ratio ρ e e').comap f.left.base.hom = ratio ρ (ρ.F.map f.op e) (ρ.F.map f.op e') := by
  apply (ρ.simply_transitive _ _).unique _ (ratio_spec ρ _ _)
  rw [← ρ.restrict_act, ratio_spec]

private theorem map_comp (e : ρ.F.obj (op T)) (f : S ⟶ T) (g : U ⟶ S) :
    ρ.F.map g.op (ρ.F.map f.op e) = ρ.F.map (g ≫ f).op e := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]

private theorem map_id (e : ρ.F.obj (op T)) : ρ.F.map (𝟙 T).op e = e := by simp

/-- A point gives a coordinate on each framed test, compatible with
restriction and with changes of frame. -/
@[ext] private structure Point (T : Over X) where
  coord {S : Over X} (f : S ⟶ T) : ρ.F.obj (op S) → (S ⟶ Y)
  naturality {S U : Over X} (f : S ⟶ T) (e : ρ.F.obj (op S)) (g : U ⟶ S) :
    g ≫ coord f e = coord (g ≫ f) (ρ.F.map g.op e)
  change {S : Over X} (f : S ⟶ T) (e e' : ρ.F.obj (op S)) :
    coord f e = act a (ratio ρ e e') (coord f e')

variable {ρ a}

private def Point.restrict (z : Point ρ a T) (f : S ⟶ T) : Point ρ a S where
  coord g e := z.coord (g ≫ f) e
  naturality g e h := by rw [z.naturality, Category.assoc]
  change g e e' := z.change _ _ _

private def points (ρ : EtaleRightTorsor X D) (a : D →* Aut Y) :
    (Over X)ᵒᵖ ⥤ Type (max (u + 1) v) where
  obj T := Point ρ a T.unop
  map f := ↾(fun z => z.restrict f.unop)
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Point.ext
    funext S f e
    exact congrArg (fun g => z.coord g e) (Category.comp_id f)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Point.ext
    funext S h e
    exact congrArg (fun k => z.coord k e) (Category.assoc h g.unop f.unop).symm

/-- Evaluation in a single frame recovers all coordinates. -/
private def evaluate (ρ : EtaleRightTorsor X D) (a : D →* Aut Y) (e : ρ.F.obj (op T)) :
    Point ρ a T ≃ (T ⟶ Y) where
  toFun z := z.coord (𝟙 T) e
  invFun x := {
    coord f s := act a (ratio ρ s (ρ.F.map f.op e)) (f ≫ x)
    naturality f s g := by rw [act_natural, ratio_map, map_comp, Category.assoc]
    change f s s' := by rw [← act_mul, ← ratio_trans] }
  left_inv z := by
    apply Point.ext
    funext S f s
    change act a (ratio ρ s (ρ.F.map f.op e)) (f ≫ z.coord (𝟙 T) e) = z.coord f s
    rw [z.naturality, Category.comp_id, ← z.change]
  right_inv x := by
    change act a (ratio ρ e (ρ.F.map (𝟙 T).op e)) (𝟙 T ≫ x) = x
    rw [map_id, ratio_self, act_one, Category.id_comp]

private theorem eval_natural (z : Point ρ a T) (e : ρ.F.obj (op T)) (f : S ⟶ T) :
    evaluate ρ a (ρ.F.map f.op e) (z.restrict f) = f ≫ evaluate ρ a e z := by
  change z.coord (𝟙 S ≫ f) _ = f ≫ z.coord (𝟙 T) e
  rw [z.naturality, Category.id_comp, Category.comp_id]

private theorem eval_change (z : Point ρ a T) (e : ρ.F.obj (op T)) (i : D) :
    evaluate ρ a e z = evaluate ρ a (ρ.act e (LocallyConstant.const T.left i)) z ≫
      (a i).asIso.hom := by
  let d := LocallyConstant.const T.left i
  have hd : ratio ρ e (ρ.act e d) = d :=
    (ρ.simply_transitive _ _).unique (ratio_spec ρ _ _) rfl
  exact (z.change (𝟙 T) e (ρ.act e d)).trans (by rw [hd]; exact act_const _ _ _)

section Descent

variable {J : GrothendieckTopology (Over X)} [J.Subcanonical] {R : Sieve T}
  (s : Presieve.FamilyOfElements (points ρ a) R.arrows)
  (hs : s.Compatible) (hR : R ∈ J T)

/-- Read a matching family over the sieve pulled back to a framed test. -/
private def matching (f : S ⟶ T) (e : ρ.F.obj (op S)) :
    Presieve.FamilyOfElements (yoneda.obj Y) (R.pullback f).arrows :=
  fun _ g hg => (s (g ≫ f) hg).coord (𝟙 _) (ρ.F.map g.op e)

private theorem family_congr {f f' : S ⟶ T} {hf : R f} {hf' : R f'} (h : f = f') :
    s f hf = s f' hf' := by subst f'; rfl

include hs in
private theorem compatible (f : S ⟶ T) (e : ρ.F.obj (op S)) : (matching s f e).Compatible := by
  apply (Presieve.compatible_iff_sieveCompatible _).mpr
  intro U V g k hg
  let z := s (g ≫ f) hg
  change (s ((k ≫ g) ≫ f) _).coord _ _ = k ≫ z.coord (𝟙 _) (ρ.F.map g.op e)
  rw [z.naturality, Category.comp_id, map_comp]
  have hh : R ((k ≫ g) ≫ f) := (R.pullback f).downward_closed hg k
  have he : s ((k ≫ g) ≫ f) hh = z.restrict k :=
    (family_congr s (Category.assoc k g f)).trans (hs.to_sieveCompatible (g ≫ f) k hg)
  rw [he]
  change z.coord (𝟙 _ ≫ k) _ = _
  rw [Category.id_comp]

include hR in
private theorem sheafFor (f : S ⟶ T) : Presieve.IsSheafFor (yoneda.obj Y) (R.pullback f).arrows :=
  GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Y) _
    (J.pullback_stable f hR)

private def glueCoord (f : S ⟶ T) (e : ρ.F.obj (op S)) : S ⟶ Y :=
  (sheafFor hR f).amalgamate (matching s f e) (compatible s hs f e)

private theorem glueCoord_spec (f : S ⟶ T) (e : ρ.F.obj (op S)) (g : U ⟶ S)
    (hg : R (g ≫ f)) :
    g ≫ glueCoord s hs hR f e = (s (g ≫ f) hg).coord (𝟙 _) (ρ.F.map g.op e) :=
  (sheafFor hR f).valid_glue (compatible s hs f e) g hg

private def glue : Point ρ a T where
  coord f e := glueCoord s hs hR f e
  naturality f e g := by
    apply (sheafFor (Y := Y) hR (g ≫ f)).isSeparatedFor.ext
    intro V k hk
    change k ≫ g ≫ glueCoord s hs hR f e = k ≫ glueCoord s hs hR (g ≫ f) (ρ.F.map g.op e)
    rw [← Category.assoc, glueCoord_spec s hs hR _ _ _ (show R ((k ≫ g) ≫ f) by
      rw [Category.assoc]; exact hk), glueCoord_spec s hs hR _ _ _ hk, map_comp]
    exact congrArg (fun z : Point ρ a V => z.coord (𝟙 V) (ρ.F.map (k ≫ g).op e))
      (family_congr s (hf' := hk) (Category.assoc k g f))
  change f e e' := by
    apply (sheafFor (Y := Y) hR f).isSeparatedFor.ext
    intro V g hg
    change g ≫ glueCoord s hs hR f e = g ≫ act a _ (glueCoord s hs hR f e')
    rw [act_natural, glueCoord_spec s hs hR _ _ _ hg, glueCoord_spec s hs hR _ _ _ hg, ratio_map]
    exact (s (g ≫ f) hg).change _ _ _

private theorem glueCoord_mem (f : S ⟶ T) (e : ρ.F.obj (op S)) (hf : R f) :
    glueCoord s hs hR f e = (s f hf).coord (𝟙 _) e := by
  have he := glueCoord_spec s hs hR f e (𝟙 _) (by simpa using hf)
  rw [Category.id_comp, map_id, family_congr s (hf' := hf) (Category.id_comp f)] at he
  exact he

private theorem glue_spec : s.IsAmalgamation (glue s hs hR) := by
  intro S f hf
  apply Point.ext
  funext V g e
  change glueCoord s hs hR (g ≫ f) e = (s f hf).coord g e
  rw [glueCoord_mem s hs hR _ _ (R.downward_closed hf g), hs.to_sieveCompatible f g hf]
  change (s f hf).coord (𝟙 _ ≫ g) _ = _
  rw [Category.id_comp]

private theorem glue_unique (z : Point ρ a T) (hz : s.IsAmalgamation z) : z = glue s hs hR := by
  apply Point.ext
  funext S f e
  apply (sheafFor (Y := Y) hR f).isSeparatedFor.ext
  intro V g hg
  change g ≫ z.coord f e = g ≫ glueCoord s hs hR f e
  rw [z.naturality, glueCoord_spec s hs hR _ _ _ hg, ← hz (g ≫ f) hg]
  change _ = z.coord (𝟙 _ ≫ g ≫ f) _
  rw [Category.id_comp]

private theorem points_isSheaf (ρ : EtaleRightTorsor X D) (a : D →* Aut Y)
    (J : GrothendieckTopology (Over X)) [J.Subcanonical] : Presieve.IsSheaf J (points ρ a) := by
  intro T R hR s hs
  exact ⟨glue s hs hR, glue_spec s hs hR, glue_unique s hs hR⟩

end Descent

open Langlands.AlgebraicGeometry.AlgebraicSpace

variable (ρ a)

/-- It suffices to remember one coordinate per test that admits a frame. -/
private theorem points_small : FunctorToTypes.Small.{u + 1} (points ρ a) := by
  intro T
  let read (z : Point ρ a T.unop) (S : Over X) (f : S ⟶ T.unop)
      (h : Nonempty (ρ.F.obj (op S))) := z.coord f (Classical.choice h)
  apply small_of_injective.{u + 1} (f := read)
  intro z z' h
  apply Point.ext
  funext S f e
  have H : read z S f ⟨e⟩ = read z' S f ⟨e⟩ := congrFun (congrFun (congrFun h S) f) ⟨e⟩
  rw [z.change f e (Classical.choice ⟨e⟩), z'.change f e (Classical.choice ⟨e⟩)]
  exact congrArg (act a _) H

attribute [local instance] points_small

private abbrev twistFunctor : Langlands.AlgebraicGeometry.AlgebraicSpace.Presheaf X :=
  FunctorToTypes.shrink.{u + 1} (points ρ a)

private def decode (T : Over X) : (twistFunctor ρ a).obj (op T) ≃ Point ρ a T :=
  (equivShrink.{u + 1} ((points ρ a).obj (op T))).symm

private theorem decode_map (f : S ⟶ T) (z : (twistFunctor ρ a).obj (op T)) :
    decode ρ a S ((twistFunctor ρ a).map f.op z) = (decode ρ a T z).restrict f :=
  (equivShrink.{u + 1} ((points ρ a).obj (op S))).symm_apply_apply _

private theorem twist_isSheaf :
    CategoryTheory.Presheaf.IsSheaf (fppfTopology X) (twistFunctor ρ a) := by
  let d : (twistFunctor ρ a) ⋙ uliftFunctor.{v} ≅ points ρ a :=
    NatIso.ofComponents (fun T => (Equiv.ulift.trans (decode ρ a T.unop)).toIso) (by
      intro T S f
      apply ConcreteCategory.hom_ext
      intro z
      exact decode_map ρ a f.unop z.down)
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  apply (Presieve.isSheaf_comp_uliftFunctor_iff.{u + 1,v} _).mp
  exact Presieve.isSheaf_iso _ d.symm (points_isSheaf ρ a _)

/-- On the domain of any frame the original scheme represents the twist. -/
private def framed (e : ρ.F.obj (op T)) :
    ((Over.map T.hom).op ⋙ twistFunctor ρ a).RepresentableBy ((Over.pullback T.hom).obj Y) where
  homEquiv {S} := ((Over.mapPullbackAdj T.hom).homEquiv S Y).symm.trans
    ((evaluate ρ a (T := (Over.map T.hom).obj S) (TwistedSpace.frameOver ρ e S)).symm.trans
      (decode ρ a _).symm)
  homEquiv_comp {S U} f x := by
    let g := (Over.map T.hom).map f
    let b (V : Over T.left) : ρ.F.obj (op ((Over.map T.hom).obj V)) := TwistedSpace.frameOver ρ e V
    have hb : ρ.F.map g.op (b U) = b S := TwistedSpace.frameOver_natural e f
    let t := ((Over.mapPullbackAdj T.hom).homEquiv U Y).symm x
    change (decode ρ a _).symm ((evaluate ρ a (b S)).symm
      (((Over.mapPullbackAdj T.hom).homEquiv S Y).symm (f ≫ x))) =
      (twistFunctor ρ a).map g.op ((decode ρ a _).symm ((evaluate ρ a (b U)).symm t))
    apply (decode ρ a _).injective
    rw [Equiv.apply_symm_apply, decode_map, Equiv.apply_symm_apply]
    apply (evaluate ρ a (b S)).injective
    rw [Equiv.apply_symm_apply, ← hb, eval_natural, Equiv.apply_symm_apply,
      Adjunction.homEquiv_naturality_left_symm]

section Cover

open Langlands.AlgebraicGeometry.AlgebraicSpace.CoproductChart

set_option backward.isDefEq.respectTransparency false in
/-- Over a compact base, one affine étale surjection suffices for a frame. -/
private theorem affine_frame [CompactSpace X] :
    ∃ V : Over X, IsAffine V.left ∧ Etale V.hom ∧ Surjective V.hom ∧ Nonempty (ρ.F.obj (op V)) := by
  obtain ⟨𝒰, h𝒰⟩ := ρ.locally_nonempty
  let V := fun i => Over.mk (𝒰.f i)
  let Q := sigmaOver V
  have : Etale Q.hom := IsZariskiLocalAtSource.sigmaDesc (P := @Etale) 𝒰.map_prop
  have : Surjective Q.hom := by
    change Surjective (Sigma.desc 𝒰.f)
    infer_instance
  have hZ : CategoryTheory.Presheaf.IsSheaf (Scheme.zariskiTopology.over X) ρ.F :=
    ρ.sheaf.of_le (fun _ _ h => Scheme.zariskiTopology_le_etaleTopology _ h)
  have hs : Presieve.IsSheafFor ρ.F (Presieve.ofArrows V (sigmaOverι V)) := by
    rw [Presieve.isSheafFor_iff_generate]
    apply (isSheaf_iff_isSheaf_of_type _ _).mp hZ
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (sigmaOpenCover (fun i => (V i).left)).mem_grothendieckTopology
  obtain ⟨y, _, _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp hs
    (fun i => (h𝒰 i).some) (by
      intro i j W b c hbc
      by_cases hij : i = j
      · subst j
        have : Mono (sigmaOverι V i) := Over.mono_of_mono_left _
        rw [(cancel_mono (sigmaOverι V i)).mp hbc]
      · have : IsEmpty W.left := isEmpty_of_commSq_sigmaι_of_ne
          (g := fun k => (V k).left)
          (show CommSq b.left c.left
            (Sigma.ι (fun k => (V k).left) i) (Sigma.ι (fun k => (V k).left) j) from
              ⟨congrArg (fun k => k.left) hbc⟩) hij
        have hu (e e' : ρ.F.obj (op W)) : e = e' := by
          obtain ⟨d, hd, _⟩ := ρ.simply_transitive e e'
          have : d = 1 := by ext x; exact isEmptyElim x
          rwa [this, ρ.act_one] at hd
        exact hu _ _)
  let R := Langlands.GroupScheme.Descent.affineEtaleRefinement Q.hom
  let W : Over X := Over.mk (R.map ≫ Q.hom)
  let b : W ⟶ Q := Over.homMk R.map
  exact ⟨W, R.affine, by change Etale (R.map ≫ Q.hom); infer_instance,
    R.surjective, ⟨ρ.F.map b.op y⟩⟩

end Cover

section Representation

open Langlands.AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
/-- On affine bases, descend the representative and recover affineness
from its comparison with the original local representative. -/
private theorem descend {B C : Scheme.{u}} [IsAffine B] [IsAffine C]
    (p : C ⟶ B) [Etale p] [Surjective p] {F : AlgebraicSpace.Presheaf B}
    (hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology B) F) (M : Over C)
    (hM : IsAffine M.left) (e : ((Over.map p).op ⋙ F).RepresentableBy M) :
    ∃ N : Over B, IsAffineHom N.hom ∧ Nonempty ((schemeYoneda B).obj N ≅ F) := by
  obtain ⟨Z, q, rfl⟩ := Over.mk_surjective M
  have : IsAffine Z := hM
  let N := FppfQuasiAffineRepresentabilityDescent.quasiAffineModel (π := p) (q' := q) e hF
  let d := (Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} F N.val) N.property.2.some
  let i := LocalRepresentation.localRepresentativeIso p N.val d (Over.mk q)
    ((Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _) e)
  have : IsAffine (pullback N.val.hom p) := IsAffine.of_isIso i.hom.left
  have : IsAffine N.val.left := FaithfullyFlatAffineDescent.isAffine_of_isPullback
    (IsPullback.of_hasPullback N.val.hom p)
  exact ⟨N.val, isAffineHom_of_isAffine _, ⟨d⟩⟩

/-- Over any affine test the sheaf has an affine representative. -/
private theorem affine_model [IsAffineHom Y.hom] {B : Scheme.{u}} [IsAffine B] (j : B ⟶ X) :
    ∃ N : Over B, IsAffineHom N.hom ∧
      Nonempty ((schemeYoneda B).obj N ≅ (Over.map j).op ⋙ twistFunctor ρ a) := by
  obtain ⟨V, hV, he, hs, ⟨e⟩⟩ := affine_frame (ρ.pullback j)
  let M := (Over.pullback (V.hom ≫ j)).obj Y
  have hM : IsAffine M.left := inferInstanceAs (IsAffine (pullback Y.hom (V.hom ≫ j)))
  have hF : CategoryTheory.Presheaf.IsSheaf (fppfTopology B)
      ((Over.map j).op ⋙ twistFunctor ρ a) :=
    ((Scheme.fppfTopology.overMapPullback (Type (u + 1)) j).obj
      ⟨twistFunctor ρ a, twist_isSheaf ρ a⟩).property
  let i : (Over.map V.hom).op ⋙ (Over.map j).op ⋙ twistFunctor ρ a ≅
      (Over.map (V.hom ≫ j)).op ⋙ twistFunctor ρ a :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (NatIso.op (Over.mapComp V.hom j)) _
  exact descend V.hom hF M hM
    ((framed ρ a (T := (Over.map j).obj V) e).ofIso i.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem model [IsAffineHom Y.hom] :
    ∃ N : Over X, IsAffineHom N.hom ∧ Nonempty ((twistFunctor ρ a).RepresentableBy N) := by
  let C := X.affineCover
  choose M hM e using fun i => affine_model ρ a (C.f i)
  obtain ⟨N, ⟨d⟩⟩ := LocalRepresentation.exists_representation (twist_isSheaf ρ a) C M
    (fun i => (e i).some)
  have hN := LocalRepresentation.property_of_local_representations (@IsAffineHom) N d C M
    (fun i => (e i).some) hM
  exact ⟨N, hN, ⟨(Functor.RepresentableBy.equivUliftYonedaIso.{u + 1} _ _).symm d⟩⟩

end Representation

variable {ρ a} {N : Over X} (r : (twistFunctor ρ a).RepresentableBy N)

/-- Read the represented point in the chosen frame. -/
private def coordinate (e : ρ.F.obj (op T)) : (T ⟶ N) ≃ (T ⟶ Y) :=
  r.homEquiv.trans ((decode ρ a T).trans (evaluate ρ a e))

private def bundle : TwistedSpace ρ a where
  bundle := N
  chart e := (coordinate r e).symm
  naturality f e x := by
    apply (coordinate r _).injective
    rw [Equiv.apply_symm_apply]
    change f ≫ x = evaluate ρ a (ρ.F.map f.op e) (decode ρ a _ (r.homEquiv (f ≫ (coordinate r e).symm x)))
    rw [r.homEquiv_comp, decode_map, eval_natural]
    exact congrArg (f ≫ ·) ((coordinate r e).apply_symm_apply x).symm
  changeFrame e d x := by
    apply (coordinate r e).injective
    rw [Equiv.apply_symm_apply]
    let e' := ρ.act e (LocallyConstant.const _ d)
    exact (eval_change (decode ρ a _ (r.homEquiv ((coordinate r e').symm x))) e d).trans
      (congrArg (· ≫ (a d).asIso.hom) ((coordinate r e').apply_symm_apply x))

end Langlands.Ngo.AffineTwist

namespace Langlands.Ngo

/-- Affine morphisms can be twisted by discrete étale torsors, with
natural charts over every test equipped with a frame. -/
theorem affineTwist : AffineTwistStatement.{u,v} := by
  intro X D _ ρ Y _ a
  obtain ⟨N, hN, ⟨r⟩⟩ := AffineTwist.model ρ a
  exact ⟨AffineTwist.bundle r, hN⟩

end Langlands.Ngo
