import Langlands.Ngo.Hitchin.CameralDiscFixed
import Langlands.Ngo.Hitchin.ComponentFixedMap

/-! # Characters of a torus evaluation on a cover of the curve -/

noncomputable section
set_option autoImplicit false
universe u v w d e f
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj TensorProduct

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

/-- The contragredient of the cameral cocharacter representation along the
pairing of the root datum is the Weyl action on characters. -/
theorem contragredient_cameral_weight {Θ : Type w} [Group Θ] {Λ : Type d} {M N : Type u}
    [AddCommGroup M] [AddCommGroup N] {R : RootDatum Λ M N} (δ : Θ →* R.Aut)
    (g : SemidirectProduct R.weylGroup Θ (weylAction δ)) (m : M) :
    contragredient R.toPerfPair (cameralRepresentation δ) g m = (weylLift δ g).weightEquiv m := by
  apply R.toPerfPair.injective
  ext n
  rw [contragredient_apply, transpose, LinearEquiv.apply_symm_apply, LinearMap.comp_apply,
    cameralRepresentation_dual, inv_inv]

section CoverRestrict

variable {Y Z Z' : Scheme.{u}} (p : Z ⟶ Y) [IsAffineHom p] {R : Type u} [CommRing R]
  (b₀ : Spec (CommRingCat.of R) ⟶ Y)

/-- The spectrum of the restriction along `f` followed by the cover map is `f`. -/
theorem coverRestrict_spec {B' : Type u} [CommRing B'] [Algebra R B']
    (f : Spec (CommRingCat.of B') ⟶ Z)
    (hf : f ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B')) ≫ b₀) :
    Spec.map (CommRingCat.ofHom (coverRestrict p b₀ f hf).toRingHom) ≫ coverMap p b₀ = f := by
  change Spec.map ((coverLift p b₀ f hf).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of B')).hom) ≫
      (pullback p b₀).isoSpec.inv ≫ pullback.fst p b₀ = f
  rw [Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality_assoc, Scheme.isoSpec_Spec_inv,
    ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp,
    coverLift_fst]

variable (p' : Z' ⟶ Y) [IsAffineHom p'] (incl : Z' ⟶ Z)

/-- Restricting functions on the pulled back cover of an algebra test along a map
of covers is the restriction along the induced map of cover algebras. -/
theorem tensorSections_coverRestrict (A' : CommAlgCat.{u} (CommRingCat.of R))
    (hf : (coverMap p' b₀ ≫ incl) ≫ p =
      Spec.map (CommRingCat.ofHom (algebraMap R (coverAlgebra p' b₀))) ≫ b₀)
    (k : pullback (algebraTest b₀ A').hom p' ⟶ pullback (algebraTest b₀ A').hom p)
    (hk₁ : k ≫ pullback.fst _ _ = pullback.fst _ _)
    (hk₂ : k ≫ pullback.snd _ _ = pullback.snd _ _ ≫ incl)
    (z : Γ(((Over.pullback p).obj (algebraTest b₀ A')).left, ⊤)) :
    Algebra.TensorProduct.map (coverRestrict p b₀ (coverMap p' b₀ ≫ incl) hf) (AlgHom.id R A')
        (tensorSections (isPullback_cover p b₀) A' z) =
      tensorSections (isPullback_cover p' b₀) A' (k.appTop z) := by
  have key : Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.map
        (coverRestrict p b₀ (coverMap p' b₀ ≫ incl) hf) (AlgHom.id R A')).toRingHom) ≫
        (tensorIso (isPullback_cover p b₀) A').hom =
      (tensorIso (isPullback_cover p' b₀) A').hom ≫ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hk₁, tensorIso_hom_fst (isPullback_cover p b₀) A',
        tensorIso_hom_fst (isPullback_cover p' b₀) A', ← Spec.map_comp]
      congr 1
      ext a
      simp
    · rw [Category.assoc, Category.assoc, hk₂, tensorIso_hom_snd (isPullback_cover p b₀) A',
        tensorIso_hom_snd_assoc (isPullback_cover p' b₀) A', ← Spec.map_comp_assoc]
      have e : CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
            coverAlgebra p b₀ →+* coverAlgebra p b₀ ⊗[R] A') ≫
          CommRingCat.ofHom (Algebra.TensorProduct.map
            (coverRestrict p b₀ (coverMap p' b₀ ≫ incl) hf) (AlgHom.id R A')).toRingHom =
          CommRingCat.ofHom (coverRestrict p b₀ (coverMap p' b₀ ≫ incl) hf).toRingHom ≫
            CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom :
              coverAlgebra p' b₀ →+* coverAlgebra p' b₀ ⊗[R] A') := by
        ext c
        simp
      rw [e, Spec.map_comp, Category.assoc, coverRestrict_spec]
  rw [tensorSections_apply, tensorSections_apply]
  have := congrArg (fun m => m.appTop z) key
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
  refine Eq.trans ?_ (congrArg (fun w => (Scheme.ΓSpecIso _).hom w) this)
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (Algebra.TensorProduct.map
      (coverRestrict p b₀ (coverMap p' b₀ ≫ incl) hf) (AlgHom.id R A')).toRingHom))) _).symm

end CoverRestrict

namespace TorusEvaluation
open MarkedModification

variable {B : Scheme.{u}} {X : Over B} {A : Over B} {T C P : Over X.left}
  {π : T ⟶ C} {J₀ : CommGroupScheme C.left} {M : Type u} [AddCommGroup M]
  {a : Parameter X C A} (ev : TorusEvaluation X π P J₀ M a)
  {Z : Scheme.{u}} (ν : Z ⟶ (splitCameralCover X P π a).left)

/-- The base change of a test to `Z`, as a test over the curve. -/
abbrev coverTest (V : Over (family X A).left) : Over (family X A).left :=
  (Over.map (ν ≫ (splitCameralCover X P π a).hom)).obj ((Over.pullback (ν ≫ (splitCameralCover X P π a).hom)).obj V)

/-- The projection of the base changed test to the test. -/
def coverProj (V : Over (family X A).left) : coverTest ν V ⟶ V :=
  Over.homMk (pullback.fst V.hom (ν ≫ (splitCameralCover X P π a).hom)) pullback.condition

/-- The tautological lift of the base changed test to `Z`. -/
def coverSheet (V : Over (family X A).left) : coverTest ν V ⟶ Over.mk (ν ≫ (splitCameralCover X P π a).hom) :=
  Over.homMk (pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom)) rfl

/-- The frame of the cameral cover given by the tautological lift. -/
def coverFrame (V : Over (family X A).left) :
    RegularTorusFrame ⊤ π P ((Over.map a.left).obj (coverTest ν V)) :=
  RegularTorusFrame.ofLift ν (range_subset_regularOpen_top _) (coverSheet ν V)

/-- The evaluation of a point of the centralizer in the tautological frame of
its base change to `Z`. -/
def coverValue (V : Over (family X A).left) (x : V ⟶ (centralizer X J₀ a).X) :
    Multiplicative M →* Γ(((Over.pullback (ν ≫ (splitCameralCover X P π a).hom)).obj V).left, ⊤)ˣ :=
  ev.ev (coverFrame ν V) (coverProj ν V ≫ x)

/-- The sheet of the tautological lift is the identity of the base changed test. -/
theorem sheet_coverProj (V : Over (family X A).left) :
    sheet (p := ν ≫ (splitCameralCover X P π a).hom) (A := coverTest ν V) (l := pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom)) rfl ≫
      ((Over.pullback (ν ≫ (splitCameralCover X P π a).hom)).map (coverProj ν V)).left = 𝟙 _ := by
  have e1 : ((Over.pullback (ν ≫ (splitCameralCover X P π a).hom)).map (coverProj ν V)).left ≫ pullback.fst V.hom (ν ≫ (splitCameralCover X P π a).hom) =
      pullback.fst (coverTest ν V).hom (ν ≫ (splitCameralCover X P π a).hom) ≫ pullback.fst V.hom (ν ≫ (splitCameralCover X P π a).hom) :=
    pullback.lift_fst _ _ _
  have e2 : ((Over.pullback (ν ≫ (splitCameralCover X P π a).hom)).map (coverProj ν V)).left ≫ pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom) =
      pullback.snd (coverTest ν V).hom (ν ≫ (splitCameralCover X P π a).hom) :=
    pullback.lift_snd _ _ _
  apply pullback.hom_ext
  · rw [Category.assoc, e1, sheet_fst_assoc, Category.id_comp]
  · rw [Category.assoc, e2, sheet_snd, Category.id_comp]

section Characters

variable {I : Type f} [Fintype I] {J K : CommGroupScheme (family X A).left}
  (E : UnitRestriction (ν ≫ (splitCameralCover X P π a).hom) J) (U₀ : PowerCoordinates J K I)
  {Λ : Type d} {N : Type u} [AddCommGroup N] {R : RootDatum Λ M N} (b : Module.Basis I ℤ N)

/-- The characters of the image of a point under the evaluation map are the
evaluations in the tautological frame of the base changed test. -/
theorem characterPoints_evaluationMap (V : Over (family X A).left)
    (x : V ⟶ (centralizer X J₀ a).X) :
    characterPoints E U₀ b R.toPerfPair V (x ≫ (CommGroupScheme.groupHom
      (E.evaluationMap ν U₀ ev (dualCharacter b R.toPerfPair))).hom.hom) =
      coverValue ev ν V x := by
  apply character_ext b R.toPerfPair
  intro i
  refine (basisCharacters_dual b R.toPerfPair _ i).trans ?_
  refine Eq.trans (unitCoordinates_apply E U₀ V _ i) ?_
  have key : ∀ w : V ⟶ J.X, E.points V w = E.sheetValue
      (sheet (p := ν ≫ (splitCameralCover X P π a).hom) (A := coverTest ν V)
        (l := pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom)) rfl)
      (coverProj ν V ≫ w) := by
    intro w
    rw [UnitRestriction.sheetValue, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, E.natural]
    apply Units.ext
    change _ = (sheet (p := ν ≫ (splitCameralCover X P π a).hom) (A := coverTest ν V)
      (l := pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom)) rfl).appTop.hom
      (((Over.pullback (ν ≫ (splitCameralCover X P π a).hom)).map (coverProj ν V)).left.appTop.hom _)
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, sheet_coverProj, Scheme.Hom.id_appTop]
    rfl
  have hs := UnitRestriction.sheetValue_evaluationMap ν E U₀ ev
    (dualCharacter b R.toPerfPair) (V := coverTest ν V)
    (l := pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom)) rfl (coverProj ν V ≫ x) i
  refine Eq.trans (key _) (Eq.trans ?_ hs)
  simp only [Category.assoc]

end Characters

section Point

variable {Θ : Type w} [Group Θ] {Λ : Type d} {N : Type u} [AddCommGroup N]
  {R : RootDatum Λ M N} (δ : Θ →* R.Aut) {H : GroupScheme X.left}
  (F : DeckSections P H (weylAction δ)) (α : SchemeAction H T) (hπ : α.IsInvariant π)
  (σ : SemidirectProduct R.weylGroup Θ (weylAction δ) →*
    Aut (Over.mk (ν ≫ (splitCameralCover X P π a).hom)))
  (hσ : ∀ g, (σ g).asIso.hom.left ≫ ν =
    ν ≫ (splitCameralAction X a π F α hπ g).asIso.hom.left)

include hσ in
/-- If the evaluation respects the deck translations, the evaluation in the
tautological frame transforms under the deck transformation of `g⁻¹` of the
base changed test by the Weyl action of `g` on characters. -/
theorem coverValue_deck (hev : ev.RespectsDeck δ F α hπ) (V : Over (family X A).left)
    (x : V ⟶ (centralizer X J₀ a).X)
    (g : SemidirectProduct R.weylGroup Θ (weylAction δ)) (m : M) :
    coverValue ev ν V x (Multiplicative.ofAdd ((weylLift δ g).weightEquiv m)) =
      Units.map (UnitRestriction.deckTest (σ g⁻¹).asIso.hom.left (Over.w _) V).appTop.hom.toMonoidHom
        (coverValue ev ν V x (Multiplicative.ofAdd m)) := by
  let d := UnitRestriction.deckTest (σ g⁻¹).asIso.hom.left (Over.w _) V
  have hw : (σ g⁻¹).asIso.hom.left ≫ (ν ≫ (splitCameralCover X P π a).hom) =
      ν ≫ (splitCameralCover X P π a).hom := Over.w _
  have hd : d ≫ (coverTest ν V).hom = (coverTest ν V).hom := by
    change d ≫ pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom) ≫
        (ν ≫ (splitCameralCover X P π a).hom) =
      pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom) ≫
        (ν ≫ (splitCameralCover X P π a).hom)
    exact (UnitRestriction.deckTest_snd_assoc _ _ V _).trans (congrArg (_ ≫ ·) hw)
  let D : coverTest ν V ⟶ coverTest ν V := Over.homMk d hd
  have h1 : D ≫ coverProj ν V = coverProj ν V :=
    Over.OverMorphism.ext (UnitRestriction.deckTest_fst (σ g⁻¹).asIso.hom.left (Over.w _) V)
  have h2 : RegularTorusFrame.ofLift ν (range_subset_regularOpen_top _) (D ≫ coverSheet ν V) =
      (coverFrame ν V).move F α hπ g :=
    RegularTorusFrame.ofLift_move ν (range_subset_regularOpen_top _) (coverSheet ν V) F α hπ
      (D ≫ coverSheet ν V) g (by
        change (d ≫ pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom)) ≫ ν =
          pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom) ≫ ν ≫ _
        exact (Category.assoc _ _ _).trans ((UnitRestriction.deckTest_snd_assoc
          (σ g⁻¹).asIso.hom.left (Over.w _) V ν).trans
          (congrArg (_ ≫ ·) (hσ g⁻¹))))
  have h4 : (coverFrame ν V).restrict ((Over.map a.left).map D) =
      (coverFrame ν V).move F α hπ g :=
    (RegularTorusFrame.ofLift_restrict ν (range_subset_regularOpen_top _) (coverSheet ν V) D
      (range_subset_regularOpen_top _)).symm.trans h2
  have e5 : D ≫ coverProj ν V ≫ x = coverProj ν V ≫ x := by rw [← Category.assoc, h1]
  calc coverValue ev ν V x (Multiplicative.ofAdd ((weylLift δ g).weightEquiv m))
      = ev.ev ((coverFrame ν V).move F α hπ g) (coverProj ν V ≫ x) (Multiplicative.ofAdd m) :=
        (hev (coverFrame ν V) g (coverProj ν V ≫ x) m).symm
    _ = ev.ev ((coverFrame ν V).restrict ((Over.map a.left).map D)) (D ≫ coverProj ν V ≫ x)
          (Multiplicative.ofAdd m) :=
        congrArg₂ (fun Fr y => ev.ev Fr y (Multiplicative.ofAdd m)) h4.symm e5.symm
    _ = _ := ev.natural (coverFrame ν V) D (coverProj ν V ≫ x) m

variable [IsAffineHom (ν ≫ (splitCameralCover X P π a).hom)] {R' : Type u} [CommRing R']
  (b₀ : Spec (CommRingCat.of R') ⟶ (family X A).left)

/-- The equivariant character of the cover algebra given by the evaluation of a
point in the tautological frame of the base changed algebra test. -/
def coverPoint (hev : ev.RespectsDeck δ F α hπ) (A' : CommAlgCat.{u} (CommRingCat.of R'))
    (x : algebraTest b₀ A' ⟶ (centralizer X J₀ a).X) :
    FixedWeil.points (coverAction (ν ≫ (splitCameralCover X P π a).hom) b₀ σ)
      (contragredient R.toPerfPair (cameralRepresentation δ)) A' :=
  ⟨(Units.map (tensorSections (isPullback_cover _ b₀) A').toRingHom.toMonoidHom).comp
      (coverValue ev ν (algebraTest b₀ A') x), by
    intro g m
    apply Units.ext
    change tensorSections (isPullback_cover _ b₀) A' (coverValue ev ν (algebraTest b₀ A') x
        (.ofAdd (contragredient R.toPerfPair (cameralRepresentation δ) g m))).val =
      FixedWeil.act (coverAction _ b₀ σ) A' g (tensorSections (isPullback_cover _ b₀) A'
        (coverValue ev ν (algebraTest b₀ A') x (.ofAdd m)).val)
    rw [contragredient_cameral_weight, coverValue_deck ev ν δ F α hπ σ hσ hev]
    exact tensorSections_deck (isPullback_cover _ b₀) σ (coverAction _ b₀ σ)
      (coverAction_spec _ b₀ σ) A' g _⟩

theorem coverPoint_apply (hev : ev.RespectsDeck δ F α hπ)
    (A' : CommAlgCat.{u} (CommRingCat.of R')) (x : algebraTest b₀ A' ⟶ (centralizer X J₀ a).X)
    (m : Multiplicative M) :
    Units.val ((coverPoint ev ν δ F α hπ σ hσ b₀ hev A' x).1 m) =
      tensorSections (isPullback_cover _ b₀) A' (coverValue ev ν (algebraTest b₀ A') x m).val :=
  rfl

end Point

section Inclusion

variable {Z' : Scheme.{u}} (incl : Z' ⟶ Z)

/-- The map of base changed tests induced by a map `incl` of schemes over the cover. -/
def coverInclusion (V : Over (family X A).left) : coverTest (incl ≫ ν) V ⟶ coverTest ν V :=
  Over.homMk (pullback.lift (pullback.fst V.hom ((incl ≫ ν) ≫ (splitCameralCover X P π a).hom))
      (pullback.snd V.hom ((incl ≫ ν) ≫ (splitCameralCover X P π a).hom) ≫ incl)
      (by rw [pullback.condition]; simp only [Category.assoc])) (by
    change pullback.lift _ _ _ ≫ pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom) ≫
        (ν ≫ (splitCameralCover X P π a).hom) =
      pullback.snd V.hom ((incl ≫ ν) ≫ (splitCameralCover X P π a).hom) ≫
        ((incl ≫ ν) ≫ (splitCameralCover X P π a).hom)
    rw [pullback.lift_snd_assoc]
    simp only [Category.assoc])

@[reassoc] theorem coverInclusion_fst (V : Over (family X A).left) :
    (coverInclusion ν incl V).left ≫ pullback.fst V.hom (ν ≫ (splitCameralCover X P π a).hom) =
      pullback.fst V.hom ((incl ≫ ν) ≫ (splitCameralCover X P π a).hom) :=
  pullback.lift_fst _ _ _

@[reassoc] theorem coverInclusion_snd (V : Over (family X A).left) :
    (coverInclusion ν incl V).left ≫ pullback.snd V.hom (ν ≫ (splitCameralCover X P π a).hom) =
      pullback.snd V.hom ((incl ≫ ν) ≫ (splitCameralCover X P π a).hom) ≫ incl :=
  pullback.lift_snd _ _ _

theorem coverInclusion_proj (V : Over (family X A).left) :
    coverInclusion ν incl V ≫ coverProj ν V = coverProj (incl ≫ ν) V :=
  Over.OverMorphism.ext (coverInclusion_fst ν incl V)

/-- The tautological frame of the composite is the restriction of the
tautological frame along the induced map of tests. -/
theorem coverFrame_comp (V : Over (family X A).left) :
    coverFrame (incl ≫ ν) V =
      (coverFrame ν V).restrict ((Over.map a.left).map (coverInclusion ν incl V)) := by
  refine Eq.trans ?_ (RegularTorusFrame.ofLift_restrict ν (range_subset_regularOpen_top _)
    (coverSheet ν V) (coverInclusion ν incl V) (range_subset_regularOpen_top _))
  have h : (coverInclusion ν incl V ≫ coverSheet ν V).left = (coverSheet (incl ≫ ν) V).left ≫ incl :=
    coverInclusion_snd ν incl V
  simp only [coverFrame, RegularTorusFrame.ofLift, h, Category.assoc]

/-- The evaluation in the tautological frame of the composite is the pullback
of the evaluation in the tautological frame along the induced map of tests. -/
theorem coverValue_comp (V : Over (family X A).left) (x : V ⟶ (centralizer X J₀ a).X)
    (m : Multiplicative M) :
    coverValue ev (incl ≫ ν) V x m =
      Units.map (coverInclusion ν incl V).left.appTop.hom.toMonoidHom (coverValue ev ν V x m) := by
  have e5 : coverInclusion ν incl V ≫ coverProj ν V ≫ x = coverProj (incl ≫ ν) V ≫ x := by
    rw [← Category.assoc, coverInclusion_proj]
  calc coverValue ev (incl ≫ ν) V x m
      = ev.ev ((coverFrame ν V).restrict ((Over.map a.left).map (coverInclusion ν incl V)))
          (coverInclusion ν incl V ≫ coverProj ν V ≫ x) (Multiplicative.ofAdd m.toAdd) :=
        congrArg₂ (fun Fr y => ev.ev Fr y m) (coverFrame_comp ν incl V) e5.symm
    _ = _ := ev.natural (coverFrame ν V) (coverInclusion ν incl V) (coverProj ν V ≫ x) m.toAdd

end Inclusion

end TorusEvaluation

namespace SplitComponent
open ComponentDeck

attribute [local instance] noeth

variable {B : Scheme.{u}} {X : Over B} {T C P : Over X.left} {H : GroupScheme X.left}
  {D : Type w} [Group D] {Λ : Type e} {M N : Type u} [AddCommGroup M] [AddCommGroup N]
  {R : RootDatum Λ M N} {δ : D →* R.Aut}
  {π : T ⟶ C} {F : DeckSections P H (weylAction δ)} {α : SchemeAction H T} {hπ : α.IsInvariant π}
  {k : Type u} [Field k] {s : Spec (.of k) ⟶ B} {a : Parameter X C (Over.mk s)}
  {t : Spec (.of k) ⟶ T.left} {r : Spec (.of k) ⟶ P.left}
  {L : Subgroup (SemidirectProduct R.weylGroup D (weylAction δ)) ×
       Subgroup (SemidirectProduct R.weylGroup D (weylAction δ))}

/-- On the pulled back marked component, the equivariant character of the
whole pulled back cover given by the evaluation of a point of the centralizer
restricts to the character of the corresponding point of the fixed torus `J♭`. -/
theorem coverPoint_restrict (A : SplitComponent X π F α hπ a t r L)
    (b₀ : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X (Over.mk s)).left)
    {I : Type d} [Fintype I] [Fintype L.2]
    {J K V : CommGroupScheme (family X (Over.mk s)).left}
    (E : UnitRestriction A.projection.left J) (U : PowerCoordinates J K I)
    (b : Module.Basis I ℤ N) (Q : PowerCoordinates K V L.2)
    {J₀ : CommGroupScheme C.left} (ev : TorusEvaluation X π P J₀ M a)
    [IsAffineHom A.projection.left] [IsAffineHom (A.ν ≫ (splitCameralCover X P π a).hom)]
    (hev : ev.RespectsDeck δ F α hπ) (A' : CommAlgCat.{u} (CommRingCat.of (PowerSeries k)))
    (x : algebraTest b₀ A' ⟶ (centralizer X J₀ a).X)
    (x' : (GroupScheme.affinePointFunctor
      ((CommGroupScheme.baseChange b₀).obj (Q.fixedGroup (A.fixedAction δ E U b))).toGrp).obj A')
    (hx : baseChangePointsEquiv b₀ _ ((algSpec (CommRingCat.of (PowerSeries k))).obj (op A')) x' ≫
        (CommGroupScheme.groupHom (Q.fixedInclusion (A.fixedAction δ E U b))).hom.hom =
      x ≫ (CommGroupScheme.groupHom
        (E.evaluationMap A.toSplit U ev fun i => R.toPerfPair.symm (b.coord i))).hom.hom)
    (m : Multiplicative M) :
    Algebra.TensorProduct.map (coverRestrict _ b₀ (discComponentMap A b₀)
        (discComponentMap_comp A b₀)) (AlgHom.id _ _)
        ((TorusEvaluation.coverPoint ev A.ν δ F α hπ A.τ A.comm b₀ hev A' x).1 m) =
      Units.val (((coverFixedPointIso A.projection.left b₀ A.deck E U b R.toPerfPair
        ((cameralRepresentation δ).comp L.2.subtype) Q).hom.app A' x' :
          FixedWeil.points (coverAction A.projection.left b₀ A.deck)
            (contragredient R.toPerfPair ((cameralRepresentation δ).comp L.2.subtype)) A').1 m) := by
  refine (tensorSections_coverRestrict (A.ν ≫ (splitCameralCover X P π a).hom) b₀
    A.projection.left (inclusion A.point) A' (discComponentMap_comp A b₀)
    (TorusEvaluation.coverInclusion A.ν (inclusion A.point) (algebraTest b₀ A')).left
    (TorusEvaluation.coverInclusion_fst A.ν (inclusion A.point) (algebraTest b₀ A'))
    (TorusEvaluation.coverInclusion_snd A.ν (inclusion A.point) (algebraTest b₀ A')) _).trans ?_
  have hc := TorusEvaluation.characterPoints_evaluationMap ev A.toSplit E U b (R := R)
    (algebraTest b₀ A') x
  have hv := TorusEvaluation.coverValue_comp ev A.ν (inclusion A.point) (algebraTest b₀ A') x m
  refine Eq.trans ?_ (congrArg (fun y => tensorSections (isPullback_cover A.projection.left b₀) A'
    (Units.val (characterPoints E U b R.toPerfPair (algebraTest b₀ A') y m))) hx).symm
  refine Eq.trans ?_ (congrArg (fun c => tensorSections (isPullback_cover A.projection.left b₀) A'
    (Units.val (c m))) hc).symm
  exact congrArg (fun y => tensorSections (isPullback_cover A.projection.left b₀) A'
    (Units.val y)) hv.symm

end SplitComponent

end Langlands.Ngo.Hitchin
