import Langlands.Ngo.Hitchin.KernelGluingLocalMaps

/-! # Naturality of the local reductions in the coefficient algebra -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin.KernelGluing

attribute [local instance] TwistBaseChange.action

section Generic
variable {S T U : Scheme.{u}} {G K : GroupScheme S}

/-- An equivariant map along a homomorphism is equivariant along any equal homomorphism. -/
def alongCast {φ ψ : G ⟶ K} (h : φ = ψ) {P : FppfTorsor G} {Q : FppfTorsor K}
    (i : Along φ P Q) : Along ψ P Q where
  hom := i.hom
  equivariant g p := by
    subst h
    exact i.equivariant g p

/-- A morphism of torsors is an equivariant map along the identity. -/
def alongOfHom {P Q : FppfTorsor G} (e : P ⟶ Q) : Along (𝟙 G) P Q where
  hom := e.iso.hom
  equivariant g p := by
    change (g • p) ≫ e.iso.hom = (g ≫ 𝟙 _) • (p ≫ e.iso.hom)
    rw [Category.comp_id]
    exact e.equivariant g p

/-- The base change of a homomorphism of group schemes commutes with the projections. -/
@[reassoc] lemma baseChange_map_fst (b : T ⟶ S) {G G' : GroupScheme S} (a : G ⟶ G') :
    ((GroupScheme.baseChange b).map a).hom.hom.left ≫ pullback.fst G'.X.hom b =
      pullback.fst G.X.hom b ≫ a.hom.hom.left :=
  pullback.lift_fst _ _ _

/-- Homomorphisms into a twice base-changed group scheme agree once their projections to
the original group scheme do. -/
lemma hom_ext_fst_fst (b₁ : T ⟶ S) (b₂ : U ⟶ T) (C : GroupScheme S) {M : GroupScheme U}
    {a a' : M ⟶ (GroupScheme.baseChange b₂).obj ((GroupScheme.baseChange b₁).obj C)}
    (h : a.hom.hom.left ≫ pullback.fst _ b₂ ≫ pullback.fst C.X.hom b₁ =
      a'.hom.hom.left ≫ pullback.fst _ b₂ ≫ pullback.fst C.X.hom b₁) : a = a' := by
  apply (cancel_mono (Descent.pullbackComparison b₁ b₂ (b₂ ≫ b₁) rfl C).hom).mp
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · simpa only [Grp.comp_hom_hom, Over.comp_left, Category.assoc,
      Descent.pullbackComparison_hom_fst] using h
  · exact (Over.w (a ≫ (Descent.pullbackComparison b₁ b₂ (b₂ ≫ b₁) rfl C).hom).hom.hom).trans
      (Over.w (a' ≫ (Descent.pullbackComparison b₁ b₂ (b₂ ≫ b₁) rfl C).hom).hom.hom).symm

end Generic

section Disc
variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))}
  {t : Spec (.of Ω) ⟶ Spec (.of k)} (d : FormalDisc X t) {A A' : CommAlgCat.{u} Ω} (f : A ⟶ A')
  {J H : CommGroupScheme (family X (Over.mk t)).left} (j : J ⟶ H)

/-- The map of families of curves induced by a map of coefficient algebras. -/
abbrev familyHom : family (Over.mk (projection X (Over.mk t))) (discTest A') ⟶
    family (Over.mk (projection X (Over.mk t))) (discTest A) :=
  (Over.pullback (projection X (Over.mk t))).map ((algSpec (CommRingCat.of Ω)).map f.op)

/-- The discs map compatibly into the families of curves. -/
@[reassoc] theorem familyMap_naturality :
    (discSpecMap (k := CommRingCat.of Ω) f).left ≫ d.familyMap A =
      d.familyMap A' ≫ (familyHom (X := X) (t := t) f).left := by
  apply pullback.hom_ext
  · have e1 : (familyHom (X := X) (t := t) f).left ≫
        pullback.fst (discTest A).hom (Over.mk (projection X (Over.mk t))).hom =
        pullback.fst (discTest A').hom (Over.mk (projection X (Over.mk t))).hom ≫
          ((algSpec (CommRingCat.of Ω)).map f.op).left := pullback.lift_fst _ _ _
    rw [Category.assoc, Category.assoc, e1, FormalDisc.familyMap, FormalDisc.familyMap,
      pullback.lift_fst, pullback.lift_fst_assoc]
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    change PowerSeries.map f.hom.toRingHom (PowerSeries.C a) = PowerSeries.C (f.hom a)
    rw [PowerSeries.map_C]
    rfl
  · have e2 : (familyHom (X := X) (t := t) f).left ≫
        pullback.snd (discTest A).hom (Over.mk (projection X (Over.mk t))).hom =
        pullback.snd (discTest A').hom (Over.mk (projection X (Over.mk t))).hom :=
      pullback.lift_snd _ _ _
    rw [Category.assoc, Category.assoc, e2]
    erw [FormalDisc.familyMap_snd, FormalDisc.familyMap_snd]
    rw [← Category.assoc, Over.w (discSpecMap (k := CommRingCat.of Ω) f)]

/-- The equivariant map of a local reduction, restricted along a map of coefficient
algebras, is an equivariant map for the restricted object of the stack kernel. -/
def alongMap (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (y : Framed (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    Along (d.groupComparison A J.toGrp).hom y.P (F.P.pullback (d.familyMap A)) →
      Along (d.groupComparison A' J.toGrp).hom (y.map f).P
        (((QuotientObject.reindex J.toGrp H.X (familyHom (X := X) (t := t) f)).obj F).P.pullback
          (d.familyMap A')) :=
  letI := kernelAction (Over.mk (projection X (Over.mk t))) j
  fun a =>
  let Dl := (discSpecMap (k := CommRingCat.of Ω) f).left
  let G₀ := (GroupScheme.baseChange d.map).obj J.toGrp
  let GA := (GroupScheme.baseChange (famMap X t A)).obj J.toGrp
  let pcD := Descent.pullbackComparison (discSpec (k := CommRingCat.of Ω) A).hom Dl
    (discSpec (k := CommRingCat.of Ω) A').hom (Over.w (discSpecMap (k := CommRingCat.of Ω) f)) G₀
  let pc1 := Descent.pullbackComparison (d.familyMap A) Dl (Dl ≫ d.familyMap A) rfl GA
  let sq : d.familyMap A' ≫ (familyHom (X := X) (t := t) f).left = Dl ≫ d.familyMap A :=
    (familyMap_naturality d f).symm
  let pc2 := Descent.pullbackComparison (familyHom (X := X) (t := t) f).left (d.familyMap A')
    (Dl ≫ d.familyMap A) sq GA
  let gφ := FppfTorsor.groupComparison J.toGrp (familyHom (X := X) (t := t) f)
  let Pφ := F.P.pullback (familyHom (X := X) (t := t) f).left
  let s1 := (a.pullback Dl).changeGroup pcD pc1
    (pcD.inv ≫ (GroupScheme.baseChange Dl).map (d.groupComparison A J.toGrp).hom ≫ pc1.hom)
    (by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id])
  let s2 := alongOfHom (F.P.pullbackComparison (d.familyMap A) Dl (Dl ≫ d.familyMap A) rfl)
  let s3 := alongOfHom
    (F.P.pullbackComparison (familyHom (X := X) (t := t) f).left (d.familyMap A')
      (Dl ≫ d.familyMap A) sq).symm
  let s4 := (Along.id (Pφ.pullback (d.familyMap A'))).changeGroup pc2
    ((GroupScheme.baseChange (d.familyMap A')).mapIso gφ)
    (pc2.inv ≫ (GroupScheme.baseChange (d.familyMap A')).map gφ.hom) (by
      rw [Category.comp_id, Category.assoc, Functor.mapIso_inv, ← Functor.map_comp,
        Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id])
  let s5 := alongOfHom (Pφ.changeGroupPullback gφ (d.familyMap A')).symm
  alongCast (by
    apply hom_ext_fst_fst (famMap X t A') (d.familyMap A') J.toGrp
    simp only [pcD, pc1, pc2, gφ, GA, G₀, Dl, FormalDisc.groupComparison, Grp.comp_hom_hom,
      Grp.id_hom_hom, Functor.map_comp, Over.comp_left, Over.id_left, Category.assoc,
      Category.id_comp, Iso.trans_hom, Iso.symm_hom, Descent.pullbackComparison_hom_fst,
      Descent.pullbackComparison_hom_fst_assoc, Descent.pullbackComparison_inv_fst,
      Descent.pullbackComparison_inv_fst_assoc, baseChange_map_fst_assoc])
    ((((s1.comp s2).comp s3).comp s4).comp s5)

/-- The restricted equivariant map, projected to the original torsor. -/
theorem alongMap_fst (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (y : Framed (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    ∀ (a : Along (d.groupComparison A J.toGrp).hom y.P (F.P.pullback (d.familyMap A))),
      (alongMap d f j F y a).hom.left ≫
          pullback.fst ((QuotientObject.reindex J.toGrp H.X (familyHom (X := X) (t := t) f)).obj
            F).P.X.hom (d.familyMap A') ≫
          pullback.fst F.P.X.hom (familyHom (X := X) (t := t) f).left =
        pullback.fst y.P.X.hom (discSpecMap (k := CommRingCat.of Ω) f).left ≫ a.hom.left ≫
          pullback.fst F.P.X.hom (d.familyMap A) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  intro a
  have e3 := F.P.pullbackComparison_inv_fst (familyHom (X := X) (t := t) f).left (d.familyMap A')
    ((discSpecMap (k := CommRingCat.of Ω) f).left ≫ d.familyMap A) (familyMap_naturality d f).symm
  have e2 := F.P.pullbackComparison_hom_fst (d.familyMap A)
    (discSpecMap (k := CommRingCat.of Ω) f).left _ rfl
  have e1 : ((Over.pullback (discSpecMap (k := CommRingCat.of Ω) f).left).map a.hom).left ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ a.hom.left := pullback.lift_fst _ _ _
  dsimp only [alongMap, alongCast, alongOfHom, Along.comp, Along.changeGroup, Along.pullback,
    Along.id]
  simp only [Over.comp_left, Over.id_left, Category.assoc]
  refine (congrArg (fun x =>
    Over.Hom.left ((Over.pullback (discSpecMap (k := CommRingCat.of Ω) f).left).map a.hom) ≫ x)
    (?_ : _ = pullback.fst (F.P.pullback (d.familyMap A)).X.hom
      (discSpecMap (k := CommRingCat.of Ω) f).left ≫ pullback.fst F.P.X.hom (d.familyMap A))).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e1).trans (Category.assoc _ _ _)))
  refine (congrArg (fun x => _ ≫ x) ?_).trans e2
  refine (congrArg (fun x => _ ≫ x) ?_).trans e3
  exact (Category.id_comp _).trans (Category.id_comp _)

/-- The restricted equivariant map sends the restricted frame to the unit. -/
theorem alongMap_frame (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A))
    (y : Framed (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) A) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    ∀ (a : Along (d.groupComparison A J.toGrp).hom y.P (F.P.pullback (d.familyMap A))),
    y.frame.left ≫ a.hom.left ≫ pullback.fst F.P.X.hom (d.familyMap A) ≫ F.a.hom.left ≫
        pullback.fst H.toGrp.X.hom (famMap X t A) =
      (puncture (k := CommRingCat.of Ω) A).left ≫ (discSpec (k := CommRingCat.of Ω) A).hom ≫
        d.map ≫ (η[H.toGrp.X] : 𝟙_ (Over (family X (Over.mk t)).left) ⟶ H.toGrp.X).left →
    (Framed.map (k := CommRingCat.of Ω) f y).frame.left ≫ (alongMap d f j F y a).hom.left ≫
        pullback.fst ((QuotientObject.reindex J.toGrp H.X (familyHom (X := X) (t := t) f)).obj
          F).P.X.hom (d.familyMap A') ≫
        ((QuotientObject.reindex J.toGrp H.X (familyHom (X := X) (t := t) f)).obj F).a.hom.left ≫
        pullback.fst H.toGrp.X.hom (famMap X t A') =
      (puncture (k := CommRingCat.of Ω) A').left ≫ (discSpec (k := CommRingCat.of Ω) A').hom ≫
        d.map ≫ (η[H.toGrp.X] : 𝟙_ (Over (family X (Over.mk t)).left) ⟶ H.toGrp.X).left := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  intro a h
  have r1 : ((QuotientObject.reindex J.toGrp H.X (familyHom (X := X) (t := t) f)).obj
        F).a.hom.left ≫ pullback.fst H.toGrp.X.hom (famMap X t A') =
      pullback.fst F.P.X.hom (familyHom (X := X) (t := t) f).left ≫ F.a.hom.left ≫
        pullback.fst H.toGrp.X.hom (famMap X t A) :=
    QuotientObject.restrict_fst J.toGrp H.X (familyHom (X := X) (t := t) f) F
  rw [r1]
  have k1 := reassoc_of% (alongMap_fst d f j F y a)
  refine (congrArg (fun x => _ ≫ x) (k1 _)).trans ?_
  refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
    (Framed.map_frame_fst (k := CommRingCat.of Ω) f y)).trans (Category.assoc _ _ _))).trans ?_
  refine (congrArg (fun x => _ ≫ x) h).trans ?_
  rw [← Over.w (discSpecMap (k := CommRingCat.of Ω) f)]
  simp only [Category.assoc]
  rw [puncture_naturality_assoc]

/-- The class of the local reduction is natural in the coefficient algebra. -/
theorem mapGrassmannian_discFramed [Flat J.toGrp.X.hom] [LocallyOfFinitePresentation J.toGrp.X.hom]
    (hP : PuncturedIso d A j) (hP' : PuncturedIso d A' j)
    (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) :
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    mapGrassmannian (k := CommRingCat.of Ω) ((GroupScheme.baseChange d.map).obj J.toGrp) f
        (Quotient.mk _ (discFramed d A j hP (restrictDisc d A j F))) =
      Quotient.mk _ (discFramed d A' j hP' (restrictDisc d A' j
        ((QuotientObject.reindex J.toGrp H.X (familyHom (X := X) (t := t) f)).obj F))) := by
  let := kernelAction (Over.mk (projection X (Over.mk t))) j
  obtain ⟨y, a, hy, h⟩ := isDiscReduction_restrict d A j hP F
  rw [← hy]
  exact Quotient.sound (rel_discFramed_of_along d A' j hP' _ (Framed.map (k := CommRingCat.of Ω) f y)
    (alongMap d f j F y a) (alongMap_frame d f j F y a h))

theorem picardKernel_map_mk (F : picardKernelFiber (Over.mk (projection X (Over.mk t))) j (discTest A)) :
    (picardKernel (Over.mk (X := Spec (.of Ω)) (projection X (Over.mk t))) j).map
      ((algSpec (CommRingCat.of Ω)).map f.op).op (Quotient.mk _ F) =
    letI := kernelAction (Over.mk (projection X (Over.mk t))) j
    Quotient.mk _ ((QuotientObject.reindex J.toGrp H.X (familyHom (X := X) (t := t) f)).obj F) :=
  rfl

end Disc

end Langlands.Ngo.Hitchin.KernelGluing
