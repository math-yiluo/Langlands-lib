import Langlands.AlgebraicGeometry.EtaleRelationBaseChange

/-! # Pulling back étale quotients by open relations -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry.EtaleDirectImage Langlands.Shimura.Coefficients

universe u

namespace Langlands.AlgebraicGeometry.EtaleRelationQuotient

variable {X Y : Scheme.{u}} {M : Type u} [AddCommGroup M]

private abbrev Reps (M : Type u) [AddCommGroup M]
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) :=
  (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M) ⟶ F.obj

variable {F H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}

private def reps (q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F) :
    Reps M F := toSheafify X.smallEtaleTopology _ ≫ q.hom

private def Kills (N : X → AddSubgroup M) (t : Reps M F) : Prop :=
  ∀ U : X.Etale, common N U ≤ (t.app (op U)).hom.ker

private def Universal (N : X → AddSubgroup M)
    (q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F) : Prop :=
  Kills N (reps q) ∧ ∀ (H : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (t : Reps M H),
    Kills N t → ∃! a : F ⟶ H, reps q ≫ a.hom = t

private lemma factor_surjection {A B C : AddCommGrpCat.{u}} (p : A ⟶ B) (t : A ⟶ C)
    (hp : Function.Surjective p) (h : p.hom.ker ≤ t.hom.ker) : ∃ a : B ⟶ C, p ≫ a = t := by
  let e := p.hom.liftOfSurjective (G₃ := C) hp
  exact ⟨AddCommGrpCat.ofHom (e ⟨t.hom, h⟩),
    AddCommGrpCat.hom_ext (congrArg Subtype.val (e.symm_apply_apply ⟨t.hom, h⟩))⟩

private lemma empty_eq_zero (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u})
    (U : X.Etale) (h : ¬ Nonempty U.left) (t : AddCommGrpCat.of M ⟶ F.obj.obj (op U)) :
    t = 0 := by
  let f : ∀ _ : Empty, U ⟶ U := fun _ => 𝟙 _
  refine F.property.hom_ext_ofArrows (X := fun _ : Empty => U) f ?_ (fun i => i.elim)
  rw [Scheme.ofArrows_mem_smallEtaleTopology_iff]
  exact Set.eq_univ_of_forall fun x => (h ⟨x⟩).elim

private lemma kills_comp {N : X → AddSubgroup M} {t : Reps M F} (ht : Kills N t)
    (a : F ⟶ H) : Kills N (t ≫ a.hom) := by
  intro U m hm
  change (a.hom.app (op U)).hom ((t.app (op U)).hom m) = 0
  rw [AddMonoidHom.mem_ker.mp (ht U hm), map_zero]

/-- Sheafify a pointwise surjection with the prescribed kernels. An empty étale
object imposes no kernel condition since every sheaf has only the zero section there. -/
private lemma universal_of_surjective (N : X → AddSubgroup M)
    {P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}}
    (p : (Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M) ⟶ P)
    (hp : ∀ U, Function.Surjective (p.app U))
    (hk : ∀ U : X.Etale, Nonempty U.left → (p.app (op U)).hom.ker = common N U) :
    Universal N ((presheafToSheaf X.smallEtaleTopology _).map p) := by
  have he : reps ((presheafToSheaf X.smallEtaleTopology _).map p) =
      p ≫ toSheafify X.smallEtaleTopology P := (toSheafify_naturality _ p).symm
  have : ∀ U, Epi (p.app U) := fun U => (AddCommGrpCat.epi_iff_surjective _).2 (hp U)
  have : Epi p := NatTrans.epi_of_epi_app p
  unfold Universal
  rw [he]
  constructor
  · intro U
    by_cases hu : Nonempty U.left
    · rw [← hk U hu]
      intro m hm
      change ((toSheafify X.smallEtaleTopology P).app (op U)).hom ((p.app (op U)).hom m) = 0
      rw [AddMonoidHom.mem_ker.mp hm, map_zero]
    · rw [empty_eq_zero ((presheafToSheaf X.smallEtaleTopology _).obj P) U hu
        ((p ≫ toSheafify X.smallEtaleTopology P).app (op U))]
      exact fun _ _ => rfl
  intro H t ht
  have lifts (U : X.Etaleᵒᵖ) : ∃ a : P.obj U ⟶ H.obj.obj U, p.app U ≫ a = t.app U := by
    apply factor_surjection _ _ (hp U)
    by_cases hu : Nonempty U.unop.left
    · rw [hk U.unop hu]
      exact ht U.unop
    · rw [empty_eq_zero H U.unop hu (t.app U)]
      exact fun _ _ => rfl
  choose a ha using lifts
  let b : P ⟶ H.obj := {
    app := a
    naturality := by
      intro U V i
      apply (cancel_epi (p.app U)).mp
      rw [← Category.assoc, ← p.naturality, Category.assoc, ha, ← Category.assoc, ha,
        t.naturality] }
  have hb : p ≫ b = t := NatTrans.ext (funext ha)
  refine ⟨⟨sheafifyLift X.smallEtaleTopology b H.property⟩, ?_, ?_⟩
  · change (_ ≫ _) ≫ sheafifyLift _ b H.property = t
    rw [Category.assoc, toSheafify_sheafifyLift, hb]
  · intro c hc
    apply Sheaf.hom_ext
    apply sheafify_hom_ext _ _ _ H.property
    apply (cancel_epi p).mp
    rw [← Category.assoc, hc, toSheafify_sheafifyLift, hb]

private lemma universal_projection (N : X → AddSubgroup M) : Universal N (projection N) := by
  refine universal_of_surjective N (project N) (fun U =>
    QuotientAddGroup.mk'_surjective (common N U.unop)) ?_
  exact fun U _ => QuotientAddGroup.ker_mk' (common N U)

private lemma universal_constant (N : X → AddSubgroup M) (A : AddSubgroup M)
    (h : ∀ x, N x = A) : Universal N (constantProjection X A) := by
  refine universal_of_surjective N ((Functor.const X.Etaleᵒᵖ).map
    (AddCommGrpCat.ofHom (QuotientAddGroup.mk' A))) (fun _ =>
      QuotientAddGroup.mk'_surjective A) ?_
  intro U hU
  change (QuotientAddGroup.mk' A).ker = common N U
  simp [QuotientAddGroup.ker_mk', common, h]

private lemma restrict_reps (t : Reps M F) {U V : X.Etale} (i : V ⟶ U) :
    t.app (op U) ≫ F.obj.map i.op = t.app (op V) := by
  exact (t.naturality i.op).symm.trans (Category.id_comp _)

variable (f : Y ⟶ X) {T : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}

/-- Evaluate representatives on the base changes of the test objects. -/
private def pushReps (t : Reps M T) : Reps M ((directImage f _).obj T) :=
  Functor.whiskerLeft (etaleObjectPullback f).op t

private def fromTerminal {U : X.Etale} (h : IsTerminal U)
    (r : AddCommGrpCat.of M ⟶ F.obj.obj (op U)) : Reps M F where
  app V := r ≫ F.obj.map (h.from V.unop).op
  naturality V W i := by
    refine (Category.id_comp _).trans ?_
    rw [Category.assoc, ← F.obj.map_comp]
    exact congrArg (fun j => r ≫ F.obj.map j) (Quiver.Hom.unop_inj (h.hom_ext _ _))

/-- Representatives are determined by their value at a terminal object,
and geometric base change preserves that object. -/
private lemma push_bijective : Function.Bijective (pushReps (M := M) (T := T) f) := by
  let U : X.Etale := MorphismProperty.Over.mk ⊤ (𝟙 X) (inferInstance : Etale (𝟙 X))
  have : MorphismProperty.ContainsIdentities @Etale.{u} :=
    ⟨fun Z => inferInstanceAs (Etale (𝟙 Z))⟩
  have hX : IsTerminal U := MorphismProperty.Over.mkIdTerminal (@Etale) X
  have hY : IsTerminal ((etaleObjectPullback f).obj U) :=
    hX.isTerminalObj (etaleObjectPullback f) U
  constructor
  · intro s t h
    have he : s.app (op ((etaleObjectPullback f).obj U)) =
        t.app (op ((etaleObjectPullback f).obj U)) := NatTrans.congr_app h (op U)
    apply NatTrans.ext
    funext V
    rw [← restrict_reps s (hY.from V.unop), ← restrict_reps t (hY.from V.unop), he]
  · intro s
    let t : Reps M T := fromTerminal hY (s.app (op U))
    refine ⟨t, NatTrans.ext ?_⟩
    funext V
    change s.app (op U) ≫ T.obj.map (hY.from ((etaleObjectPullback f).obj V.unop)).op = _
    rw [hY.hom_ext (hY.from _) ((etaleObjectPullback f).map (hX.from V.unop))]
    exact restrict_reps s (hX.from V.unop)

/-- A relation on a test over `Y` comes from one on a test over `X`.
Use its open locus as the test over `X`. -/
private lemma open_test {N : X → AddSubgroup M} (hN : OpenRelations N)
    (V : Y.Etale) {m : M} (hm : m ∈ common (N ∘ f) V) :
    ∃ U : X.Etale, m ∈ common N U ∧ Nonempty (V ⟶ (etaleObjectPullback f).obj U) := by
  let W : X.Opens := ⟨{x | m ∈ N x}, hN m⟩
  let U : X.Etale := MorphismProperty.Over.mk ⊤ W.ι (inferInstance : Etale W.ι)
  have hw : Set.range (V.hom ≫ f) ⊆ Set.range W.ι := by
    rw [W.range_ι]
    rintro _ ⟨v, rfl⟩
    exact AddSubgroup.mem_iInf.mp hm v
  refine ⟨U, AddSubgroup.mem_iInf.mpr ?_, ?_⟩
  · intro u
    have hu : W.ι u ∈ Set.range W.ι := ⟨u, rfl⟩
    rw [W.range_ι] at hu
    exact hu
  · let g := IsOpenImmersion.lift W.ι (V.hom ≫ f) hw
    have hg : g ≫ U.hom = V.hom ≫ f := IsOpenImmersion.lift_fac _ _ hw
    exact ⟨MorphismProperty.Over.homMk (pullback.lift g V.hom hg)
      (pullback.lift_snd _ _ _)⟩

private lemma kills_push_iff {N : X → AddSubgroup M} (hN : OpenRelations N)
    (t : Reps M T) : Kills N (pushReps f t) ↔ Kills (N ∘ f) t := by
  constructor
  · intro h V m hm
    obtain ⟨U, hU, ⟨i⟩⟩ := open_test f hN V hm
    have he : (t.app (op ((etaleObjectPullback f).obj U))).hom m = 0 := h U hU
    rw [← restrict_reps t i]
    change (T.obj.map i.op).hom ((t.app (op ((etaleObjectPullback f).obj U))).hom m) = 0
    rw [he, map_zero]
  · intro h U
    refine le_trans ?_ (h ((etaleObjectPullback f).obj U))
    apply le_iInf
    change ∀ y : (pullback U.hom f : Scheme.{u}), common N U ≤ N (f (pullback.snd U.hom f y))
    intro y
    have e := iInf_le (fun u : U.left => N (U.hom u)) (pullback.fst U.hom f y)
    rw [← Scheme.Hom.comp_apply, pullback.condition] at e
    exact e

private lemma inverse_of_universal {N : X → AddSubgroup M} (hN : OpenRelations N)
    {q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F}
    {r : (constantSheaf Y.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ T}
    (hq : Universal N q) (hr : Universal (N ∘ f) r) : IsInverseImage f q r := by
  obtain ⟨η, hη, _⟩ := hq.2 _ _ ((kills_push_iff f hN (reps r)).2 hr.1)
  refine ⟨η, fun U => NatTrans.congr_app hη (op U), ?_⟩
  intro H a
  have ha := kills_comp hq.1 a
  obtain ⟨t, ht⟩ := (push_bijective (M := M) (T := H) f).surjective (reps q ≫ a.hom)
  have hkill : Kills (N ∘ f) t := (kills_push_iff f hN t).1 (ht.symm ▸ ha)
  have eqn (b : T ⟶ H) :
      reps q ≫ (η ≫ (directImage f _).map b).hom = pushReps f (reps r ≫ b.hom) := by
    change reps q ≫ η.hom ≫ ((directImage f _).map b).hom = _
    rw [← Category.assoc, hη]
    rfl
  obtain ⟨b, hb, uniq⟩ := hr.2 H t hkill
  refine ⟨b, ?_, ?_⟩
  · apply (hq.2 _ _ ha).unique _ rfl
    rw [eqn, hb, ht]
  · intro c hc
    apply uniq
    apply (push_bijective f).injective
    rw [← eqn, hc, ht]

end Langlands.AlgebraicGeometry.EtaleRelationQuotient

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient

/-- The quotient by open relations commutes with arbitrary inverse image,
including the constant quotient description where the relations are fixed. -/
theorem etaleRelationBaseChange : EtaleRelationBaseChangeStatement.{u} := by
  intro X Y f M _ N hN
  exact ⟨inverse_of_universal f hN (universal_projection N) (universal_projection _),
    fun A hA => inverse_of_universal f hN (universal_projection N)
      (universal_constant (N ∘ f) A hA)⟩

end Langlands.AlgebraicGeometry
