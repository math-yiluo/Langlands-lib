import Langlands.GroupScheme.Loop.SequenceLoops
import Langlands.GroupScheme.Loop.CosetComparisonProof
import Langlands.GroupScheme.Dynamic.Uniqueness

/-! # Sections on a sequence of discs -/

noncomputable section

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.GroupScheme.Loop
open Langlands.IndSchemePresentation

namespace SequenceLoops

variable (K : Type u) [Field K]

private abbrev proj (i : ℕ) : CommRingCat.of (PowerSeries (ℕ → K)) ⟶
    CommRingCat.of (PowerSeries K) :=
  CommRingCat.ofHom (PowerSeries.map (sequenceEval K i).hom.toRingHom)

private def coord : PowerSeries (ℕ → K) →+* (ℕ → PowerSeries K) :=
  RingHom.pi (f := fun _ : ℕ => PowerSeries K) fun i => (proj K i).hom

private theorem coord_bijective : Function.Bijective (coord K) := by
  have h (x : PowerSeries (ℕ → K)) (n i : ℕ) :
      PowerSeries.coeff n (coord K x i) = PowerSeries.coeff n x i := by
    change PowerSeries.coeff n (PowerSeries.map (sequenceEval K i).hom.toRingHom x) = _
    rw [PowerSeries.coeff_map]
    rfl
  constructor
  · intro x y e
    apply PowerSeries.ext
    intro n
    funext i
    rw [← h, ← h, e]
  · intro f
    refine ⟨PowerSeries.mk (fun n i => PowerSeries.coeff n (f i)), ?_⟩
    funext i
    apply PowerSeries.ext
    intro n
    rw [h, PowerSeries.coeff_mk]

private theorem assemble {Y : Scheme.{u}} [IsAffine Y]
    (x : ℕ → (Spec (CommRingCat.of (PowerSeries K)) ⟶ Y)) :
    ∃ p : Spec (CommRingCat.of (PowerSeries (ℕ → K))) ⟶ Y,
      ∀ i, Spec.map (proj K i) ≫ p = x i := by
  let e := RingEquiv.ofBijective (coord K) (coord_bijective K)
  let f := RingHom.pi (f := fun _ : ℕ => PowerSeries K)
    fun i => (Spec.preimage (x i ≫ Y.isoSpec.hom)).hom
  let a := CommRingCat.ofHom (e.symm.toRingHom.comp f)
  refine ⟨Spec.map a ≫ Y.isoSpec.inv, fun i => ?_⟩
  have ha : a ≫ proj K i = Spec.preimage (x i ≫ Y.isoSpec.hom) := by
    ext z : 2
    exact congrFun (e.apply_symm_apply (f z)) i
  rw [← Category.assoc, ← Spec.map_comp, ha, Spec.map_preimage, Category.assoc,
    Y.isoSpec.hom_inv_id, Category.comp_id]

private theorem coord_ext {Y : Scheme.{u}} [IsAffine Y]
    (f g : Spec (CommRingCat.of (PowerSeries (ℕ → K))) ⟶ Y)
    (h : ∀ i, Spec.map (proj K i) ≫ f = Spec.map (proj K i) ≫ g) : f = g := by
  rw [← cancel_mono Y.isoSpec.hom]
  suffices Spec.preimage (f ≫ Y.isoSpec.hom) = Spec.preimage (g ≫ Y.isoSpec.hom) by
    simpa only [Spec.map_preimage] using congrArg Spec.map this
  ext z : 2
  apply (coord_bijective K).1
  funext i
  have e : Spec.preimage (f ≫ Y.isoSpec.hom) ≫ proj K i =
      Spec.preimage (g ≫ Y.isoSpec.hom) ≫ proj K i := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, Spec.map_preimage, Spec.map_preimage,
      ← Category.assoc, h, Category.assoc]
  exact congr($(e).hom z)

private theorem disc_assemble {Y : Scheme.{u}} [IsAffine Y]
    (x : ℕ → ((discSpec (k := CommRingCat.of K) (CommAlgCat.of K K)).left ⟶ Y)) :
    ∃ p : (discSpec (k := CommRingCat.of K) (CommAlgCat.of K (ℕ → K))).left ⟶ Y,
      ∀ i, (discSpecMap (k := CommRingCat.of K) (sequenceEval K i)).left ≫ p = x i :=
  assemble K x

private theorem disc_ext {Y : Scheme.{u}} [IsAffine Y]
    (f g : (discSpec (k := CommRingCat.of K) (CommAlgCat.of K (ℕ → K))).left ⟶ Y)
    (h : ∀ i, (discSpecMap (k := CommRingCat.of K) (sequenceEval K i)).left ≫ f =
      (discSpecMap (k := CommRingCat.of K) (sequenceEval K i)).left ≫ g) : f = g :=
  coord_ext K f g h

variable (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) [IsAffineHom G.X.hom]

private theorem positive_surjective :
    Function.Surjective (fun g :
      (positive (k := CommRingCat.of K) G).obj (CommAlgCat.of K (ℕ → K)) =>
      fun i : ℕ => (positive (k := CommRingCat.of K) G).map (sequenceEval K i) g :
        (positive (k := CommRingCat.of K) G).obj (CommAlgCat.of K (ℕ → K)) →
          ℕ → (positive (k := CommRingCat.of K) G).obj (CommAlgCat.of K K)) := by
  intro x
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let y : ℕ → (discSpec (k := CommRingCat.of K) (CommAlgCat.of K K) ⟶ G.X) := x
  obtain ⟨p, hp⟩ := disc_assemble K (fun i => (y i).left)
  have hw : p ≫ G.X.hom = (discSpec (k := CommRingCat.of K) (CommAlgCat.of K (ℕ → K))).hom := by
    apply disc_ext K
    intro i
    rw [← Category.assoc, hp]
    exact (Over.w (y i)).trans
      (Over.w (discSpecMap (k := CommRingCat.of K) (sequenceEval K i))).symm
  refine ⟨Over.homMk p hw, ?_⟩
  funext i
  change discSpecMap (k := CommRingCat.of K) (sequenceEval K i) ≫ Over.homMk p hw = y i
  exact Over.OverMorphism.ext (hp i)

section Torsor
variable [Smooth G.X.hom] [IsAlgClosed K]

set_option maxHeartbeats 500000 in
private theorem torsor_section (x : Framed (k := CommRingCat.of K) G (CommAlgCat.of K (ℕ → K))) :
    Nonempty (Over.mk (𝟙 (discSpec (k := CommRingCat.of K) (CommAlgCat.of K (ℕ → K))).left) ⟶
      x.P.X) := by
  have : IsAffineHom (discGroup (k := CommRingCat.of K) G (CommAlgCat.of K (ℕ → K))).X.hom := by
    change IsAffineHom (pullback.snd G.X.hom
      (discSpec (k := CommRingCat.of K) (CommAlgCat.of K (ℕ → K))).hom)
    set_option backward.isDefEq.respectTransparency false in
      exact MorphismProperty.pullback_snd _ _ ‹IsAffineHom G.X.hom›
  have : IsAffineHom x.P.X.hom := x.P.affine
  have : IsAffine (discSpec (k := CommRingCat.of K) (CommAlgCat.of K (ℕ → K))).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries (ℕ → K)))))
  have : IsAffine x.P.X.left := isAffine_of_isAffineHom x.P.X.hom
  have h (i : ℕ) : ∃ p : (discSpec (k := CommRingCat.of K) (CommAlgCat.of K K)).left ⟶ x.P.X.left,
      p ≫ x.P.X.hom = (discSpecMap (k := CommRingCat.of K) (sequenceEval K i)).left := by
    let f := sequenceEval K i
    have hs := (fieldCosetComparison (k := CommRingCat.of K) G K (.inl inferInstance)).2
    obtain ⟨s⟩ := ((cosetImage (k := CommRingCat.of K) G (CommAlgCat.of K K)).2 (x.map f)).mp (hs _)
    let d := (discSpecMap (k := CommRingCat.of K) f).left
    let t : (discSpec (k := CommRingCat.of K) (CommAlgCat.of K K)).left ⟶
        pullback x.P.X.hom d := s.left
    have ht : t ≫ pullback.snd x.P.X.hom d = 𝟙 _ := Over.w s
    refine ⟨t ≫ pullback.fst x.P.X.hom d, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, ht, Category.id_comp]
  choose q hq using h
  obtain ⟨p, hp⟩ := disc_assemble K q
  refine ⟨Over.homMk p ?_⟩
  change p ≫ x.P.X.hom = 𝟙 _
  apply disc_ext K
  intro i
  rw [← Category.assoc, hp, hq, Category.comp_id]

end Torsor

private theorem closed_of_projections {A B : CommRingCat.{u}} (π : ℕ → (A ⟶ B))
    (hinj : ∀ a b : A, (∀ i, π i a = π i b) → a = b)
    {Y : Scheme.{u}} (j : Y ⟶ Spec A) [IsClosedImmersion j]
    (h : ∀ i, ∃ t : Spec B ⟶ Y, t ≫ j = Spec.map (π i)) : IsIso j := by
  have : IsAffine Y := isAffine_of_isAffineHom j
  let a := Spec.preimage (Y.isoSpec.inv ≫ j)
  have ha : Function.Injective a := by
    intro x y e
    apply hinj
    intro i
    obtain ⟨t, ht⟩ := h i
    have eq : a ≫ Spec.preimage (t ≫ Y.isoSpec.hom) = π i := by
      apply Spec.map_injective
      dsimp only [a]
      rw [Spec.map_comp, Spec.map_preimage, Spec.map_preimage, Category.assoc,
        Iso.hom_inv_id_assoc, ht]
    rw [← eq, CommRingCat.comp_apply, CommRingCat.comp_apply, e]
  have hd := isSchemeTheoreticallyDominant_specMap ha
  dsimp only [a] at hd
  rw [Spec.map_preimage] at hd
  apply IsClosedImmersion.isIso_iff_ker_eq_bot.mpr
  refine le_bot_iff.mp ((Scheme.Hom.le_ker_comp Y.isoSpec.inv j).trans ?_)
  rw [Scheme.Hom.ker_eq_bot]

private abbrev puncturedProj (i : ℕ) : CommRingCat.of (LaurentSeries (ℕ → K)) ⟶
    CommRingCat.of (LaurentSeries K) :=
  CommRingCat.ofHom (laurentMap (k := CommRingCat.of K) (sequenceEval K i))

private theorem laurent_injective (x y : LaurentSeries (ℕ → K))
    (h : ∀ i, puncturedProj K i x = puncturedProj K i y) : x = y := by
  apply HahnSeries.ext
  funext n i
  exact congrArg (fun z : LaurentSeries K => z.coeff n) (h i)

private theorem punctured_ext (V : Over (Spec (CommRingCat.of (PowerSeries K))))
    [IsSeparated V.hom]
    (f g : puncturedSpec (k := CommRingCat.of K) (CommAlgCat.of K (ℕ → K)) ⟶ V)
    (h : ∀ i, puncturedSpecMap (k := CommRingCat.of K) (sequenceEval K i) ≫ f =
        puncturedSpecMap (k := CommRingCat.of K) (sequenceEval K i) ≫ g) : f = g := by
  have : IsIso (equalizer.ι f g).left := by
    have hcl : IsClosedImmersion (equalizer.ι f g).left := inferInstance
    refine @closed_of_projections _ _ (puncturedProj K) (laurent_injective K) _
      (equalizer.ι f g).left hcl ?_
    intro i
    refine ⟨(equalizer.lift _ (h i)).left, ?_⟩
    exact congr($(equalizer.lift_ι _ (h i)).left)
  apply Over.OverMorphism.ext
  rw [← cancel_epi (equalizer.ι f g).left]
  exact congr($(equalizer.condition f g).left)

end SequenceLoops

theorem sequenceLoops : SequenceLoopsStatement.{u} := by
  intro K hK hk
  dsimp only
  refine ⟨?_, SequenceLoops.punctured_ext K⟩
  intro G hs ha
  let R := CommAlgCat.of K (ℕ → K)
  have h := cosetImage (k := CommRingCat.of K) G R
  refine ⟨⟨h.1, ?_⟩, SequenceLoops.positive_surjective K G⟩
  intro z
  refine Quotient.inductionOn z ?_
  intro x
  exact (h.2 x).mpr (SequenceLoops.torsor_section K G x)

end Langlands.GroupScheme.Loop
