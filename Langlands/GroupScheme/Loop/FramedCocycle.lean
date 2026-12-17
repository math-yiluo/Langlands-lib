import Langlands.GroupScheme.Loop.CosetMap
import Langlands.GroupScheme.CocycleTorsor
import Langlands.GroupScheme.AffinePointFaithfullyFlatDescent

/-! # Framed descent from a cocycle on the disc -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

section

open CocycleTorsor

private theorem exists_torsor_frame {S : Scheme.{u}} [IsAffine S] {H : GroupScheme S}
    [Smooth H.X.hom] [IsAffineHom H.X.hom] {U V W : Over S}
    [IsAffine U.left] [Flat U.hom] [Surjective U.hom]
    (j : V ⟶ U) (q : V ⟶ W) [EffectiveEpi q.left] (g : V ⟶ H.X)
    (ξ : Cocycle H U) (hξ : ∀ {Z : Over S} (a b : Z ⟶ V),
      ξ.toFun (a ≫ j) (b ≫ j) = (a ≫ g)⁻¹ * (b ≫ g)) :
    ∃ (P : FppfTorsor H) (s : U ⟶ P.X) (x : W ⟶ P.X), q ≫ x = g • (j ≫ s) := by
  let := modObj ξ
  have := smooth_hom ξ
  let P : FppfTorsor H := {
    X := torsor ξ
    action := modObj ξ
    flat := inferInstance
    lfp := inferInstance
    surjective := surjective_hom ξ
    isIso_leftSMul := isIso_leftSMul ξ }
  refine ⟨P, point ξ, ?_⟩
  apply exists_desc q
  intro Z a b _
  change a ≫ (g • (j ≫ point ξ)) = b ≫ (g • (j ≫ point ξ))
  rw [ModObj.comp_smul, ModObj.comp_smul, ← Category.assoc, ← Category.assoc,
    ← toFun_smul_point ξ (a ≫ j) (b ≫ j), hξ, ← mul_smul, mul_inv_cancel_left]

end

variable {k : CommRingCat.{u}} {A B : CommAlgCat.{u} k}

private theorem puncture_openImmersion (A : CommAlgCat.{u} k) :
    IsOpenImmersion (puncture A).left :=
  IsOpenImmersion.of_isLocalization (R := PowerSeries A) (S := LaurentSeries A)
    (PowerSeries.X : PowerSeries A)

/-- The puncture is the same principal open under extension of coefficients. -/
theorem puncture_isPullback (f : A ⟶ B) :
    IsPullback (puncturedSpecMap f).left (puncture B).left (puncture A).left
      (discSpecMap f).left := by
  have := puncture_openImmersion A
  have := puncture_openImmersion B
  apply IsOpenImmersion.isPullback _ _ _ _ (puncture_naturality f)
  apply TopologicalSpace.Opens.ext
  change PrimeSpectrum.comap (discMap f).toRingHom ⁻¹'
      Set.range (PrimeSpectrum.comap (algebraMap (PowerSeries A) (LaurentSeries A))) =
    Set.range (PrimeSpectrum.comap (algebraMap (PowerSeries B) (LaurentSeries B)))
  rw [PrimeSpectrum.localization_away_comap_range _ (PowerSeries.X : PowerSeries A),
    PrimeSpectrum.localization_away_comap_range _ (PowerSeries.X : PowerSeries B)]
  ext p
  change (discMap f) PowerSeries.X ∉ p.asIdeal ↔ PowerSeries.X ∉ p.asIdeal
  change PowerSeries.map f.hom.toRingHom PowerSeries.X ∉ p.asIdeal ↔ _
  rw [PowerSeries.map_X]

private theorem effectiveEpi_punctured (f : A ⟶ B)
    [Flat (discSpecMap f).left] [Surjective (discSpecMap f).left] :
    EffectiveEpi (puncturedSpecMap f).left := by
  have h := (puncture_isPullback f).flip
  have : Flat (puncturedSpecMap f).left :=
    MorphismProperty.of_isPullback (P := @Flat) h inferInstance
  have : Surjective (puncturedSpecMap f).left :=
    MorphismProperty.of_isPullback (P := @Surjective) h inferInstance
  have : QuasiCompact (puncturedSpecMap f).left :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (puncturedMap f).toRingHom)))
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem compare_punctured_point {S : Scheme.{u}} (G : GroupScheme S)
    {D E V : Over S} (f : E ⟶ D) (i : V ⟶ E) (g : V ⟶ G.X) :
    let e := Descent.pullbackComparison D.hom f.left E.hom (Over.w f) G
    baseChangePointsEquiv f.left ((baseChange D.hom).obj G) (Over.mk i.left)
      ((sectionsEquiv G i).symm g ≫ e.inv.hom.hom) =
        (sectionsEquiv G (i ≫ f)).symm g := by
  intro e
  apply (baseChangePointsEquiv D.hom G _).injective
  apply Over.OverMorphism.ext
  simp only [baseChangePointsEquiv_left, Over.comp_left, e]
  rw [Category.assoc, Category.assoc, Descent.pullbackComparison_inv_fst]
  exact (sectionsEquiv_symm_fst G i g).trans (sectionsEquiv_symm_fst G (i ≫ f) g).symm

private theorem compare_pointed_torsor {S T : Scheme.{u}} {H : GroupScheme S}
    (P : FppfTorsor H) {K : GroupScheme T}
    [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom]
    (b : T ⟶ S) (e : (baseChange b).obj H ≅ K) (s : Over.mk b ⟶ P.X)
    (Z : Over T) (k : Z ⟶ K.X) (y : Z ⟶ ((P.pullback b).changeGroup e).X)
    (hy : P.pullbackPointsEquiv b Z y =
      baseChangePointsEquiv b H Z (k ≫ e.inv.hom.hom) •
        ((Over.homMk Z.hom rfl : (Over.map b).obj Z ⟶ Over.mk b) ≫ s)) :
    ∃ i : (FppfTorsor.trivial K).Hom ((P.pullback b).changeGroup e), k ≫ i.iso.hom = y := by
  let Q := (P.pullback b).changeGroup e
  have hs : s.left ≫ P.X.hom = 𝟙 T ≫ b := (Over.w s).trans (Category.id_comp b).symm
  let t : Over.mk (𝟙 T) ⟶ Q.X :=
    Over.homMk (pullback.lift s.left (𝟙 T) hs) (pullback.lift_snd _ _ _)
  have ht : t.left ≫ pullback.fst P.X.hom b = s.left := pullback.lift_fst _ _ hs
  have hu : (toUnit Z).left = Z.hom := by
    rw [toUnit_unique (toUnit Z) (toDisc Z)]
    rfl
  refine ⟨Q.ofSection t, ?_⟩
  rw [FppfTorsor.comp_ofSection]
  apply (P.pullbackPointsEquiv b Z).injective
  change P.pullbackPointsEquiv b Z (k • (show Z ⟶ ((P.pullback b).changeGroup e).X
    from toUnit Z ≫ t)) = _
  rw [FppfTorsor.changeGroup_smul, FppfTorsor.pullbackPointsEquiv_smul, hy]
  congr 1
  apply Over.OverMorphism.ext
  erw [FppfTorsor.pullbackPointsEquiv_left, Over.comp_left, Category.assoc, ht, hu]
  rfl

private theorem compare_frame {S : Scheme.{u}} (G : GroupScheme S)
    {D E V W : Over S} (f : E ⟶ D) (i : V ⟶ E) (l : W ⟶ D) (p : V ⟶ W)
    (hp : p.left ≫ l.left = i.left ≫ f.left)
    [Flat ((baseChange E.hom).obj G).X.hom]
    [LocallyOfFinitePresentation ((baseChange E.hom).obj G).X.hom]
    (g : V ⟶ G.X) (P : FppfTorsor ((baseChange D.hom).obj G))
    (x : Over.mk l.left ⟶ P.X) (s : Over.mk f.left ⟶ P.X)
    (h : let j : Over.mk (i ≫ f).left ⟶ Over.mk f.left := Over.homMk i.left rfl
         let q : Over.mk (i ≫ f).left ⟶ Over.mk l.left := Over.homMk p.left hp
         q ≫ x = (sectionsEquiv G (i ≫ f)).symm g • (j ≫ s)) :
    let e := Descent.pullbackComparison D.hom f.left E.hom (Over.w f) G
    let Q := (P.pullback f.left).changeGroup e
    ∀ y : Over.mk i.left ⟶ Q.X, y.left ≫ pullback.fst P.X.hom f.left = p.left ≫ x.left →
      ∃ a : (FppfTorsor.trivial ((baseChange E.hom).obj G)).Hom Q,
        (sectionsEquiv G i).symm g ≫ a.iso.hom = y := by
  intro e Q y hy
  let j : Over.mk (i ≫ f).left ⟶ Over.mk f.left := Over.homMk i.left rfl
  let q : Over.mk (i ≫ f).left ⟶ Over.mk l.left := Over.homMk p.left hp
  refine compare_pointed_torsor P f.left e s (Over.mk i.left) ((sectionsEquiv G i).symm g) y ?_
  have hx : P.pullbackPointsEquiv f.left (Over.mk i.left) y = q ≫ x := Over.OverMorphism.ext hy
  refine hx.trans (h.trans ?_)
  exact congrArg (fun z : Over.mk (i ≫ f).left ⟶ ((baseChange D.hom).obj G).X =>
    z • (j ≫ s)) (compare_punctured_point G f i g).symm

variable (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k))))

private theorem ofLoop_rel_of_frame (f : A ⟶ B) (g : (loop G).obj B)
    [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (x : Framed G A) (s : Over.mk (discSpecMap f).left ⟶ x.P.X)
    (h : let j : Over.mk (puncture B ≫ discSpecMap f).left ⟶ Over.mk (discSpecMap f).left :=
            Over.homMk (puncture B).left rfl
         let q : Over.mk (puncture B ≫ discSpecMap f).left ⟶ Over.mk (puncture A).left :=
            Over.homMk (puncturedSpecMap f).left (puncture_naturality f).symm
         q ≫ x.frame = (sectionsEquiv G (puncture B ≫ discSpecMap f)).symm g • (j ≫ s)) :
    (ofLoop G g).Rel (x.map f) := by
  have : Flat ((baseChange (discSpec B).hom).obj G).X.hom := discGroup_flat G
  have : LocallyOfFinitePresentation ((baseChange (discSpec B).hom).obj G).X.hom :=
    discGroup_lfp G
  exact compare_frame G (discSpecMap f) (puncture B) (puncture A) (puncturedSpecMap f)
    (puncture_naturality f).symm g x.P x.frame s h (x.map f).frame (Framed.map_frame_fst f x)

/-- A cocycle on the disc whose restriction is the transition of a given loop
produces a framed class downstairs with that loop class as its pullback. -/
theorem exists_class_of_cocycle [Smooth G.X.hom] [IsAffineHom G.X.hom]
    (f : A ⟶ B) (hf : (discMap f).toRingHom.FaithfullyFlat) (g : (loop G).obj B)
    (hc : let j : Over.mk (puncture B ≫ discSpecMap f).left ⟶ Over.mk (discSpecMap f).left :=
            Over.homMk (puncture B).left rfl
          let g' := (sectionsEquiv G (puncture B ≫ discSpecMap f)).symm g
          ∃ ξ : Cocycle (discGroup G A) (Over.mk (discSpecMap f).left),
            ∀ {Z : Over (discSpec A).left} (a b : Z ⟶ Over.mk (puncture B ≫ discSpecMap f).left),
              ξ.toFun (a ≫ j) (b ≫ j) = (a ≫ g')⁻¹ * (b ≫ g')) :
    ∃ x : Grassmannian G A, mapGrassmannian G f x = Quotient.mk _ (ofLoop G g) := by
  have h : Flat (discSpecMap f).left ∧ Surjective (discSpecMap f).left :=
    AffinePointDescent.flat_surjective ((disc k).map f) hf
  obtain ⟨h₁, h₂⟩ := h
  have : IsAffine (discSpec A).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries A))))
  have : IsAffine (Over.mk (discSpecMap f).left).left :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (PowerSeries B))))
  have : Flat (Over.mk (discSpecMap f).left).hom := h₁
  have : Surjective (Over.mk (discSpecMap f).left).hom := h₂
  have : Smooth (discGroup G A).X.hom :=
    inferInstanceAs (Smooth (pullback.snd G.X.hom (discSpec A).hom))
  have : IsAffineHom (discGroup G A).X.hom :=
    inferInstanceAs (IsAffineHom (pullback.snd G.X.hom (discSpec A).hom))
  let j : Over.mk (puncture B ≫ discSpecMap f).left ⟶ Over.mk (discSpecMap f).left :=
    Over.homMk (puncture B).left rfl
  let q : Over.mk (puncture B ≫ discSpecMap f).left ⟶ Over.mk (puncture A).left :=
    Over.homMk (puncturedSpecMap f).left (puncture_naturality f).symm
  have : EffectiveEpi q.left := effectiveEpi_punctured f
  obtain ⟨ξ, hξ⟩ := hc
  obtain ⟨P, s, x, hx⟩ := exists_torsor_frame j q
    ((sectionsEquiv G (puncture B ≫ discSpecMap f)).symm g) ξ hξ
  let z : Framed G A := ⟨P, x⟩
  exact ⟨Quotient.mk _ z, (Quotient.sound (ofLoop_rel_of_frame G f g z s hx)).symm⟩

end Langlands.GroupScheme.Loop
