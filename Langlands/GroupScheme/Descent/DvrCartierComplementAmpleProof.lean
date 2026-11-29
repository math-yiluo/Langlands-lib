import Langlands.GroupScheme.Descent.DvrCartierComplementAmpleStatement
import Langlands.GroupScheme.Descent.DvrAffineSymmetricTranslationPower
import Langlands.AlgebraicGeometry.Picard.CartierComplementTranslationAmple
import Langlands.GroupScheme.DvrSymmetricTranslation

/-! # Ampleness of a fibre-dense affine Cartier complement over a DVR -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

namespace Langlands.GroupScheme.Descent

private theorem geometricallyIntegral_of_pointed_open
    {S X Y : Scheme.{u}} (f : Y ⟶ S) [Smooth f] [GeometricallyIntegral f]
    (j : X ⟶ Y) [IsOpenImmersion j] (s : S ⟶ X) (hs : s ≫ (j ≫ f) = 𝟙 S) :
    GeometricallyIntegral (j ≫ f) := by
  apply geometricallyIntegral_of_smooth_connectedFibres_section (j ≫ f) s hs
  intro x
  let b := S.fromSpecResidueField x
  let p := pullbackRightPullbackFstIso f b j
  let r : (j ≫ f).fiber x ⟶ f.fiber x := p.inv ≫ pullback.snd j (pullback.fst f b)
  have : IsOpenImmersion r := inferInstanceAs
    (IsOpenImmersion (p.inv ≫ pullback.snd j (pullback.fst f b)))
  let u : Spec (S.residueField x) ⟶ (j ≫ f).fiber x :=
    pullback.lift (b ≫ s) (𝟙 _)
      (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  have : Nonempty ((j ≫ f).fiber x) := Nonempty.map u inferInstance
  have : IsIntegral ((j ≫ f).fiber x) := isIntegral_of_isOpenImmersion r
  infer_instance

/-- The inverse-translate power comparison gives ampleness of the line bundle
of a Cartier divisor whose complement is affine and dense in every fibre. -/
theorem dvrCartierComplementAmple : DvrCartierComplementAmpleStatement.{u} := by
  intro R _ _ _ _ _ G hsm hsep hqc U D haff hdense hD
  have : Smooth G.X.hom := hsm
  have : IsSeparated G.X.hom := hsep
  have : QuasiCompact G.X.hom := hqc
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : G.X.left.IsSeparated := ⟨by rw [← terminal.comp_from G.X.hom]; infer_instance⟩
  let S := Spec (CommRingCat.of R)
  let e : RationalPoint R G.X := η[G.X]
  have he : e.left ≫ G.X.hom = 𝟙 S := Over.w e
  obtain ⟨V, hV, hVn, heV, hgeo⟩ :=
    exists_integralOpen_geometricallyIntegral_with_section R G.X.hom e.left he
  have : IsIntegral V.toScheme := hV
  have : NoetherianSpace V.toScheme := hVn
  have : GeometricallyIntegral (V.ι ≫ G.X.hom) := hgeo
  let s := IsLocalRing.closedPoint R
  obtain ⟨W, hWa, hsW, hWV⟩ := exists_isAffineOpen_mem_and_subset (heV ⟨s, rfl⟩)
  let j : W.toScheme ⟶ V.toScheme := G.X.left.homOfLE hWV
  have hj : j ≫ V.ι = W.ι := by simp [j]
  have heW : Set.range e.left ⊆ W := by
    rintro _ ⟨t, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint t).map e.left.continuous).mem_open W.isOpen hsW
  let f : W.toScheme ⟶ S := W.ι ≫ G.X.hom
  let e₀ := IsOpenImmersion.lift W.ι e.left (by rwa [Scheme.Opens.range_ι])
  have he₀ : e₀ ≫ W.ι = e.left := IsOpenImmersion.lift_fac ..
  have he₀f : e₀ ≫ f = 𝟙 S := by rw [← Category.assoc, he₀, he]
  have hf : j ≫ (V.ι ≫ G.X.hom) = f := by rw [← Category.assoc, hj]
  have : GeometricallyIntegral f := by
    rw [← hf]
    exact geometricallyIntegral_of_pointed_open (V.ι ≫ G.X.hom) j e₀ (hf.symm ▸ he₀f)
  have : Smooth f := inferInstanceAs (Smooth (W.ι ≫ G.X.hom))
  have : IsAffine W.toScheme := hWa
  have : Nonempty W.toScheme := ⟨⟨e.left s, hsW⟩⟩
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion j
  have : NoetherianSpace W.toScheme := j.isEmbedding.isInducing.noetherianSpace
  let A := Over.mk f
  have : IsAffine A.left := hWa
  have : Smooth A.hom := inferInstanceAs (Smooth f)
  have : GeometricallyIntegral A.hom := inferInstanceAs (GeometricallyIntegral f)
  let i : A ⟶ G.X := Over.homMk W.ι rfl
  let eA : RationalPoint R A := Over.homMk e₀ he₀f
  have heA : eA ≫ i = η[G.X] := Over.OverMorphism.ext he₀
  have hmeet : ∃ x ∈ W, G.X.hom x = s :=
    ⟨e.left s, hsW, congrArg (fun g : S ⟶ S ↦ g s) he⟩
  apply EffectiveCartierDivisor.isAmple_of_symmetric_translates D hD haff
  intro x
  obtain ⟨a, haW, _, haU, haU'⟩ :=
    SymmetricTranslation.exists_dvr_symmetric_mulRight G W W U le_rfl hmeet hdense x
  let a₀ := IsOpenImmersion.lift W.ι a.left (by rwa [Scheme.Opens.range_ι])
  have ha₀ : a₀ ≫ W.ι = a.left := IsOpenImmersion.lift_fac ..
  have ha₀f : a₀ ≫ f = 𝟙 S := by
    rw [← Category.assoc, ha₀]
    exact Over.w a
  let aA : RationalPoint R A := Over.homMk a₀ ha₀f
  have haA : aA ≫ i = a := Over.OverMorphism.ext ha₀
  obtain ⟨n, hn, hiso⟩ :=
    SymmetricTranslationFamily.exists_symmetricTranslationPower_of_affineParameter R G A i eA aA heA D.lineBundle
  rw [haA] at hiso
  exact ⟨(Over.forget S).mapIso (GrpObj.mulRight a), n, hn, haU, haU', hiso⟩

end Langlands.GroupScheme.Descent
