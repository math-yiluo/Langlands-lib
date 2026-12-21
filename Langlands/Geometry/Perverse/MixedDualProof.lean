import Langlands.Geometry.Perverse.MixedDual
import Langlands.Geometry.Perverse.ProjectiveMixedDualProof
import WeilConjectures.AlgebraicGeometry.ProjectiveSpace.AffineImmersion

/-! # Mixedness of Verdier duals and stability under Grothendieck operations -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [QuasiCompact (X ↘ Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  {ι : PadicAlgCl ℓ →+* ℂ}

private lemma dualOfImmersion {Y : Scheme.{u}} [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    [IsSeparated (Y ↘ Spec (.of k))] (g : X ⟶ Y) [g.IsOver (Spec (.of k))] [IsImmersion g]
    (hY : ∀ L : WeilComplex k ℓ Y, WeilMixed ι L → WeilMixed ι (weilDual L))
    {K : WeilComplex k ℓ X} (hK : WeilMixed ι K) : WeilMixed ι (weilDual K) := by
  have := isNoetherian_of_locallyOfFiniteType (Y ↘ Spec (.of k))
  have : QuasiCompact g := by
    have : QuasiCompact (g ≫ Y ↘ Spec (.of k)) := by rw [comp_over]; infer_instance
    exact QuasiCompact.of_comp g (Y ↘ Spec (.of k))
  let j := g.toImage
  let i := g.imageι
  let : g.image.Over (Spec (.of k)) := ⟨i ≫ Y ↘ Spec (.of k)⟩
  have : LocallyOfFiniteType (g.image ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (i ≫ Y ↘ Spec (.of k)))
  have : QuasiCompact (g.image ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (i ≫ Y ↘ Spec (.of k)))
  have : IsSeparated (g.image ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (i ≫ Y ↘ Spec (.of k)))
  have : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : j.IsOver (Spec (.of k)) := by
    rw [Scheme.Hom.isOver_iff, ← comp_over i, g.toImage_imageι_assoc, comp_over]
  have := isNoetherian_of_locallyOfFiniteType (g.image ↘ Spec (.of k))
  let B := (WeilComplex.derivedLowerShriek k ℓ j).obj K
  have hB : WeilMixed ι B := (weilMixed k ℓ ι X).2.2.2 _ j K hK
  have h := hY _ ((weilMixed k ℓ ι g.image).2.2.2 _ i B hB)
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (Y ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (g.image ↘ Spec (.of k))
  obtain ⟨e⟩ := WeilComplex.nonempty_verdierDual_derivedLowerShriek_iso i B
  have hd : WeilMixed ι (weilDual B) := ((finiteWeightDetection k ℓ ι _ _ i).2.2.2 _).mp
    ((WeilMixed ι).prop_of_iso e h)
  apply ((mixedLocality k ℓ ι X).2.1 _).mpr
  intro x
  exact ((projectiveMixedDual k ℓ ι).1 _ _ j x).2 K |>.mp
    (((mixedLocality k ℓ ι g.image).2.1 _).mp hd (j x))

private lemma dualOnAffine [IsAffine X] (S : Scheme.{u}) [S.Over (Spec (.of k))]
    [AlgebraicGeometry.IsIntegral S] [Subsingleton S]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    [IsSeparated (S ↘ Spec (.of k))] (a : X ⟶ S) [a.IsOver (Spec (.of k))]
    [LocallyOfFiniteType a] {K : WeilComplex k ℓ X} (hK : WeilMixed ι K) :
    WeilMixed ι (weilDual K) := by
  obtain ⟨N, _, g, hg, hga⟩ := exists_isImmersion_projectiveSpace a
  let p := ℙ(N; S) ↘ S
  have : LocallyOfFiniteType (ℙ(N; S) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (p ≫ S ↘ Spec (.of k)))
  have : QuasiCompact (ℙ(N; S) ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (p ≫ S ↘ Spec (.of k)))
  have : IsSeparated (ℙ(N; S) ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (p ≫ S ↘ Spec (.of k)))
  have : g.IsOver (Spec (.of k)) := by
    rw [Scheme.Hom.isOver_iff]
    change g ≫ p ≫ S ↘ Spec (.of k) = _
    rw [← Category.assoc, hga, comp_over]
  refine dualOfImmersion g ?_ hK
  intro L hL
  obtain ⟨V, hV, h⟩ := (projectiveMixedDual k ℓ ι).2 S N L hL
  apply ((mixedLocality k ℓ ι _).2.1 _).mpr
  intro x
  exact h x ((Subsingleton.elim (genericPoint S) (p x)) ▸ hV)

set_option maxHeartbeats 600000 in
private lemma dualOfMixed {K : WeilComplex k ℓ X} (hK : WeilMixed ι K) :
    WeilMixed ι (weilDual K) := by
  have := isNoetherian_of_locallyOfFiniteType (X ↘ Spec (.of k))
  apply ((mixedLocality k ℓ ι X).2.1 _).mpr
  intro x
  obtain ⟨_, ⟨U₀, hu, rfl⟩, hx, -⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (Set.mem_univ x) isOpen_univ
  let U : X.Opens := U₀
  have : IsAffine U.toScheme := hu
  have : QuasiCompact (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  have : IsSeparated (U.toScheme ↘ Spec (.of k)) := by rw [← comp_over U.ι]; infer_instance
  obtain ⟨e⟩ := (mixedFiniteComplement k ℓ ι _ _ U.ι K).1
  refine ⟨U, hx, (WeilMixed ι).prop_of_iso e.symm ?_⟩
  apply dualOnAffine (Spec (.of k)) (U.toScheme ↘ Spec (.of k))
  obtain ⟨w, hw⟩ := hK
  exact ⟨w, (finiteWeightDetection k ℓ ι _ _ U.ι).1 _ w hw⟩

private lemma mixedDualIff (K : WeilComplex k ℓ X) : WeilMixed ι (weilDual K) ↔ WeilMixed ι K := by
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  obtain ⟨e⟩ := WeilComplex.nonempty_iso_verdierDual_rightOp_comp_verdierDual k ℓ X
  have h : K ≅ weilDual (weilDual K) := e.app K
  exact ⟨fun hK ↦ (WeilMixed ι).prop_of_iso h.symm (dualOfMixed hK), dualOfMixed⟩

/-- Stability of mixedness under Verdier duality, both direct images and both pullbacks. -/
theorem mixedDual : MixedDualStatement.{u} := by
  intro k _ _ ℓ _ _ ι X _ _ _ _
  refine ⟨mixedDualIff, ?_⟩
  intro Y _ _ _ _ f _ _ _ _
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (X ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) (Y ↘ Spec (.of k))
  have := WeilComplex.isLeftAdjoint_derivedLowerShriek (k₀ := k) (l := ℓ) f
  have push := (weilMixed k ℓ ι X).2.2.2 Y f
  have pull (L : WeilComplex k ℓ Y) (hL : WeilMixed ι L) :
      WeilMixed ι ((WeilComplex.upperStar f).obj L) := by
    obtain ⟨w, hw⟩ := hL
    exact ⟨w, (finiteWeightDetection k ℓ ι _ _ f).1 L w hw⟩
  constructor
  · intro K hK
    obtain ⟨e⟩ := WeilComplex.nonempty_verdierDual_derivedLowerStar_iso f K
    exact ⟨push K hK, (mixedDualIff _).mp ((WeilMixed ι).prop_of_iso e.symm
      (push _ (dualOfMixed hK)))⟩
  · intro L hL
    obtain ⟨e⟩ := WeilComplex.nonempty_upperShriek_obj_iso f L
    exact ⟨pull L hL, (WeilMixed ι).prop_of_iso e.symm (dualOfMixed (pull _ (dualOfMixed hL)))⟩

end Langlands.Geometry.Perverse
