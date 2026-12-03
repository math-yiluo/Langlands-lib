import Langlands.MathlibBase
import WeilConjectures.AlgebraicGeometry.SectionEtaleChart
import WeilConjectures.TraceFormula.Specialization.GenericDivisorAffineLine

/-!
# A smooth function cutting out a section

An étale chart along a section of a smooth relative curve gives a function to
the affine line over the ground field. Its scheme-theoretic zero locus is the
restriction of the section to the chart.
-/

noncomputable section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

open Scheme

set_option backward.isDefEq.respectTransparency false in
/-- On an affine neighbourhood of any point of a closed section of a smooth
relative curve, the section is the zero fibre of a smooth function. If the
base of the curve is étale over the field, the function is étale. -/
theorem exists_affineLine_chart_of_section {k : Type u} [Field k]
    {V B : Scheme.{u}} (g : V ⟶ B) [SmoothOfRelativeDimension 1 g]
    (s : B ⟶ V) [IsClosedImmersion s] (hs : s ≫ g = 𝟙 B)
    (a : B ⟶ Spec (.of k)) [Smooth a] (b : B) :
    ∃ (U : V.affineOpens) (_ : s b ∈ U.1)
      (t : U.1.toScheme ⟶ 𝔸(ULift.{u} (Fin 1); Spec (.of k))),
      Smooth t ∧ (Etale a → Etale t) ∧
      t ≫ 𝔸(ULift.{u} (Fin 1); Spec (.of k)) ↘ Spec (.of k) = U.1.ι ≫ g ≫ a ∧
      IsPullback ((s ⁻¹ᵁ U.1).ι ≫ a) (s ∣_ U.1)
        (AffineSpace.zeroSection (ULift.{u} (Fin 1)) (Spec (.of k))) t := by
  obtain ⟨W, _, U, hU, f, v, hf, _, hv, hcoord, _, _, _, hover⟩ :=
    exists_etale_affineSpace_of_section 1 g s hs b
  let n := ULift.{u} (Fin 1)
  let c := W.ι ≫ a
  let t := v ≫ AffineSpace.map n c
  let o := AffineSpace.zeroSection n (Spec (.of k))
  have ha : Smooth c := inferInstanceAs (Smooth (W.ι ≫ a))
  have : Etale v := hv
  have : Smooth (AffineSpace.map n c) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) c).flip ha
  have ht : Smooth t := inferInstanceAs (Smooth (v ≫ AffineSpace.map n c))
  have he (ha' : Etale a) : Etale t := by
    let _ : Etale a := ha'
    have hc : Etale c := inferInstanceAs (Etale (W.ι ≫ a))
    have : Etale (AffineSpace.map n c) :=
      MorphismProperty.of_isPullback (AffineSpace.isPullback_map (n := n) c).flip hc
    exact inferInstanceAs (Etale (v ≫ AffineSpace.map n c))
  have hw : t ≫ 𝔸(n; Spec (.of k)) ↘ Spec (.of k) = U.1.ι ≫ g ≫ a := by
    dsimp only [t]
    rw [Category.assoc, AffineSpace.map_over]
    simpa only [c, Category.assoc] using congrArg (fun h ↦ h ≫ a) hover
  refine ⟨U, hU, t, ht, he, hw, ?_⟩
  have : IsAffine U.1.toScheme := U.2
  have hk : o.ker.comap t = (s ∣_ U.1).ker := by
    refine IdealSheafData.ext_of_isAffine ?_
    rw [IdealSheafData.ideal_top_comap_of_isAffine, Scheme.Hom.ideal_top_ker_zeroSection,
      Ideal.map_span, ← Set.range_comp, ker_morphismRestrict_ideal,
      ← IdealSheafData.map_ideal' s.ker (U := ⟨_, _⟩) (V := U)
        (eqToHom U.1.ι_image_top).op, ← hf, Ideal.map_span]
    congr 1
    ext z
    simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
    have hv' (i : n) :
        t.appTop (AffineSpace.coord (Spec (.of k)) i) = U.1.topIso.inv (f i.down) := by
      dsimp only [t]
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
      exact hcoord i.down
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨f i.down, ⟨i.down, rfl⟩, by rw [hv']; simp [Scheme.Opens.topIso]; rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨ULift.up i, by rw [hv']; simp [Scheme.Opens.topIso]; rfl⟩
  have : IsClosedImmersion (s ∣_ U.1) :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict s U.1).flip inferInstance
  have : o.ker ≤ ((s ∣_ U.1) ≫ t).ker :=
    (IdealSheafData.comap_le_ker_iff o.ker t (s ∣_ U.1)).mp hk.le
  let z := IsClosedImmersion.lift o ((s ∣_ U.1) ≫ t) this
  have hz : z ≫ o = (s ∣_ U.1) ≫ t := IsClosedImmersion.lift_fac _ _ _
  have hz' : z = (s ⁻¹ᵁ U.1).ι ≫ a := by
    calc
      z = z ≫ o ≫ 𝔸(n; Spec (.of k)) ↘ Spec (.of k) := by
        rw [AffineSpace.zeroSection_comp_over, Category.comp_id]
      _ = (s ⁻¹ᵁ U.1).ι ≫ a := by
        rw [← Category.assoc, hz, Category.assoc, hw, ← Category.assoc,
          morphismRestrict_ι, Category.assoc, ← Category.assoc s, hs, Category.id_comp]
  exact (isPullback_of_isClosedImmersion (s ∣_ U.1) o _ t (hz' ▸ hz).symm hk).flip

end AlgebraicGeometry

#print axioms AlgebraicGeometry.exists_affineLine_chart_of_section
