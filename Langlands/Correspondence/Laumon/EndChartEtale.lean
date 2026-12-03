import Langlands.Correspondence.Laumon.EndProjectiveStalk
import Langlands.Correspondence.Laumon.EndTraitHenselizationProof
import WeilConjectures.AlgebraicGeometry.Morphisms.WeaklyEtale
import WeilConjectures.RingTheory.HenselizationUniversalProperty
import WeilConjectures.RingTheory.PairHenselization
import WeilConjectures.RingTheory.ProEtale.IndWeaklyEtale

/-!
# Ind-étaleness of the end chart

The coordinate homomorphism `k[X] → endRing k` is ind-étale. This gives
weakly étale maps of the end trait to the affine chart and to the projective line.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial IsLocalRing

namespace Langlands.Henniart.Laumon

/-- The coordinate homomorphism of every end is ind-étale. -/
def EndChartIndEtaleStatement : Prop :=
  ∀ (k : Type u) [Field k] (e : FourierEnd), (endChartCoordinate k e).IndEtale

set_option maxHeartbeats 600000 in
/-- Compare the universal property of the end ring with the colimit of the étale
neighbourhoods of the pair `(k[X], (X))`. -/
theorem endChartIndEtale : EndChartIndEtaleStatement.{u} := by
  intro k _ e
  change (endChartCoordinate k .zero).IndEtale
  let R := CommRingCat.of (Polynomial k)
  let J : Ideal (Polynomial k) := Ideal.span {X}
  let P : ObjectProperty (Under R) := fun D ↦
    Etale (Spec.map D.hom) ∧
      Function.Bijective (Ideal.quotientMap (J.map D.hom.hom) D.hom.hom Ideal.le_comap_map)
  have hJ : J.IsMaximal := by
    change (Ideal.span ({X} : Set (Polynomial k))).IsMaximal
    rw [← Polynomial.ker_constantCoeff]
    exact RingHom.ker_isMaximal_of_surjective _ Polynomial.constantCoeff_surjective
  obtain ⟨hSmall, hFiltered, c, ⟨hc⟩, hH, hQuot⟩ :=
    RingTheory.pair_henselization (Polynomial k) J
  let A := c.pt.right
  let α : Polynomial k →+* A := c.pt.hom.hom
  let I := J.map α
  let q := Ideal.quotientMap I α Ideal.le_comap_map
  let eqResidue := RingEquiv.ofBijective q hQuot
  have hI : I.IsMaximal :=
    (Ideal.Quotient.maximal_ideal_iff_isField_quotient I).mpr
      (eqResidue.symm.toMulEquiv.isField
        ((Ideal.Quotient.maximal_ideal_iff_isField_quotient J).mp hJ))
  let hLocalA : IsLocalRing A := by
    refine IsLocalRing.of_unique_max_ideal ⟨I, hI, fun M hM ↦ ?_⟩
    let : M.IsMaximal := hM
    exact (hI.eq_of_le hM.ne_top (hH.jac.trans (by
      rw [Ideal.jacobson_bot]
      exact Ring.jacobson_le_of_isMaximal M))).symm
  have hMax : I = maximalIdeal A := IsLocalRing.eq_maximalIdeal hI
  let : HenselianLocalRing A := by
    refine ⟨fun p hp b hb hd ↦ ?_⟩
    have hb' : p.eval b ∈ I := by simpa only [hMax] using hb
    have h : ∃ a, p.IsRoot a ∧ a - b ∈ I :=
      hH.is_henselian p hp b hb' (hd.map (Ideal.Quotient.mk I))
    simpa only [hMax] using h
  have hα : Ideal.comap α (maximalIdeal A) = J := by
    rw [← hMax]
    ext p
    change α p ∈ I ↔ p ∈ J
    have h : q (Ideal.Quotient.mk J p) = q 0 ↔ Ideal.Quotient.mk J p = 0 :=
      hQuot.1.eq_iff
    simpa only [q, Ideal.quotientMap_mk, map_zero, Ideal.Quotient.eq_zero_iff_mem] using
      h
  let ι := endChartCoordinate k .zero
  have hResidue : Function.Surjective (endResidue k) := by
    intro a
    exact ⟨ι (C a), by simp [ι, endResidue_endChartCoordinate]⟩
  have hι : Ideal.comap ι (maximalIdeal (endRing k)) = J := by
    change Ideal.comap ι (maximalIdeal (endRing k)) = Ideal.span {X}
    rw [← IsLocalRing.ker_eq_maximalIdeal (endResidue k) hResidue, ← Polynomial.ker_constantCoeff]
    ext p
    rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.mem_ker]
    exact Iff.of_eq (congrArg (· = 0) (endResidue_endChartCoordinate k .zero p))
  obtain ⟨f, hf, hfI, _⟩ :=
    RingTheory.henselization_universal_property (Polynomial k) J c ⟨hc⟩ (endRing k)
      (maximalIdeal (endRing k)) ι (Ideal.map_le_iff_le_comap.mpr hι.ge)
  obtain ⟨g, ⟨hgLocal, hg⟩, _⟩ := existsUnique_endRing_hom k hα
  let : IsLocalHom g := hgLocal
  let : IsLocalHom f := ((IsLocalRing.local_hom_TFAE f).out 3 1).mp (by
    change I.map f ≤ maximalIdeal (endRing k) at hfI
    simpa only [hMax] using hfI)
  have hfg : f.comp g = RingHom.id (endRing k) := by
    obtain ⟨_, _, hUniq⟩ := existsUnique_endRing_hom k hι
    refine (hUniq _ ⟨?_, ?_⟩).trans (hUniq _ ⟨isLocalHom_id _, RingHom.id_comp _⟩).symm
    · exact RingHom.isLocalHom_comp f g
    · rw [RingHom.comp_assoc, hg, hf]
  have hgf : g.comp f = RingHom.id A := by
    let : HenselianRing A I := hH
    obtain ⟨_, _, _, hUniq⟩ :=
      RingTheory.henselization_universal_property (Polynomial k) J c ⟨hc⟩ A I α le_rfl
    refine (hUniq _ ?_).trans (hUniq _ (RingHom.id_comp _)).symm
    rw [RingHom.comp_assoc, hf, hg]
  let iso : A ≅ CommRingCat.of (endRing k) :=
    (RingEquiv.ofRingHom f g hfg hgf).toCommRingCatIso
  let : EssentiallySmall.{u} P.FullSubcategory := hSmall
  let : IsFiltered P.FullSubcategory := hFiltered
  let E := equivSmallModel.{u} P.FullSubcategory
  let : IsFiltered (SmallModel.{u} P.FullSubcategory) := IsFiltered.of_equivalence E
  let D := E.inverse ⋙ P.ι ⋙ Under.forget R
  let s := (Under.forget R).mapCocone (c.whisker E.inverse)
  have hs : IsColimit s :=
    isColimitOfPreserves (Under.forget R) ((Functor.Final.isColimitWhiskerEquiv E.inverse c).symm hc)
  let t : (Functor.const _).obj R ⟶ D :=
    { app := fun i ↦ (E.inverse.obj i).obj.hom
      naturality := fun i j h ↦ by
        change (𝟙 R) ≫ (E.inverse.obj j).obj.hom =
          (E.inverse.obj i).obj.hom ≫ (P.ι.map (E.inverse.map h)).right
        exact (Category.id_comp _).trans (Under.w (P.ι.map (E.inverse.map h))).symm }
  apply (RingHom.IndEtale.iff_exists (CommRingCat.ofHom ι)).mpr
  refine ⟨_, inferInstance, inferInstance, D, t, (s.extend iso.hom).ι,
    hs.ofIsoColimit (s.extendIso iso), fun i ↦ ⟨?_, ?_⟩⟩
  · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp (E.inverse.obj i).property.1
  · change (E.inverse.obj i).obj.hom ≫ (c.ι.app (E.inverse.obj i)).right ≫ iso.hom = _
    rw [← Category.assoc, Under.w]
    exact CommRingCat.hom_ext hf

/-- The map from the end trait to its affine chart is weakly étale. -/
theorem weaklyEtale_endTraitToChart (k : Type u) [Field k] (e : FourierEnd) :
    WeaklyEtale (endTraitToChart k e) := by
  have : WeaklyEtale (Spec.map (CommRingCat.ofHom (endChartCoordinate k e))) :=
    (WeaklyEtale.Spec_iff _).mpr (endChartIndEtale k e).weaklyEtale
  unfold endTraitToChart
  infer_instance

/-- The map from the end trait to the projective line is weakly étale. -/
theorem weaklyEtale_endTraitToProjectiveLine (k : Type u) [Field k] (e : FourierEnd) :
    WeaklyEtale (endTraitToProjectiveLine k e) := by
  have : WeaklyEtale (endTraitToChart k e) := weaklyEtale_endTraitToChart k e
  cases e <;> unfold endTraitToProjectiveLine <;> infer_instance

end Langlands.Henniart.Laumon
