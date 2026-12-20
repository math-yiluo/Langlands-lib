import Langlands.Ngo.Hitchin.HitchinPicardStrata
import Langlands.Ngo.Hitchin.RegularNeutralComparisonProof
import Langlands.Ngo.Hitchin.NeutralTorusChartProof
import Langlands.Ngo.Hitchin.MarkedPicardModelsProof
import Langlands.Ngo.Hitchin.PointedPicardSheavesProof
import Langlands.Ngo.Hitchin.RegularPicardSheavesProof
import Langlands.Ngo.Hitchin.RegularPicardExtensionProof
import Langlands.Ngo.Hitchin.AnisotropicDescentProof
import Langlands.Ngo.Hitchin.CameralReducedProof
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothBaseChangeProof
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Picard components on the universal regular base and the anisotropic open -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry Langlands.Topology
open Langlands.AlgebraicGeometry.AlgebraicSpace

universe u v w d e f

namespace Langlands.Ngo.Hitchin

set_option maxHeartbeats 1600000 in
/-- Assemble the two geometric descriptions and the descent criterion using
one family of marked models. -/
theorem hitchinPicardStrata : HitchinPicardStrataStatement.{u, v, w, d, e, f} := by
  intro k₀ _ X₀ _ _ _ C₀ rs₀ A₀ _ _ e₀ J₀ J₀' _ _ _ _ i₀ hi₀
    k _ _ b _ _ X _ _ hX q h
  rw [evaluation_changeRepresentation h e₀]
  intro A C p rs a J J' i T π _ _ _ _ L _ _ σ hπ hσ W _ _ D _ _ φ P _ _ _ Z hZ hW
    I M _ N _ _ _ R H ρ K _ _ _ W₀ formulas rigid a₀ c₀ c
  have : Smooth X₀.hom := SmoothOfRelativeDimension.smooth 1 X₀.hom
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  have : IsProper X.hom := MorphismProperty.of_isPullback h ‹IsProper X₀.hom›
  have : LocallyOfFiniteType A.hom := inferInstanceAs (LocallyOfFiniteType (pullback.snd A₀.hom b))
  have : QuasiCompact A.hom := inferInstanceAs (QuasiCompact (pullback.snd A₀.hom b))
  have : Smooth J.X.hom := inferInstanceAs (Smooth (pullback.snd J₀.X.hom p))
  have : Smooth J'.X.hom := inferInstanceAs (Smooth (pullback.snd J₀'.X.hom p))
  have : IsAffineHom J.X.hom := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback J₀.X.hom p) ‹IsAffineHom J₀.X.hom›
  have : GeometricallyConnected (J.X.hom ∣_ rs) := by
    obtain ⟨_, sq⟩ := CameralReducedProof.isPullback_restrict_pullbackSnd J₀.X.hom p rs₀
    exact MorphismProperty.of_isPullback sq.flip ‹GeometricallyConnected (J₀.X.hom ∣_ rs₀)›
  have hi : IsRelativeIdentityComponent J.toGrp (CommGroupScheme.groupHom i) :=
    RelativeIdentityComponent.smoothBaseChange _ J₀.toGrp ‹Smooth J₀.X.hom› J₀'.toGrp
      (CommGroupScheme.groupHom i₀) hi₀ _ p
  have : Finite (SemidirectProduct W D φ) :=
    Finite.of_equiv (W × D) SemidirectProduct.equivProd.symm
  obtain ⟨H', hH', -⟩ := (neutralTorusChart _ X C rs J J' i hi).2 T π P M H
  obtain ⟨Y, m, V, hV, hm⟩ := markedPicardModels k X hX A T C π rs L σ hπ hσ W D φ P Z hZ hW
    a J J' i hi I M N R H H' ρ K W₀ (formulas H' hH') rigid
  let Mark := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X
  have marked (x : Mark) :
      ∃ (S : RadicialStratification (pointedNormalization X rs a π (fixedMark X x A) m).hom)
        (E : MarkedPicardModels X rs a π P J J' R ρ W₀ x),
        E.strata = S.strata ∧ E.full.chart = H ∧ CompatibleTorusCharts i E.neutral.chart H ∧
          IsPointedMonodromy X rs a π x Z σ hπ E.r E.strata E.label := by
    obtain ⟨r, hr⟩ := LangWeil.SpaceFamily.exists_lift_of_surjective P.hom (Ω := k) x.left
    obtain ⟨S, -⟩ := (hm x).1
    obtain ⟨E, rfl, hS, he, he', hp⟩ := (hm x).2 r hr S
    exact ⟨S, E, hS, he, he'.symm ▸ hH', hp⟩
  choose S E hE using marked
  have compat (x : Mark) : CompatibleTorusCharts i (E x).neutral.chart (E x).full.chart := by
    rw [(hE x).2.1]
    exact (hE x).2.2.1
  obtain ⟨⟨F⟩, ⟨F'⟩⟩ := (regularPicardSheaves k X A T C π rs P a J J' i hi I M N R _ ρ K W₀ E).1
  obtain ⟨⟨g, hg, -⟩, hext⟩ :=
    regularPicardExtension k X A T C π rs P a J J' i hi I M N R _ ρ K W₀ E compat F' F
  obtain ⟨hepi, hchart⟩ := hext g hg
  have hf := (regularNeutralComparison _ X₀ _ C₀ rs₀ c₀ J₀ J₀' i₀ hi₀
    (genericallyRegular_regularParameter X₀ rs₀ a₀)).2.2.2.1
  let j := (Over.mapPullbackAdj b).counit.app A₀
  have hj : IsPullback j.left A.hom A₀.hom b := IsPullback.of_hasPullback A₀.hom b
  obtain ⟨hU, l, hl, hint, hsurj, hres⟩ :=
    anisotropicDescent _ X₀ A₀ C₀ rs₀ a₀ J₀ J₀' hf k b X q h A j hj
      T π P J J' (CommGroupScheme.groupHom i) hi (Iso.refl _) I M N R _ ρ K W₀
      (fun x => (E x).strata) (fun x => (E x).label) (fun x => (E x).mono)
      (fun x => ⟨(E x).r, (E x).lift, (E x).full, (E x).neutral, (E x).neutralDual, (E x).fullDual⟩)
  refine ⟨hU, l, hl, hint, hsurj, F', F, g, hg, hepi, Y, m, V, hV, ?_⟩
  intro x
  obtain ⟨hn, hfull, -⟩ := pointedPicardSheaves k X A T C π rs P a x (E x).r (E x).lift
    J J' (CommGroupScheme.groupHom i) hi I M N R (E x).full (E x).neutral
    (E x).strata _ ρ K W₀ (E x).label (E x).mono (E x).neutralDual (E x).fullDual
  exact ⟨S x, E x, (hE x).1, (hE x).2.1, (hE x).2.2.1, (hE x).2.2.2,
    ⟨hn, hfull, hchart x⟩, fun U hU' => hres U hU' x⟩

end Langlands.Ngo.Hitchin
