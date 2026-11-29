import Langlands.Geometry.Analytic.GroundFieldExtensionRetainedCharts
import Langlands.Geometry.Analytic.GroundFieldExtensionConeAlignment
import Langlands.Geometry.Analytic.GroundFieldExtensionConeChartLift
import Langlands.Geometry.Analytic.CompatibleOriginalDomainDescent

/-! # Complete refined cone lifts after scalar extension -/

noncomputable section

universe u u' v

namespace Langlands.Analytic.FibreProduct.GroundFieldExtension

open Set AffinoidAtlasPresentation IndexedAffinoidAtlas.OriginalChartDomain
open AffinoidAtlasPresentation.GroundFieldExtension (retainedPresentation retainedMap)
open scoped Topology

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {A B C : AffinoidAtlasPresentation.{u, v, v} K}
  (f : CompatibleStrongHom A C) (g : CompatibleStrongHom B C)
  (L : Type u') [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {T : AffinoidAtlasPresentation.{u', max u' v, max u' v} L}

local notation "Aₗ" => retainedPresentation K L A
local notation "Bₗ" => retainedPresentation K L B
local notation "Cₗ" => retainedPresentation K L C
local notation "F" => retainedMap K L f
local notation "G" => retainedMap K L g

/-- Nonempty extension-field source charts aligned to original good pairs. -/
def ExtendedConeDomainIndex (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ)) :
    Type (max u' v) :=
  {i : T.atlas.Index // alignedExtensionSourceCharts L f g a b i ∧
    (range (T.atlas.chart i)).Nonempty}

/-- The actual original chart domain of a nonempty aligned source chart. -/
def extendedConeDomain {a : CompatibleStrongHom T (Aₗ)} {b : CompatibleStrongHom T (Bₗ)}
    (i : ExtendedConeDomainIndex f g L a b) : T.atlas.OriginalChartDomain :=
  ofChart i.val

private theorem extendedConeDomain_nonempty
    {a : CompatibleStrongHom T (Aₗ)} {b : CompatibleStrongHom T (Bₗ)}
    (i : ExtendedConeDomainIndex f g L a b) :
    Nonempty (BanachSpectrum (T.atlas.algebra i.val)) := by
  obtain ⟨_, s, _⟩ := i.property.2
  exact ⟨s⟩

/-- Removing empty source charts retains the finite neighbourhood cover. -/
theorem extendedConeDomain_locallyRefines
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hT : T.atlas.HasAllLocalDomains) (hA : A.atlas.HasAllLocalDomains)
    (hB : B.atlas.HasAllLocalDomains) (hab : a.comp (F) = b.comp (G)) :
    AtlasTopology.LocallyRefines
      (range (fun i : ExtendedConeDomainIndex f g L a b => (extendedConeDomain f g L i).carrier))
      {univ} := by
  have he (y : T.space) : (F).baseMap (a.baseMap y) = (G).baseMap (b.baseMap y) :=
    congrArg (fun k : CompatibleStrongHom T (Cₗ) => k.baseMap y) hab
  rintro _ rfl x _
  obtain ⟨σ, hf, hs, hm, hn⟩ := (T.atlas.isNet_selectedChartFamily _
    (alignedExtensionSourceCharts_locallyRefining f g L a b hT hA hB he)).1 x
  refine ⟨σ, hf, ?_, fun V hV => ⟨subset_univ _, hm V hV⟩, ?_⟩
  · intro V hV
    obtain ⟨i, hi⟩ := hs hV
    refine ⟨⟨i.val, i.property, ?_⟩, hi⟩
    change range (T.atlas.chart i.val) = V at hi
    rw [hi]
    exact ⟨x, hm V hV⟩
  · simpa only [nhdsWithin_univ] using hn

variable [Small.{v} (chartSystem f g).Space]
  (hA : A.atlas.HasAllLocalDomains) (hB : B.atlas.HasAllLocalDomains)
  (hC : C.atlas.HasAllLocalDomains) (hT : T.atlas.HasAllLocalDomains)

local notation "Pₗ" => retainedPresentation K L (smallPresentation f g hA hB hC)
local notation "p" => extendedSmallFst f g hA hB hC L
local notation "q" => extendedSmallSnd f g hA hB hC L

/-- Choose the aligned pair and use its extended bounded pushout lift on
the actual source chart domain. -/
def extendedConeDomainLift (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (i : ExtendedConeDomainIndex f g L a b) :
    CompatibleStrongHom (T.originalDomainPresentation (extendedConeDomain f g L i)) (Pₗ) :=
  let r := Classical.choose i.property.1
  let hr := Classical.choose_spec i.property.1
  extendedConeChartLift f g hA hB hC L r a b hab hT i.val hr.1 hr.2.1 hr.2.2
    (extendedConeDomain_nonempty f g L i)

theorem extendedConeDomainLift_comp_fst
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (i : ExtendedConeDomainIndex f g L a b) :
    (extendedConeDomainLift f g L hA hB hC hT a b hab i).comp (p) =
      a.restrictSubspace (extendedConeDomain f g L i).carrier (extendedConeDomain f g L i).is_domain :=
  extendedConeChartLift_comp_fst f g hA hB hC L _ a b hab hT i.val _ _ _
    (extendedConeDomain_nonempty f g L i)

theorem extendedConeDomainLift_comp_snd
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (i : ExtendedConeDomainIndex f g L a b) :
    (extendedConeDomainLift f g L hA hB hC hT a b hab i).comp (q) =
      b.restrictSubspace (extendedConeDomain f g L i).carrier (extendedConeDomain f g L i).is_domain :=
  extendedConeChartLift_comp_snd f g hA hB hC L _ a b hab hT i.val _ _ _
    (extendedConeDomain_nonempty f g L i)

/-- The local maps agree as entire maps on the actual overlap domain,
by joint uniqueness of the scalar-extended projections. -/
theorem extendedConeDomainLift_overlap
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) (i j : ExtendedConeDomainIndex f g L a b) :
    (extendedConeDomainLift f g L hA hB hC hT a b hab i).restrictOriginalDomain
        (inf_le_left : extendedConeDomain f g L i ⊓ extendedConeDomain f g L j ≤
          extendedConeDomain f g L i) =
      (extendedConeDomainLift f g L hA hB hC hT a b hab j).restrictOriginalDomain
        (inf_le_right : extendedConeDomain f g L i ⊓ extendedConeDomain f g L j ≤
          extendedConeDomain f g L j) := by
  apply extendedSmall_hom_ext f g hA hB hC L
  · rw [← CompatibleStrongHom.restrictOriginalDomain_comp,
      ← CompatibleStrongHom.restrictOriginalDomain_comp,
      extendedConeDomainLift_comp_fst, extendedConeDomainLift_comp_fst,
      CompatibleStrongHom.restrictSubspace_restrictOriginalDomain,
      CompatibleStrongHom.restrictSubspace_restrictOriginalDomain]
  · rw [← CompatibleStrongHom.restrictOriginalDomain_comp,
      ← CompatibleStrongHom.restrictOriginalDomain_comp,
      extendedConeDomainLift_comp_snd, extendedConeDomainLift_comp_snd,
      CompatibleStrongHom.restrictSubspace_restrictOriginalDomain,
      CompatibleStrongHom.restrictSubspace_restrictOriginalDomain]

/-- The local lifts form a full strong matching family. -/
def extendedConeMatchingFamily
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) :
    OriginalDomainStrongMatchingFamily T (Pₗ)
      (fun i : ExtendedConeDomainIndex f g L a b => extendedConeDomain f g L i) where
  localMap i := (extendedConeDomainLift f g L hA hB hC hT a b hab i).toStrongHom
  overlap i j := congrArg CompatibleStrongHom.toStrongHom
    (extendedConeDomainLift_overlap f g L hA hB hC hT a b hab i j)

/-- The original source selection for the finite local refinements. -/
def extendedConeSourceSelection
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) : T.atlas.RefiningSelection :=
  domainCoverSourceSelection
    (fun i : ExtendedConeDomainIndex f g L a b => extendedConeDomain f g L i)
    (extendedConeDomain_locallyRefines f g L a b hT hA hB hab)

/-- The complete compatible lift on the constructed original source
refinement after extending the small fibre product. -/
def extendedRefinedConeLift
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) :
    CompatibleStrongHom
      (T.refiningSubpresentation (extendedConeSourceSelection f g L hA hB hT a b hab)) (Pₗ) :=
  (extendedConeMatchingFamily f g L hA hB hC hT a b hab).compatibleRefinedGlue hT
    (extendedConeDomain_locallyRefines f g L a b hT hA hB hab)

/-- The glued first projection recovers the first full cone leg on the
selected source atlas. -/
theorem extendedRefinedConeLift_comp_fst
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) :
    (extendedRefinedConeLift f g L hA hB hC hT a b hab).comp (p) =
      a.restrictSubatlasSource (extendedConeSourceSelection f g L hA hB hT a b hab).carrier
        (extendedConeSourceSelection f g L hA hB hT a b hab).locally_refining := by
  apply OriginalDomainStrongMatchingFamily.compatibleRefinedGlue_comp
  intro i
  exact extendedConeDomainLift_comp_fst f g L hA hB hC hT a b hab i

/-- The glued second projection recovers the other full cone leg. -/
theorem extendedRefinedConeLift_comp_snd
    (a : CompatibleStrongHom T (Aₗ)) (b : CompatibleStrongHom T (Bₗ))
    (hab : a.comp (F) = b.comp (G)) :
    (extendedRefinedConeLift f g L hA hB hC hT a b hab).comp (q) =
      b.restrictSubatlasSource (extendedConeSourceSelection f g L hA hB hT a b hab).carrier
        (extendedConeSourceSelection f g L hA hB hT a b hab).locally_refining := by
  apply OriginalDomainStrongMatchingFamily.compatibleRefinedGlue_comp
  intro i
  exact extendedConeDomainLift_comp_snd f g L hA hB hC hT a b hab i

end Langlands.Analytic.FibreProduct.GroundFieldExtension
