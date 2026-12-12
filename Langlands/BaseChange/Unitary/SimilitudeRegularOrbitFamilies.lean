import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.Topology.LocallyProfinite
import Langlands.TraceFormula.TwistedOrbital

/-! # Integration of regular orbit families -/

noncomputable section

set_option autoImplicit false

open Langlands.HarmonicAnalysis Langlands.Topology Filter MeasureTheory Set Topology
open Langlands.QuotientIntegration Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

section OrbitFamily

variable {B G : Type*} [Group G] (θ : G →* G) (s : B → G)
  {H : Subgroup G} (hH : ∀ b, H ≤ twistedCentralizer θ (s b))

/-- Twisted conjugation of a family of representatives on a common quotient. -/
def twistedOrbitFamily (p : B × LeftQuotient H) : G :=
  descend H (fun x => twistedConj θ x (s p.1)) (fun c x => by
    rw [← twistedConj_mul]
    have hc : twistedConj θ c.val (s p.1) = s p.1 := hH p.1 c.property
    rw [hc]) p.2

@[simp] theorem twistedOrbitFamily_mk (b : B) (x : G) :
    twistedOrbitFamily θ s hH (b, leftQuotientMap H x) = twistedConj θ x (s b) :=
  rfl

variable [TopologicalSpace B] [TopologicalSpace G] [IsTopologicalGroup G]

theorem continuous_twistedOrbitFamily (hθ : Continuous θ) (hs : Continuous s) :
    Continuous (twistedOrbitFamily θ s hH) := by
  refine ((IsOpenQuotientMap.id.prodMap (leftQuotient_isOpenQuotientMap H)).continuous_comp_iff).mp ?_
  change Continuous (fun p : B × G => twistedConj θ p.2 (s p.1))
  exact (continuous_snd.inv.mul (hs.comp continuous_fst)).mul (hθ.comp continuous_snd)

end OrbitFamily

/-- A continuous recovery of one closed orbit embedding bounds the quotient
coordinates of a compactly supported test uniformly on compact parameter patches. -/
theorem integrable_locallyConstant_of_orbit_recovery
    {B Q X Y : Type*} [TopologicalSpace B] [T2Space B] [TopologicalSpace Q] [T2Space Q]
    [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Q] [OpensMeasurableSpace Q]
    (hB : HasCompactOpenNeighborhoodBasis B)
    (a : B × Q → X) (ha : Continuous a) (e : Q → Y) (he : IsClosedEmbedding e)
    (recover : B × X → Y) (hrec : Continuous recover)
    (hre : ∀ b q, recover (b, a (b, q)) = e q)
    (ν : Measure Q) [IsFiniteMeasureOnCompacts ν] (f : SchwartzBruhat X) :
    (∀ b, Integrable (fun q => f (a (b, q))) ν) ∧
      IsLocallyConstant (fun b => ∫ q, f (a (b, q)) ∂ν) := by
  have localIntegral (b : B) :
      Integrable (fun q => f (a (b, q))) ν ∧
        ∃ W : Set B, IsOpen W ∧ b ∈ W ∧
          ∀ b' ∈ W, (∫ q, f (a (b', q)) ∂ν) = ∫ q, f (a (b, q)) ∂ν := by
    obtain ⟨C, hbC, hCo, hCc, -⟩ := hB b univ univ_mem
    let c : C := ⟨b, hbC⟩
    let V := e ⁻¹' (recover '' (C ×ˢ tsupport (f : X → ℂ)))
    have hV : IsCompact V :=
      he.isCompact_preimage ((hCc.prod f.hasCompactSupport).image hrec)
    let : CompactSpace C := isCompact_iff_compactSpace.mp hCc
    let g : SchwartzBruhat (C × Q) :=
      ⟨fun p => f (a (p.1.val, p.2)),
        f.locallyConstant.comp_continuous (ha.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)),
        HasCompactSupport.of_support_subset_isCompact
          ((isCompact_univ (X := C)).prod hV)
          (fun p hp => ⟨mem_univ _, ⟨(p.1.val, a (p.1.val, p.2)),
            ⟨p.1.property, subset_tsupport _ hp⟩, hre _ _⟩⟩)⟩
    refine ⟨(g.sliceSnd c).integrable ν, ?_⟩
    obtain ⟨U, hUo, hcU, hU⟩ := (g.partialIntegral ν).locallyConstant.exists_open c
    refine ⟨Subtype.val '' U, hCo.isOpenMap_subtype_val U hUo, ⟨c, hcU, rfl⟩, ?_⟩
    rintro _ ⟨b', hb'U, rfl⟩
    exact hU b' hb'U
  exact ⟨fun b => (localIntegral b).1,
    (IsLocallyConstant.iff_exists_open _).mpr fun b => (localIntegral b).2⟩

end Langlands.BaseChange.Unitary
