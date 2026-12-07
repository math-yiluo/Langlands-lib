import Langlands.Covering.GenuineBorelEisensteinUnfolding
import Langlands.Covering.GenuineBorelUnipotentSplitting
import Langlands.Covering.GenuineBorelColumnLift
import Langlands.Covering.KazhdanPatterson.KPEisensteinAbsoluteConvergenceProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinBorelInvarianceProof
import Langlands.Global.AdeleQuotientCompactProof

/-!
# The Borel constant term of the Kazhdan–Patterson Eisenstein series

In the range of absolute convergence, the constant term along the Borel subgroup of the
Eisenstein series of Kazhdan and Patterson is the sum over `w ∈ S_r` of the intertwining integrals
`I_w f`, and every intertwining integrand is integrable.
-/
noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField Topology
open Langlands.Covering.GenuineAutomorphic

universe u w

namespace Langlands.Covering.GenuineAutomorphic

/-- A space with a local homeomorphism to a locally compact space is weakly locally compact. -/
theorem weaklyLocallyCompactSpace_of_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [LocallyCompactSpace Y] {f : X → Y} (hf : IsLocalHomeomorph f) :
    WeaklyLocallyCompactSpace X where
  exists_compact_mem_nhds x := by
    obtain ⟨e, hx, rfl⟩ := hf x
    have hy : e x ∈ e.target := e.map_source hx
    obtain ⟨C, hC, hCt, hCc⟩ := local_compact_nhds (e.open_target.mem_nhds hy)
    refine ⟨e.symm '' C, hCc.image_of_continuousOn (e.continuousOn_symm.mono hCt), ?_⟩
    have h := e.symm.image_mem_nhds (x := e x) (by simpa using hy) hC
    rwa [e.left_inv hx] at h

end Langlands.Covering.GenuineAutomorphic

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- The constant term along the Borel subgroup on the Kazhdan–Patterson cover: the iterated
average `borelConstantTerm` over the lifts of the adelic block unipotent radicals given by
`kpNumberFieldUnipotentLiftFamily`. -/
def kpBorelConstantTerm (φ : D.cocycle.Extension → ℂ) : D.cocycle.Extension → ℂ :=
  letI := D.adelicTopology
  letI : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  borelConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) φ

/-- **The Borel expansion in the range of convergence.** For a finite coefficient group, a
quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸` with real exponent `l` in the dominant range of
`IsKPEisensteinDominant`, a section `f ∈ 𝓕₀(ω)` and a Haar measure `μ` on `𝔸_K` of covolume one,
every intertwining integrand of `f` at `g` is integrable, and the Borel constant term of the
Eisenstein series `E(·, f)` at `g` is `∑_{w ∈ S_r} I_w f (g)`. -/
theorem kpBorelConstantTerm_kpEisensteinSeries [Finite A] (hμ : IsCovolumeOneAdeleHaar μ)
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hdom : IsKPEisensteinDominant l)
    {f : D.cocycle.Extension → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (g : D.cocycle.Extension) :
    letI := D.adelicTopology
    letI : MeasurableSpace (Adeles K) := borel (Adeles K)
    (∀ w : Equiv.Perm (Fin r), Integrable
      (borelIntertwiningIntegrand (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) w f g)
      (Measure.pi fun _ => μ)) ∧
    kpBorelConstantTerm D hOpen hπ hA σ hσ (kpEisensteinSeries D σ f) g =
      ∑ w : Equiv.Perm (Fin r), borelIntertwiningIntegral
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w f g := by
  let := D.adelicTopology
  let : MeasurableSpace (Adeles K) := borel (Adeles K)
  have := D.adelic_isTopologicalGroup hOpen
  have : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  have : WeaklyLocallyCompactSpace D.cocycle.Extension :=
    weaklyLocallyCompactSpace_of_isLocalHomeomorph
      (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  set U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hn : 0 < n := Nat.pos_of_neZero n
  have hcent : (kpNumberFieldAdelicProjection D).ker ≤ Subgroup.center D.cocycle.Extension :=
    fun z hz => Subgroup.mem_center_iff.mpr fun y =>
      (kpNumberFieldAdelicProjection_ker_commute D z hz y).symm
  have hpow : ∀ z ∈ (kpNumberFieldAdelicProjection D).ker, z ^ n = 1 :=
    fun z hz => kpNumberFieldAdelicProjection_ker_pow D hA z hz
  have hsurj := kpNumberFieldAdelicProjection_surjective D
  set L := borelUnipotentSplitting hcent hpow hn hsurj
  have hlc : Continuous L.val := continuous_borelUnipotentSplitting hn hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hlrat := borelUnipotentSplitting_rational hn hcent hpow U hsurj
  have hcompat : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  have hfB := kpEisensteinSectionsBorelInvariance K n r A D c hOpen hπ hA σ hσ ω f hf
  have habs : HasSummableBorelMajorants σ f := fun C hC =>
    kpEisensteinAbsoluteConvergence K n r A D c hOpen hπ hA σ hσ ε ω l hω hl hdom f hf C hC
  obtain ⟨⟨hfc, -, -, -, hfu⟩, -⟩ := hf
  exact borelConstantTerm_genuineEisensteinSeries U L.val f hfc μ hμ hcompat hlc hlrat hfB habs
    hn hcent hpow L.property hfu g

end Langlands.KazhdanPatterson
