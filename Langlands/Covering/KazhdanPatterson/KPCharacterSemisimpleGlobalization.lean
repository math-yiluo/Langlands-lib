import Langlands.BaseChange.TwistedCharacter.LocalCharacterDensity
import Langlands.BaseChange.TwistedCharacter.TwistedOrbitClosure
import Langlands.BaseChange.CharacterLocalValueConjugation
import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Covering.KazhdanPatterson.KPCharacterLift
import Langlands.Covering.KazhdanPatterson.LocalSplitSecondCountable

/-! # Character globalization for finite central covers of `GL_r` -/

noncomputable section

open Function Filter MeasureTheory Set Topology

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ}

/-- A local character density constant near a point gives the character value at that point. -/
theorem IsCharacterDensityOn.hasCharacterValue {Θ : G → ℂ} {U : Set G}
    (hΘ : IsCharacterDensityOn ρ hρ Θ U) (hU : IsOpen U) {x : G} (hx : x ∈ U)
    (hconst : ∀ᶠ z in 𝓝 x, Θ z = Θ x) : HasCharacterValue ρ hρ x (Θ x) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  intro μ _
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.mp hconst
  refine ⟨U ∩ W, hU.inter hWo, ⟨hx, hxW⟩, fun φ hφ => ?_⟩
  rw [(hΘ μ).2 φ (hφ.trans inter_subset_left), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : φ z = 0
  · simp [hz]
  · change φ z * Θ z = Θ x * φ z
    rw [hW z (hφ hz).2, mul_comm]

end Langlands.BaseChange

namespace Langlands.KazhdanPatterson

open BaseChange HarmonicAnalysis JacquetLanglands
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

namespace LocalSplitData

variable {E G : Type*} [Group E] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {π : E →* G} (D : LocalSplitData π)

/-- Any point in the closure of the conjugacy class of `π x` has a lift in the closure of
the conjugacy class of `x`, for a surjective closed projection. -/
theorem exists_mem_conjugacyClosure_lift (hπ : Surjective π)
    (hclosed : @IsClosedMap E G D.topology _ π) (x : E) {s : G}
    (hs : s ∈ closure (range fun a : G => a * π x * a⁻¹)) :
    letI := D.topology
    ∃ y ∈ closure (range fun a : E => a * x * a⁻¹), π y = s := by
  let := D.topology
  apply closure_minimal _ (hclosed _ isClosed_closure) hs
  rintro _ ⟨a, rfl⟩
  obtain ⟨b, rfl⟩ := hπ a
  exact ⟨b * x * b⁻¹, subset_closure (mem_range_self b), by rw [map_mul, map_mul, map_inv]⟩

end LocalSplitData

section Cover

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

/-- The conjugacy-class closure of an element of the cover contains a lift of an
adjoint-semisimple element of `GL_r(F)`. -/
theorem exists_semisimple_mem_cover_conjugacyClosure (hn : (n : F) ≠ 0) (x : σ.Extension) :
    letI := D.topology
    ∃ y ∈ closure (range fun a : σ.Extension => a * x * a⁻¹),
      Module.End.IsSemisimple
        (unitConjugationAlgEquiv (F := F) (projection σ y)).toLinearMap := by
  let := D.topology
  obtain ⟨s, hs, hss⟩ :
      ∃ s ∈ closure (range fun a : GeneralLinear r F =>
        a * projection σ x * (entrywiseAut (1 : F ≃ₐ[F] F) r a)⁻¹),
        Module.End.IsSemisimple (twistedMatrixConj (1 : F ≃ₐ[F] F) s).toLinearMap := by
    let := LocalGalois.localNormedField F
    have := LocalGalois.localNormedField_complete F
    exact twistedSemisimpleOrbitClosure F F 1 1 r one_pos (one_pow 1) (projection σ x)
  simp only [entrywiseAut_one_apply] at hs
  obtain ⟨y, hy, hys⟩ := D.exists_mem_conjugacyClosure_lift (projection_surjective σ)
    (isProperMap_projection σ D hn).isClosedMap x hs
  refine ⟨y, hy, ?_⟩
  rw [hys]
  exact hss

/-- A character has locally constant densities at regular points and a weighted bound in
a neighbourhood of each lift of an adjoint-semisimple element. -/
def HasSemisimpleCoverCharacterDensities {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V)
    (hρ : letI := D.topology; IsAdmissible ρ) : Prop :=
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∀ y : σ.Extension,
      Module.End.IsSemisimple
        (unitConjugationAlgEquiv (F := F) (projection σ y)).toLinearMap →
      ∃ U : Set σ.Extension, IsOpen U ∧ y ∈ U ∧ ∃ θ : σ.Extension → ℂ,
        IsCharacterDensityOn ρ hρ θ U ∧
        (∀ z ∈ U, IsRegularSemisimple (projection σ z) →
          ∀ᶠ w in 𝓝 z, θ w = θ z) ∧
        ∃ C : ℝ, ∀ z ∈ U, IsRegularSemisimple (projection σ z) →
          kpWeylDiscriminantFactor (projection σ z) * ‖θ z‖ ≤ C

/-- Local densities and weighted bounds around the lifts of adjoint-semisimple elements give
one global character function with regular values and locally bounded weighted norm. -/
theorem characterFunction_of_semisimple_cover_neighborhoods
    (hn : (n : F) ≠ 0) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ σ.Extension V)
    (hρ : letI := D.topology; IsAdmissible ρ)
    (hlocal : HasSemisimpleCoverCharacterDensities σ D ρ hρ) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    ∃ Θ : σ.Extension → ℂ, IsCharacterFunction ρ hρ Θ ∧
      (∀ g : σ.Extension, IsRegularSemisimple (projection σ g) →
        HasCharacterValue ρ hρ g (Θ g)) ∧
      ∀ g : σ.Extension, ∃ U ∈ 𝓝 g, ∃ C : ℝ, ∀ g' ∈ U,
        IsRegularSemisimple (projection σ g') →
          kpWeylDiscriminantFactor (projection σ g') * ‖Θ g'‖ ≤ C := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have : SecondCountableTopology σ.Extension := localSplit_secondCountableTopology σ D
  let S : Set σ.Extension := {y | Module.End.IsSemisimple
    (unitConjugationAlgEquiv (F := F) (projection σ y)).toLinearMap}
  let R : Set σ.Extension := {z | IsRegularSemisimple (projection σ z)}
  have hconj (a z : σ.Extension) (hz : z ∈ R) : a * z * a⁻¹ ∈ R := by
    change IsRegularSemisimple (projection σ (a * z * a⁻¹))
    rw [map_mul, map_mul, map_inv]
    simpa only [inv_inv] using (isRegularSemisimple_conj_iff (projection σ a)⁻¹
      (projection σ z)).2 hz
  have hclosure (x : σ.Extension) :
      ∃ y ∈ closure (range fun a : σ.Extension => a * x * a⁻¹), y ∈ S :=
    exists_semisimple_mem_cover_conjugacyClosure σ D hn x
  obtain ⟨Θ, hΘ, hΘconst⟩ := exists_characterFunction_of_conjugacyClosure S R hconj hclosure (by
    intro y hy
    obtain ⟨U, hU, hyU, θ, hθ, hθconst, _⟩ := hlocal y hy
    exact ⟨U, hU, hyU, θ, hθ, fun z hz => hθconst z hz.1 hz.2⟩)
  have hval (z : σ.Extension) (hz : z ∈ R) : HasCharacterValue ρ hρ z (Θ z) :=
    hΘ.hasCharacterValue (hΘconst z hz)
  refine ⟨Θ, hΘ, hval, fun x => ?_⟩
  obtain ⟨y, hy, hyS⟩ := hclosure x
  obtain ⟨U, hU, hyU, θ, hθ, hθconst, C, hC⟩ := hlocal y hyS
  obtain ⟨_, hzU, a, rfl⟩ := mem_closure_iff.mp hy U hU hyU
  let e := Distribution.conjugationHomeomorph a
  refine ⟨e ⁻¹' U, (hU.preimage e.continuous).mem_nhds hzU, C, fun z hz hreg => ?_⟩
  have hreg' : e z ∈ R := hconj a z hreg
  have hval' : HasCharacterValue ρ hρ (e z) (Θ z) := by
    simpa only [e, Distribution.conjugationHomeomorph_apply, inv_inv] using
      (hval z hreg).conjugate a⁻¹
  have heq : Θ z = θ (e z) :=
    hval'.unique (hθ.hasCharacterValue hU hz (hθconst _ hz hreg'))
  have hdisc : kpWeylDiscriminantFactor (projection σ (e z)) =
      kpWeylDiscriminantFactor (projection σ z) := by
    rw [kpWeylDiscriminantFactor, kpWeylDiscriminantFactor]
    simp only [e, Distribution.conjugationHomeomorph_apply, map_mul, map_inv,
      weylDiscriminant_conj]
  rw [heq, ← hdisc]
  exact hC _ hz hreg'

end Cover

end Langlands.KazhdanPatterson
