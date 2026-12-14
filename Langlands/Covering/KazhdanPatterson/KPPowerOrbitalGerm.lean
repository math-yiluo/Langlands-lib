import Langlands.Covering.KazhdanPatterson.KPPowerSliceGerm
import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization

/-! # Normalized power matching on a neighborhood of a semisimple unit -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration Filter _root_.Topology HarmonicAnalysis UnitConjugation
open BaseChange (unitConjugationAlgEquiv)
open Module _root_.Polynomial

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A] [IsModuleTopology F A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] [IsSemisimpleRing A]

set_option maxHeartbeats 600000 in
/-- Conjugate orbits match for the same test and Haar measure, with the stabilizer
transported by the given inner automorphism. -/
theorem kpOrbitalMatchInner {x : A} (hx : x ∈ regularSet F A) (u : Aˣ)
    (μ : Measure Aˣ) [μ.IsHaarMeasure] (g : SchwartzBruhat A) :
    KPOrbitalMatchVia (unitConjugationAlgEquiv (F := F) u).toAlgHom μ μ g g x
      (conjugationHomeomorph u x) := by
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
  let : LocallyCompactSpace Aˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology A := secondCountableTopology_of_finiteDimensional F A
  let : SecondCountableTopology Aˣ := hVal.isEmbedding.secondCountableTopology
  let : μ.IsMulRightInvariant := unitGroupUnimodularity F A μ
  let i := unitConjugationAlgEquiv (F := F) u
  let Θ : Aˣ ≃ₜ* Aˣ := unitsContinuousMulEquiv i.symm.toRingEquiv
    (IsModuleTopology.continuous_of_linearMap i.symm.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap i.toLinearMap)
  have hm : μ.map Θ = μ := by
    have he : (Θ : Aˣ → Aˣ) = (· * u) ∘ (u⁻¹ * ·) := funext fun _ => Units.ext rfl
    rw [he, ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  have hH (γ : Aˣ) : Θ γ ∈ conjugationCentralizer x ↔ γ ∈ conjugationCentralizer (i x) := by
    rw [mem_conjugationCentralizer_iff, mem_conjugationCentralizer_iff]
    change i.symm (γ : A) * x = x * i.symm (γ : A) ↔ _
    rw [← i.injective.eq_iff, map_mul, map_mul, i.apply_symm_apply]
  let H := conjugationCentralizer (i x)
  let J := conjugationCentralizer x
  let E := subgroupEquiv Θ hH
  refine ⟨E.symm, fun _ => rfl, ?_⟩
  change KPOrbitalMatchAt F μ μ g g x (i x) E.symm
  intro _ _ μH _ _ ν hν hconv
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let ν' := ν.map (cosetHomeomorph Θ hH)
  let μJ := μH.map E
  have : μJ.IsHaarMeasure := E.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E μH
  have hpres : MeasurePreserving E.symm μJ μH := by
    have he : Measurable (E : H → J) := E.continuous.measurable
    have he' : Measurable (E.symm : J → H) := E.symm.continuous.measurable
    refine ⟨he', ?_⟩
    change (μH.map E).map E.symm = μH
    rw [Measure.map_map he' he, show (E.symm : J → H) ∘ E = id from funext E.symm_apply_apply,
      Measure.map_id]
  have hcompat : IsCompatible J μ μJ ν' := by
    rw [← hm]
    exact isCompatible_map_cosetHomeomorph Θ hH μ μH ν hν
  have : ν'.Regular := hcompat.regular
  have hconv' : OrbitalIntegralConverges x ν' := regularOrbitalConvergence (F := F) x hx ν'
  refine ⟨borel _, ⟨rfl⟩, μJ, inferInstance, inferInstance, ν', hconv', hpres, hcompat, ?_⟩
  rw [kpLieDelta, kpLieDelta, adjointEta_algEquiv i x]
  congr 1
  rw [← (isConjugationInvariant_iff _).mp
    (orbitalDistribution_isConjugationInvariant x ν' hcompat.right_invariant hconv') u g]
  apply integral_orbitalIntegrand_map_cosetHomeomorph Θ hH g
    (Hecke.TestFunction.pullback (conjugationHomeomorph u) g) _ ν
  intro γ
  change g (↑γ⁻¹ * i x * ↑γ) = g (i (i.symm ↑γ⁻¹ * x * i.symm ↑γ))
  rw [map_mul, map_mul, i.apply_symm_apply, i.apply_symm_apply]

omit [IsModuleTopology F A] [MeasurableSpace Aˣ] [BorelSpace Aˣ] [IsSemisimpleRing A]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem regular_conj_iff (u : Aˣ) (x : A) :
    conjugationHomeomorph u x ∈ regularSet F A ↔ x ∈ regularSet F A := by
  let i := unitConjugationAlgEquiv (F := F) u
  change i x ∈ regularSet F A ↔ _
  rw [mem_regularSet_iff, charpoly_adjointEndomorphism_algEquiv i x,
    lieAlgebraRank_algEquiv i, mem_regularSet_iff]

/-- Simultaneous conjugation preserves a match via the identity. -/
theorem KPOrbitalMatchVia.conjugate {x y : A} {μ : Measure Aˣ} [μ.IsHaarMeasure]
    {g f : SchwartzBruhat A} (h : KPOrbitalMatchVia (AlgHom.id F A) μ μ g f x y)
    (hx : x ∈ regularSet F A) (hy : y ∈ regularSet F A) (u : Aˣ) :
    KPOrbitalMatchVia (AlgHom.id F A) μ μ g f (conjugationHomeomorph u x)
      (conjugationHomeomorph u y) :=
  ((kpOrbitalMatchInner hy u μ g).trans h).cancel (kpOrbitalMatchInner hx u μ f)
    ((regular_conj_iff u x).mpr hx)

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}

omit [MeasurableSpace Aˣ] [BorelSpace Aˣ] [IsSemisimpleRing A] in
/-- A conjugation-stable condition holding near the center of the semisimple slice
holds near the same point in the full algebra. -/
theorem kpEventuallyOfSlice [Nontrivial A] (s : Aˣ)
    (hs : (_root_.Algebra.lmul F A s.val).IsSemisimple) {P : A → Prop}
    (hconj : ∀ (u : Aˣ) (z : A), P z → P (conjugationHomeomorph u z))
    (h : ∀ᶠ X : C(F, s.val) in 𝓝 0, P (kpUnitChart s X.val)) : ∀ᶠ z in 𝓝 s.val, P z := by
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  obtain ⟨U, hU⟩ := kpSemisimpleSlice_exists F s.val hs
  let B := C(F, s.val)
  let t : Bˣ :=
    { val := ⟨s.val, by simp [B, Subalgebra.mem_centralizer_iff]⟩
      inv := ⟨↑s⁻¹, by simp [B, Subalgebra.mem_centralizer_iff]⟩
      val_inv := Subtype.ext (Units.mul_inv s)
      inv_val := Subtype.ext (Units.inv_mul s) }
  let p : Aˣ × U := (1, ⟨t.val, hU.center⟩)
  let φ : Aˣ × U → A := fun q => conjugationHomeomorph q.1 q.2.val.val
  have hp : φ p = s.val := by change conjugationHomeomorph 1 s.val = _; simp
  let ψ : Aˣ × U → B := fun q => (kpUnitChart t).symm q.2.val
  have hψ : Tendsto ψ (𝓝 p) (𝓝 0) := by
    have hc : Continuous ψ := (kpUnitChart t).symm.continuous.comp
      (continuous_subtype_val.comp continuous_snd)
    have he : ψ p = 0 := by change (↑t⁻¹ : B) * t.val - 1 = 0; simp
    exact he ▸ hc.tendsto p
  have hP : ∀ᶠ q in 𝓝 p, P (φ q) := by
    filter_upwards [hψ.eventually h] with q hq
    apply hconj q.1 q.2.val.val
    change P (kpUnitChart t ((kpUnitChart t).symm q.2.val)).val at hq
    rwa [Homeomorph.apply_symm_apply] at hq
  have him : φ '' {q | P (φ q)} ∈ 𝓝 (φ p) := hU.openMap.image_mem_nhds hP
  rw [hp] at him
  filter_upwards [him] with z hz
  obtain ⟨q, hq, rfl⟩ := hz
  exact hq

/-- The two tests match under the power map on the regular-power locus in a
neighborhood of `s` in the full algebra. -/
def KPPowerOrbitalGerm (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra F A] [FiniteDimensional F A]
    (n : ℕ) (s : Aˣ) (μ : Measure Aˣ) (g f : SchwartzBruhat A) : Prop :=
  ∀ᶠ z in 𝓝 s.val, z ^ n ∈ regularSet F A → z ∈ regularSet F A ∧
    KPOrbitalMatchVia (AlgHom.id F A) μ μ g f z (z ^ n)

/-- Regular powers in a full neighborhood of a semisimple root satisfy the same
normalized orbital comparison as those on the slice. -/
theorem KPPowerSliceGerm.ambient [Nontrivial A] {s : Aˣ}
    (hs : (_root_.Algebra.lmul F A s.val).IsSemisimple)
    {n : ℕ} {μ : Measure Aˣ} [μ.IsHaarMeasure] {g f : SchwartzBruhat A}
    (h : KPPowerSliceGerm F n s μ g f) : KPPowerOrbitalGerm F n s μ g f := by
  unfold KPPowerOrbitalGerm
  refine kpEventuallyOfSlice s hs ?_ h
  intro u z hz hu
  have he : (conjugationHomeomorph u z) ^ n = conjugationHomeomorph u (z ^ n) :=
    (map_pow (unitConjugationAlgEquiv (F := F) u) z n).symm
  rw [he] at hu ⊢
  have hp := (regular_conj_iff u _).mp hu
  obtain ⟨hr, hm⟩ := hz hp
  exact ⟨(regular_conj_iff u _).mpr hr, hm.conjugate hr hp u⟩

variable {M : Type*} [AddCommGroup M] [Module F M] [FiniteDimensional F M] [Nontrivial M]
  [TopologicalSpace (End F M)] [IsModuleTopology F (End F M)] [IsTopologicalRing (End F M)]
  [MeasurableSpace (End F M)ˣ] [BorelSpace (End F M)ˣ] {n r : ℕ} {c : ℤ} {ζ : F}

/-- One test matches the normalized orbital integrals at all regular powers near
any semisimple unit, even if its own power is singular. -/
theorem kpPowerOrbitalGerm (h : KPMezoAssumptionOne n r c) (hr : finrank F M ≤ r)
    (hζ : IsPrimitiveRoot ζ n) (hn : (n : F) ≠ 0) (s : (End F M)ˣ)
    (hs : s.val.IsSemisimple) (μ : Measure (End F M)ˣ) [μ.IsHaarMeasure]
    (g : SchwartzBruhat (End F M)) : ∃ f, KPPowerOrbitalGerm F n s μ g f := by
  have : IsSemisimpleRing (End F M) := IsSemisimpleRing.moduleEnd F M
  obtain ⟨f, hf⟩ := kpPowerSliceGerm h hr hζ hn s hs μ g
  refine ⟨f, hf.ambient ?_⟩
  apply End.isSemisimple_of_squarefree_aeval_eq_zero hs.minpoly_squarefree
  rw [aeval_algHom_apply, minpoly.aeval, map_zero]

end Langlands.KazhdanPatterson
