import Langlands.BaseChange.SigmaLiftCharacterIdentity.Reduction
import Langlands.BaseChange.DegreeOneSigmaLiftFromCharacter
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Representation.CuspidalSupport.GroupTransport
import Langlands.Representation.Character.WeightedTest
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityStatement

/-!
# The identity σ-lift for an algebra isomorphic to the base field

`isSigmaLift_of_ringEquiv_of_characterLocalIntegrability` gives the identity σ-lift for an
algebra isomorphic to the base field, from the local integrability of characters.
`characterLocalIntegrability_of_twisted` derives that local integrability from its twisted
form for the trivial extension. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands

universe u uE uV uW

/-- Let `E` be a topological `F`-algebra with a bicontinuous ring isomorphism `κ : E ≃+* F`
that is the identity on `F`, and let `τ` be the identity automorphism of `E`. Given local
integrability of characters, a representation of `GL_n(E)` equivalent to `π ∘ κ` is a σ-lift
of the irreducible admissible representation `π` of `GL_n(F)`, with the identity intertwiner
and constant one. -/
theorem isSigmaLift_of_ringEquiv_of_characterLocalIntegrability
    (hchar : CharacterLocalIntegrabilityStatement.{u, uV})
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {E : Type uE} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    {n : ℕ} [T2Space (GeneralLinear n E)] [LocallyCompactSpace (GeneralLinear n E)]
    [TotallyDisconnectedSpace (GeneralLinear n E)]
    (κ : E ≃+* F) (hκ : Continuous κ) (hκ' : Continuous κ.symm)
    (hκa : ∀ a : F, κ (algebraMap F E a) = a) (hcont : Continuous (algebraMap F E))
    (τ : E ≃ₐ[F] E) (hτ : ∀ x, τ x = x)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π) (hI : π.IsIrreducible)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (GeneralLinear n E) W) (hρ : IsAdmissible ρ)
    (ε : ρ.Equiv (π.comp (generalLinearRingEquiv (n := n) κ hκ hκ').toMonoidHom)) :
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∃ A : SigmaIntertwiner τ n ρ, IsSigmaLift τ 1 π hπ ρ hρ A 1 := by
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  obtain rfl : τ = 1 := AlgEquiv.ext hτ
  let A : SigmaIntertwiner (1 : E ≃ₐ[F] E) n ρ :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ W) fun g => by
      ext x
      simp [entrywiseAut_one_apply]
  obtain ⟨A₀, hA₀, -, hlift⟩ := isSigmaLift_self_of_characterLocalIntegrability hchar F n π hπ hI
  refine ⟨A, one_ne_zero, ?_⟩
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro μF _ μE _ φ f hconc
  let κG : GeneralLinear n E ≃ₜ* GeneralLinear n F := generalLinearRingEquiv κ hκ hκ'
  have hρ' : IsAdmissible (π.comp κG.toMonoidHom) := isAdmissible_comp_continuousMulEquiv π κG hπ
  let := κG.isHaarMeasure_map μE
  have h1 : twistedDistribution μE ρ hρ A.toLinearMap φ =
      Character.distribution μE ρ hρ φ := by
    change twistedDistribution μE ρ hρ 1 φ = _
    rw [twistedDistribution_one]
  rw [h1, one_mul, Character.distribution_eq_of_equiv μE hρ hρ' ε,
    distribution_comp_equiv κG μE π hπ hρ' φ]
  -- Move the concordant pair from `(E, F)` to `(F, F)`.
  have hι : ∀ a : F, κ.symm (algebraMap F F a) = algebraMap F E ((RingEquiv.refl F) a) := by
    intro a
    apply κ.injective
    rw [RingEquiv.apply_symm_apply, hκa]
    rfl
  have hc := (concordanceRingEquiv (σ := (1 : F ≃ₐ[F] F)) (σ' := (1 : E ≃ₐ[F] E)) (l := 1)
    (RingEquiv.refl F) κ.symm continuous_id continuous_id hκ' hκ hι (fun _ => rfl)
    continuous_id hcont μF (μE.map κG) (φ : GeneralLinear n E → ℂ)
    (f : GeneralLinear n F → ℂ)).2
  have hmapF : Measure.map (generalLinearRingEquiv (n := n) (RingEquiv.refl F) continuous_id
      continuous_id) μF = μF := by
    have : (generalLinearRingEquiv (n := n) (RingEquiv.refl F) continuous_id continuous_id :
        GeneralLinear n F → GeneralLinear n F) = id := by
      funext g
      apply Units.ext
      ext i j
      rfl
    rw [this, Measure.map_id]
  have hmapE : Measure.map (generalLinearRingEquiv (n := n) κ.symm hκ' hκ) (μE.map κG) = μE := by
    have hcomp : ((generalLinearRingEquiv (n := n) κ.symm hκ' hκ :
        GeneralLinear n F → GeneralLinear n E) ∘ (κG : GeneralLinear n E → GeneralLinear n F)) =
        id := by
      funext g
      apply Units.ext
      ext i j
      exact κ.symm_apply_apply _
    calc Measure.map (generalLinearRingEquiv (n := n) κ.symm hκ' hκ) (μE.map κG)
        = μE.map ((generalLinearRingEquiv (n := n) κ.symm hκ' hκ :
            GeneralLinear n F → GeneralLinear n E) ∘ (κG : GeneralLinear n E → GeneralLinear n F)) :=
          Measure.map_map (map_continuous (generalLinearRingEquiv (n := n) κ.symm hκ' hκ)).measurable
            (map_continuous κG).measurable
      _ = μE := by rw [hcomp, Measure.map_id]
  rw [hmapF, hmapE] at hc
  have hc' := hc hconc
  have hlift' := hlift μF (μE.map κG) (Hecke.TestFunction.pullback κG.symm.toHomeomorph φ) f
    (by
      convert hc' using 1
      · funext g
        change φ (κG.symm g) = φ (generalLinearRingEquiv (n := n) κ.symm hκ' hκ g)
        congr 1
      · funext g
        change f g = f (generalLinearRingEquiv (n := n) (RingEquiv.refl F) continuous_id
          continuous_id g)
        congr 1)
  rw [hA₀] at hlift'
  change twistedDistribution (μE.map κG) π hπ 1 _ = _ at hlift'
  rw [twistedDistribution_one, one_mul] at hlift'
  exact hlift'

/-- For the identity automorphism of `F` and degree one, an element of `GL_n(F)` is σ-regular
exactly when it is regular semisimple. -/
theorem isSigmaRegular_one_iff_isRegularSemisimple {F : Type u} [Field F] {n : ℕ}
    (δ : GeneralLinear n F) :
    IsSigmaRegular (1 : F ≃ₐ[F] F) 1 δ ↔ IsRegularSemisimple δ := by
  have hbase (γ : GeneralLinear n F) : baseChange F F n γ = γ := by
    apply Units.ext
    ext i j
    simp [baseChange_apply_apply]
  have hnorm : cyclicNorm (1 : F ≃ₐ[F] F) 1 δ = δ := by
    simp [cyclicNorm_succ, entrywiseAut_one_apply]
  constructor
  · rintro ⟨γ, ⟨g, hg⟩, hγ⟩
    rw [hnorm, hbase] at hg
    apply (isRegularSemisimple_conj_iff g δ).mp
    exact hg.symm ▸ hγ
  · intro hδ
    exact ⟨δ, ⟨1, by simp [hnorm, hbase]⟩, hδ⟩

end Langlands.BaseChange
