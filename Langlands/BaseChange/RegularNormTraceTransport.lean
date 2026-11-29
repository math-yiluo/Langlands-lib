import Langlands.BaseChange.EllipticTraceIdentityTransport

/-! # Transport on regular norm-determinant tests -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis

universe uF uR uS uV uW

section

variable {F : Type uF} {R : Type uR} [Field F] [CommRing R] [Algebra F R]
  [TopologicalSpace F] [IsTopologicalRing F] [TopologicalSpace R] [IsTopologicalRing R]
  {n : ℕ} [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n R)] [BorelSpace (GeneralLinear n R)]
  [T2Space (GeneralLinear n R)] [LocallyCompactSpace (GeneralLinear n R)]
  [TotallyDisconnectedSpace (GeneralLinear n R)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A twisted trace on all regularly supported concordant pairs with lower determinants
in the norm group, for a fixed lower measure `μF`, a fixed upper Haar measure `μR` and a
prescribed lower functional `D`. -/
def HasRegularNormTraceIdentity (σ : R ≃ₐ[F] R) (l : ℕ)
    (τ : Representation ℂ (GeneralLinear n R) V)
    (μF : Measure (GeneralLinear n F)) (μR : Measure (GeneralLinear n R)) [μR.IsHaarMeasure]
    (D : SchwartzBruhat (GeneralLinear n F) → ℂ) : Prop :=
  ∃ (hτ : IsAdmissible τ) (A : SigmaIntertwiner σ n τ),
    ∀ (φ : SchwartzBruhat (GeneralLinear n R)) (f : SchwartzBruhat (GeneralLinear n F)),
      AreConcordant σ l μF μR φ f →
      IsSigmaRegularSupported σ l (φ : GeneralLinear n R → ℂ) →
      IsRegularSupported (f : GeneralLinear n F → ℂ) →
      (∀ g : GeneralLinear n F, f g ≠ 0 →
        GeneralLinear.determinant g ∈ (Units.map (Algebra.norm F : R →* F)).range) →
      twistedDistribution μR τ hτ A.toLinearMap φ = D f

end

section

variable {F : Type uF} {R : Type uR} {S : Type uS} [Field F]
  [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
  [TopologicalSpace F] [IsTopologicalRing F]
  [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace S] [IsTopologicalRing S]
  {n l : ℕ} {σ : R ≃ₐ[F] R} {σ' : S ≃ₐ[F] S}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n R)] [BorelSpace (GeneralLinear n R)]
  [MeasurableSpace (GeneralLinear n S)] [BorelSpace (GeneralLinear n S)]
  [T2Space (GeneralLinear n R)] [LocallyCompactSpace (GeneralLinear n R)]
  [TotallyDisconnectedSpace (GeneralLinear n R)]
  [T2Space (GeneralLinear n S)] [LocallyCompactSpace (GeneralLinear n S)]
  [TotallyDisconnectedSpace (GeneralLinear n S)]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- A compatible algebra isomorphism transports a regular norm trace identity with
its lower measure and functional fixed. The upper Haar measure is pushed forward along
the inverse of the induced group isomorphism. -/
theorem HasRegularNormTraceIdentity.of_algEquiv
    (e : R ≃ₐ[F] S) (he : Continuous e) (he' : Continuous e.symm)
    (hσ : ∀ x, e (σ x) = σ' (e x))
    (hF : Continuous (algebraMap F R)) (hF' : Continuous (algebraMap F S))
    (τ : Representation ℂ (GeneralLinear n R) V)
    (τ' : Representation ℂ (GeneralLinear n S) W)
    (B : τ.Equiv (τ'.comp (generalLinearRingEquiv (n := n) e.toRingEquiv he he').toMonoidHom))
    (μF : Measure (GeneralLinear n F)) (μS : Measure (GeneralLinear n S)) [μS.IsHaarMeasure]
    (D : SchwartzBruhat (GeneralLinear n F) → ℂ)
    (H : HasRegularNormTraceIdentity σ' l τ' μF μS D) :
    let κ := generalLinearRingEquiv (n := n) e.toRingEquiv he he'
    letI := κ.symm.isHaarMeasure_map μS
    HasRegularNormTraceIdentity σ l τ μF (μS.map κ.symm) D := by
  obtain ⟨hτ', A', hid⟩ := H
  let κ := generalLinearRingEquiv (n := n) e.toRingEquiv he he'
  let μR := μS.map κ.symm
  let : μR.IsHaarMeasure := κ.symm.isHaarMeasure_map μS
  have hmap : μR.map κ = μS := MeasurableEquiv.map_map_symm κ.toMeasurableEquiv
  have hτκ : IsAdmissible (τ'.comp κ.toMonoidHom) :=
    isAdmissible_comp_continuousMulEquiv τ' κ hτ'
  have hτ : IsAdmissible τ := (isAdmissible_iff_of_equiv B).mpr hτκ
  let Aκ := SigmaIntertwiner.pullbackRingEquiv e.toRingEquiv he he' hσ A'
  let A := Aκ.transport B.symm
  refine ⟨hτ, A, fun φ f hcon hreg hf hdet => ?_⟩
  let φ' := Hecke.TestFunction.pullback κ.symm.toHomeomorph φ
  let eF := RingEquiv.refl F
  have hκF : (generalLinearRingEquiv (n := n) eF continuous_id continuous_id :
      GeneralLinear n F → GeneralLinear n F) = id := by
    funext g
    ext i j
    rfl
  have hκS : (generalLinearRingEquiv (n := n) e.symm.toRingEquiv he' he :
      GeneralLinear n S → GeneralLinear n R) = κ.symm := by
    funext g
    ext i j
    rfl
  have hι (x : F) : e.toRingEquiv (algebraMap F R x) = algebraMap F S (eF x) := e.commutes x
  have hι' (x : F) : e.symm.toRingEquiv (algebraMap F S x) = algebraMap F R (eF x) :=
    e.symm.commutes x
  have hσ' (x : S) : e.symm.toRingEquiv (σ' x) = σ (e.symm x) := by
    apply e.injective
    change e (e.symm (σ' x)) = e (σ (e.symm x))
    rw [hσ, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have hcon' : AreConcordant σ' l μF μS φ' f := by
    have key := areConcordant_pullback_ringEquiv (n := n) (l := l) (σ := σ') (σ' := σ)
      eF e.symm.toRingEquiv continuous_id continuous_id he' he hι' hσ' hF' hF μF μS
      (φ : GeneralLinear n R → ℂ) (f : GeneralLinear n F → ℂ)
    rw [hκF, Measure.map_id, hκS] at key
    exact key hcon
  have hreg' : IsSigmaRegularSupported σ' l (φ' : GeneralLinear n S → ℂ) := by
    intro δ hδ
    obtain ⟨γ, hγ, hγreg⟩ := hreg (κ.symm δ) hδ
    have ha := (generalLinearRingEquiv_isNormAssociated_iff (l := l) eF e.toRingEquiv
      continuous_id continuous_id he he' hι hσ (κ.symm δ) γ).mpr hγ
    change IsNormAssociated σ' l (κ (κ.symm δ)) _ at ha
    rw [κ.apply_symm_apply, hκF] at ha
    exact ⟨γ, ha, hγreg⟩
  have hdet' (g : GeneralLinear n F) (hg : f g ≠ 0) :
      GeneralLinear.determinant g ∈ (Units.map (Algebra.norm F : S →* F)).range := by
    rw [← normUnitsRange_algEquiv e]
    exact hdet g hg
  have htrace : twistedDistribution μR τ hτ A.toLinearMap φ =
      twistedDistribution μR (τ'.comp κ.toMonoidHom) hτκ Aκ.toLinearMap φ := by
    rw [← twistedDistribution_eq_of_equivalent μR hτ hτκ B]
    congr 2
    rw [SigmaIntertwiner.transport_toLinearMap]
    exact LinearEquiv.conj_conj_symm _ _
  have hchange := twistedDistribution_comp_equiv κ μR τ' hτ' hτκ Aκ.toLinearMap φ
  simp only [hmap] at hchange
  exact htrace.trans (hchange.trans (hid φ' f hcon' hreg' hf hdet'))

/-- The upper representations may already be pullbacks from other groups.
A commuting square of the supplied maps identifies their actions after transport. -/
theorem HasRegularNormTraceIdentity.of_comp_algEquiv
    (e : R ≃ₐ[F] S) (he : Continuous e) (he' : Continuous e.symm)
    (hσ : ∀ x, e (σ x) = σ' (e x))
    (hF : Continuous (algebraMap F R)) (hF' : Continuous (algebraMap F S))
    {G H : Type*} [Monoid G] [Monoid H]
    (ρ : Representation ℂ G V) (ρ' : Representation ℂ H W) {c : G →* H}
    (B₀ : ρ.Equiv (ρ'.comp c))
    (ψ : GeneralLinear n R →* G) (ψ' : GeneralLinear n S →* H)
    (hcomm : ∀ g, c (ψ g) = ψ' (generalLinearRingEquiv (n := n) e.toRingEquiv he he' g))
    (μF : Measure (GeneralLinear n F)) (μS : Measure (GeneralLinear n S)) [μS.IsHaarMeasure]
    (D : SchwartzBruhat (GeneralLinear n F) → ℂ)
    (Hid : HasRegularNormTraceIdentity σ' l (ρ'.comp ψ') μF μS D) :
    let κ := generalLinearRingEquiv (n := n) e.toRingEquiv he he'
    letI := κ.symm.isHaarMeasure_map μS
    HasRegularNormTraceIdentity σ l (ρ.comp ψ) μF (μS.map κ.symm) D := by
  let κ := generalLinearRingEquiv (n := n) e.toRingEquiv he he'
  let B : Representation.Equiv (ρ.comp ψ) ((ρ'.comp ψ').comp κ.toMonoidHom) :=
    Representation.Equiv.mk B₀.toLinearEquiv fun g => by
      change B₀.toLinearEquiv.toLinearMap ∘ₗ ρ (ψ g) =
        ρ' (ψ' (κ g)) ∘ₗ B₀.toLinearEquiv.toLinearMap
      rw [← hcomm g]
      exact B₀.toIntertwiningMap.isIntertwining' (ψ g)
  exact Hid.of_algEquiv e he he' hσ hF hF' (ρ.comp ψ) (ρ'.comp ψ') B μF μS D

end

end Langlands.BaseChange
