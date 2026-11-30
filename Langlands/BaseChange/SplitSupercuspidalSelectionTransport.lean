import Langlands.BaseChange.SplitSupercuspidalSelection
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.TwistedEllipticNonvanishingTransport

/-!
# The split supercuspidal test function in the coordinates of a splitting

`SplitSupercuspidalTestStatement` is stated for the model split algebra `F^{l+1}` with the cyclic
shift. This module carries it to a commutative `F`-algebra `E` with an automorphism `σ`, given an
`F`-algebra isomorphism `e : E ≃ F^{l+1}` carrying `σ` to the cyclic shift
(`SplitSupercuspidalTestTransportStatement`, proved by `splitSupercuspidalTestTransport`). This is
the situation of `F_u ⊗_F E` at a place `u` where a cyclic extension splits completely with `σ`
acting as the cyclic shift (`IsCyclicShiftSplit`). See the paired Markdown.
-/

noncomputable section

open MeasureTheory

namespace Langlands.BaseChange

open Langlands.HarmonicAnalysis Langlands.JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula

universe u v v' uW

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section OrbitalPullback

variable {F : Type u} [Field F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {E' : Type v'} [CommRing E'] [Algebra F E'] [TopologicalSpace E'] [IsTopologicalRing E']
  {n : ℕ} {σ : E ≃ₐ[F] E} {σ' : E' ≃ₐ[F] E'}
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]
  [MeasurableSpace (GeneralLinear n E')] [BorelSpace (GeneralLinear n E')]
  (b : E ≃+* E') (hb : Continuous b) (hb' : Continuous b.symm)
  (hσ : ∀ x : E, b (σ x) = σ' (b x))

include hσ in
/-- σ-orbital integrals pull back along a ring isomorphism `b` intertwining the two twists: the
σ-orbital integral of `φ ∘ GL_n(b)` at `δ` is the σ'-orbital integral of `φ` at `GL_n(b) δ` for
the pushed-forward compatible measures. -/
theorem exists_compatible_sigmaOrbitalIntegral_pullback (μ : Measure (GeneralLinear n E))
    (δ : GeneralLinear n E) (μδ : Measure (sigmaCentralizer σ n δ)) [μδ.IsHaarMeasure]
    [μδ.IsMulRightInvariant] (νδ : Measure (LeftQuotient (sigmaCentralizer σ n δ)))
    (hc : IsCompatible (sigmaCentralizer σ n δ) μ μδ νδ) (φ : GeneralLinear n E' → ℂ) :
    ∃ (μδ' : Measure (sigmaCentralizer σ' n (generalLinearRingEquiv b hb hb' δ)))
      (_ : μδ'.IsHaarMeasure) (_ : μδ'.IsMulRightInvariant)
      (νδ' : Measure (LeftQuotient (sigmaCentralizer σ' n (generalLinearRingEquiv b hb hb' δ)))),
      IsCompatible (sigmaCentralizer σ' n (generalLinearRingEquiv b hb hb' δ))
        (μ.map (generalLinearRingEquiv b hb hb')) μδ' νδ' ∧
      sigmaOrbitalIntegral σ' n (generalLinearRingEquiv b hb hb' δ) νδ' φ =
        sigmaOrbitalIntegral σ n δ νδ (φ ∘ generalLinearRingEquiv b hb hb') := by
  let κ := generalLinearRingEquiv (n := n) b hb hb'
  have hκ := generalLinearRingEquiv_entrywiseAut b hb hb' hσ (n := n)
  let θ := MulEquiv.toMonoidHom (entrywiseAut σ n)
  let θ' := MulEquiv.toMonoidHom (entrywiseAut σ' n)
  let eδ : sigmaCentralizer σ n δ ≃ₜ* sigmaCentralizer σ' n (κ δ) :=
    twistedCentralizerEquiv κ θ θ' hκ δ
  let μδ' := Measure.map eδ μδ
  have : μδ'.IsHaarMeasure := eδ.isHaarMeasure_map μδ
  have : μδ'.IsMulRightInvariant := isMulRightInvariant_map eδ μδ
  let νδ' := Measure.map (twistedOrbitQuotientEquiv κ θ θ' hκ δ) νδ
  let ηδ : Measure (twistedCentralizer θ δ) := μδ
  have : ηδ.IsMulRightInvariant := inferInstanceAs μδ.IsMulRightInvariant
  exact ⟨μδ', inferInstance, inferInstance, νδ',
    isCompatible_map_twistedOrbit κ θ θ' hκ δ μ ηδ νδ hc,
    (integrable_and_twistedOrbitalIntegral_map_equiv κ θ θ' hκ δ νδ φ).2⟩

end OrbitalPullback

section RegularTransport

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E]
  {E' : Type v'} [CommRing E'] [Algebra F E'] [TopologicalSpace E']
  {n l : ℕ} {σ : E ≃ₐ[F] E} {σ' : E' ≃ₐ[F] E'}
  (b : E ≃+* E') (hb : Continuous b) (hb' : Continuous b.symm)
  (hι : ∀ a : F, b (algebraMap F E a) = algebraMap F E' a)
  (hσ : ∀ x : E, b (σ x) = σ' (b x))

include hι hσ in
/-- σ-regularity is preserved and reflected by a compatible ring isomorphism. -/
theorem isSigmaRegular_generalLinearRingEquiv_iff (δ : GeneralLinear n E) :
    IsSigmaRegular σ' l (generalLinearRingEquiv b hb hb' δ) ↔ IsSigmaRegular σ l δ := by
  have hι' : ∀ a : F, b (algebraMap F E a) = algebraMap F E' ((RingEquiv.refl F) a) := hι
  have hrefl : ∀ γ : GeneralLinear n F,
      generalLinearRingEquiv (RingEquiv.refl F) continuous_id continuous_id γ = γ := by
    intro γ
    ext i j
    rfl
  constructor
  · rintro ⟨γ, hassoc, hreg⟩
    refine ⟨γ, ?_, hreg⟩
    rw [← generalLinearRingEquiv_isNormAssociated_iff (RingEquiv.refl F) b continuous_id
      continuous_id hb hb' hι' hσ, hrefl]
    exact hassoc
  · rintro ⟨γ, hassoc, hreg⟩
    refine ⟨γ, ?_, hreg⟩
    have := (generalLinearRingEquiv_isNormAssociated_iff (RingEquiv.refl F) b continuous_id
      continuous_id hb hb' hι' hσ (l := l) δ γ).2 hassoc
    rwa [hrefl] at this

end RegularTransport

/-- **A supercuspidal test function at a split place, in the coordinates of a splitting.** Let
`F` be a nonarchimedean local field of characteristic zero, `E` a commutative `F`-algebra with
its module topology and `σ` an `F`-automorphism of `E`, together with an `F`-algebra isomorphism
`e : E ≃ F^{l+1}` carrying `σ` to the cyclic shift (`e(σ y)ᵢ = e(y)_{i+1}`). Let `n = r + 1` and
give `GL_n(E)` its Borel σ-algebra. There is a Schwartz–Bruhat function `φ` on `GL_n(E)` such
that:

1. for all irreducible admissible representations `ρ₀, …, ρ_l` of `GL_n(F)` (spaces in `Type uW`),
   with `Π = ρ₀ ⊗ ⋯ ⊗ ρ_l` read on `GL_n(E)` through the coordinate maps `E → F^{l+1} → F`,
   admissible, every isomorphism `A` of `Π` onto `Π^σ` and every Haar measure `μ`: if
   `tr(Π(φ) ∘ A) ≠ 0`, then every `ρᵢ` is supercuspidal;
2. for every Haar measure on `GL_n(E)`, the σ-orbital integrals of `φ` vanish at every σ-regular
   element that is not σ-elliptic;
3. there is a nonempty open set `U` of σ-elliptic elements at which the σ-orbital integrals of `φ`
   are nonzero, for every Haar measure on `GL_n(E)`, every right-invariant Haar measure on the
   σ-centralizer and every compatible quotient measure. -/
def SplitSupercuspidalTestTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [CommRing E] [Algebra F E] [TopologicalSpace E]
    [IsTopologicalRing E] [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (r l : ℕ)
    (e : E ≃ₐ[F] (Fin (l + 1) → F)),
    (∀ y : E, e (σ y) = fun i => e y (finRotate (l + 1) i)) →
    haveI : Module.Finite F E := Module.Finite.equiv e.symm.toLinearEquiv
    haveI := generalLinear_t2Space_of_finite F E (r + 1)
    haveI := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
    letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
    ∃ φ : SchwartzBruhat (GeneralLinear (r + 1) E),
      (∀ (V : Fin (l + 1) → Type uW) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
        (ρ : ∀ i, Representation ℂ (GeneralLinear (r + 1) F) (V i)),
        (∀ i, IsAdmissible (ρ i)) → (∀ i, (ρ i).IsIrreducible) →
        ∀ (hP : IsAdmissible (tensorPullbackRepresentation (r + 1)
            (fun i => (Pi.evalRingHom (fun _ : Fin (l + 1) => F) i).comp
              e.toRingEquiv.toRingHom) ρ))
          (A : SigmaIntertwiner σ (r + 1) (tensorPullbackRepresentation (r + 1)
            (fun i => (Pi.evalRingHom (fun _ : Fin (l + 1) => F) i).comp
              e.toRingEquiv.toRingHom) ρ))
          (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure],
          twistedDistribution μ _ hP A.toLinearMap φ ≠ 0 →
            ∀ i, GeneralLinear.IsSupercuspidal (ρ i)) ∧
      (∀ (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure],
        SigmaOrbitalIntegralsVanishOffElliptic σ (l + 1) μ ⇑φ) ∧
      ∃ U : Set (GeneralLinear (r + 1) E), IsOpen U ∧ U.Nonempty ∧
        ∀ δ ∈ U, IsSigmaElliptic σ (l + 1) δ ∧
          ∀ (μ : Measure (GeneralLinear (r + 1) E)) [μ.IsHaarMeasure]
            (μδ : Measure (sigmaCentralizer σ (r + 1) δ)) [μδ.IsHaarMeasure]
            [μδ.IsMulRightInvariant] (νδ : Measure (LeftQuotient (sigmaCentralizer σ (r + 1) δ))),
            IsCompatible (sigmaCentralizer σ (r + 1) δ) μ μδ νδ →
              sigmaOrbitalIntegral σ (r + 1) δ νδ ⇑φ ≠ 0

/-- Proof of `SplitSupercuspidalTestTransportStatement`: pull back the test function of
`SplitSupercuspidalTestStatement` along the entrywise isomorphism `GL_n(E) ≃ GL_n(F^{l+1})`
induced by `e`. -/
theorem splitSupercuspidalTestTransport :
    SplitSupercuspidalTestTransportStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ σ r l e he
  have : Module.Finite F E := Module.Finite.equiv e.symm.toLinearEquiv
  have := generalLinear_t2Space_of_finite F E (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite F E (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite F E (r + 1)
  let _ : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
  obtain ⟨φ₀, -, h2, h3, h4⟩ := splitSupercuspidalTest.{u, uW} F r l
  let _ : MeasurableSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) (Fin (l + 1) → F)) := ⟨rfl⟩
  have := generalLinear_t2Space_of_finite F (Fin (l + 1) → F) (r + 1)
  have := generalLinear_locallyCompactSpace_of_finite F (Fin (l + 1) → F) (r + 1)
  have := generalLinear_totallyDisconnectedSpace_of_finite F (Fin (l + 1) → F) (r + 1)
  let b : E ≃+* (Fin (l + 1) → F) := e.toRingEquiv
  have hb : Continuous b := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hb' : Continuous b.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hι : ∀ a : F, b (algebraMap F E a) = algebraMap F (Fin (l + 1) → F) a := e.commutes
  have hσ : ∀ x : E, b (σ x) = splitCyclicShift F (l + 1) (b x) := fun x =>
    funext fun i => by rw [splitCyclicShift_apply]; exact congrFun (he x) i
  let κ := generalLinearRingEquiv (n := r + 1) b hb hb'
  let φ : SchwartzBruhat (GeneralLinear (r + 1) E) := Hecke.TestFunction.pullback κ.toHomeomorph φ₀
  have hφ : ⇑φ = ⇑φ₀ ∘ κ := rfl
  refine ⟨φ, ?_, ?_, ?_⟩
  · intro V _ _ ρ hadm hirr hP A μ _ hne
    let P₀ := tensorPullbackRepresentation (r + 1)
      (fun i => Pi.evalRingHom (fun _ : Fin (l + 1) => F) i) ρ
    have hP₀ : IsAdmissible P₀ := by
      have h := isAdmissible_comp_continuousMulEquiv _ κ.symm hP
      have hcomp : (tensorPullbackRepresentation (r + 1)
          (fun i => (Pi.evalRingHom (fun _ : Fin (l + 1) => F) i).comp
            e.toRingEquiv.toRingHom) ρ).comp κ.symm.toMonoidHom = P₀ := by
        ext g : 1
        change P₀ (κ (κ.symm g)) = P₀ g
        rw [κ.apply_symm_apply]
      rwa [hcomp] at h
    let A' := SigmaIntertwiner.ofGeneralLinearRingEquiv b hb hb' hσ (τ' := P₀) A
    have := κ.isHaarMeasure_map μ
    have h1 := twistedDistribution_comp_equiv κ μ P₀ hP₀ hP A.toLinearMap φ
    have hpull : Hecke.TestFunction.pullback κ.symm.toHomeomorph φ = φ₀ := by
      apply Hecke.TestFunction.ext
      intro g
      change φ₀ (κ (κ.symm g)) = φ₀ g
      rw [κ.apply_symm_apply]
    rw [hpull] at h1
    exact h2 V ρ hadm hirr hP₀ A' (μ.map κ) (h1 ▸ hne)
  · intro μ _ δ hδ hne μδ _ _ νδ hc
    have := κ.isHaarMeasure_map μ
    obtain ⟨μδ', _, _, νδ', hc', heq⟩ :=
      exists_compatible_sigmaOrbitalIntegral_pullback b hb hb' hσ μ δ μδ νδ hc φ₀
    rw [hφ, ← heq]
    exact h3 (μ.map κ) (κ δ) ((isSigmaRegular_generalLinearRingEquiv_iff b hb hb' hι hσ δ).2 hδ)
      (fun h => hne ((isSigmaElliptic_generalLinearRingEquiv_iff b hb hb' hι hσ δ).1 h))
      μδ' νδ' hc'
  · obtain ⟨U₀, hU₀o, ⟨x, hx⟩, hU₀⟩ := h4
    refine ⟨κ ⁻¹' U₀, hU₀o.preimage κ.continuous, ⟨κ.symm x, by simpa using hx⟩, ?_⟩
    intro δ hδ
    refine ⟨(isSigmaElliptic_generalLinearRingEquiv_iff b hb hb' hι hσ δ).1 (hU₀ _ hδ).1, ?_⟩
    intro μ _ μδ _ _ νδ hc
    have := κ.isHaarMeasure_map μ
    obtain ⟨μδ', _, _, νδ', hc', heq⟩ :=
      exists_compatible_sigmaOrbitalIntegral_pullback b hb hb' hσ μ δ μδ νδ hc φ₀
    rw [hφ, ← heq]
    exact (hU₀ _ hδ).2 (μ.map κ) μδ' νδ' hc'

end Langlands.BaseChange
