import Langlands.BaseChange.CyclicInductionSupercuspidalCuspFormMatchingStatement
import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement
import Langlands.BaseChange.CyclicInductionKappaLiftSupercuspidalStatement
import Langlands.BaseChange.KappaWindowedCoefficientOrbital
import Langlands.BaseChange.NormWindowCoefficientTrace
import Langlands.BaseChange.NormWindowCoefficientOrthogonality
import Langlands.BaseChange.CyclicInductionUnitaryConjugates
import Langlands.BaseChange.CyclicInductionDeterminantWindow
import Langlands.BaseChange.KappaNonellipticOrbitalVanishing
import Langlands.BaseChange.CyclicInductionLocalCharacterTrace
import Langlands.BaseChange.CyclicInductionLocalizedTests
import Langlands.BaseChange.CyclicInductionEllipticity
import Langlands.BaseChange.SupercuspidalWindowCoefficientCuspForm
import Langlands.BaseChange.CuspFormOrbitalVanishing
import Langlands.BaseChange.SigmaOrbitRealTwist
import Langlands.BaseChange.TwistedCharacter.TwistRegularity
import Langlands.BaseChange.CyclicInductionRegularFactor
import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.BaseChange.DeterminantWindowOrbit
import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.BaseChange.TwistedSupercuspidalEllipticNonvanishingReduction
import Langlands.BaseChange.SplitSupercuspidalSelection
import Langlands.BaseChange.SigmaOrbitConjugates
import Langlands.BaseChange.EllipticTorusWindowVolume
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Character.CharacterValueTransport

/-!
# Matching cusp forms for cyclic automorphic induction from the `κ`-lift

`CyclicInductionSupercuspidalCuspFormMatchingFromLiftStatement` states that
`CyclicInductionDiscreteSeriesLiftStatement` (Henniart–Herb 1995, Theorem 8.1 (A)(i)) and
`CyclicInductionKappaLiftSupercuspidalStatement` (Proposition 5.5, case `d₁ = 1`) imply
`CyclicInductionSupercuspidalCuspFormMatchingStatement`, and
`cyclicInductionSupercuspidalCuspFormMatchingFromLift` proves it. A unitary real twist `τ_u` of
the supercuspidal `τ` has a `κ`-lift `π`, which is supercuspidal. The windowed inverse
coefficient of `π`, weighted by the intertwiner, and the sum of windowed inverse coefficients of
the Galois conjugates of `τ_u` are cusp forms. At a regular elliptic point the elliptic orbital
formulas express the centralizer-window-volume multiples of their orbital integrals (the
`κ`-orbital integral on `G`, the ordinary one on `H`) by scaled conjugate character values,
multiplied by the window at the point; the scalars involve the formal degrees and the lift
constant. On `H` this is the ordinary coefficient formula of Deligne–Kazhdan–Vignéras, §g; on
`G` it is the determinant-weighted formula, proved by Schur smearing. The character identity of
the lift at regular elliptic points, obtained from localized matching tests (Henniart–Herb 3.11),
then gives the matching identity after multiplying the orbital integral on `G` by the transfer
factor. Off the elliptic set both orbital integrals vanish. Schur orthogonality computes the
traces. Multiplying by `|det|^t` returns from `τ_u` to `τ`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory QuotientIntegration TraceFormula JacquetLanglands HarmonicAnalysis

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV uW

section Generic

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [Module.Finite K F] [IsModuleTopology K F] {n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The determinant is invariant under conjugation. -/
theorem determinant_conj (x γ : GeneralLinear n F) :
    GeneralLinear.determinant (x⁻¹ * γ * x) = GeneralLinear.determinant γ := by
  rw [map_mul, map_mul, map_inv, mul_comm _ (GeneralLinear.determinant x), ← mul_assoc,
    mul_inv_cancel, one_mul]

/-- The `κ`-orbital integral at a regular elliptic `γ` of the windowed, `ψ ∘ det`-weighted
inverse coefficient `x ↦ α b(A u, π(x⁻¹) u)` of a unitary supercuspidal `π`, times the window
volume of the centralizer, is `ψ(det γ)` times the window at `γ` times the conjugate of
`d⁻¹ ᾱ b(u, u) Θ`, where `d` is the formal degree for the window measure and `Θ` the twisted
character of `(π, A)` at `γ`. -/
theorem kappaOrbitalIntegral_windowCoefficient [CharZero F] (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (z : Fˣ) (hz : determinantNormOrder K (GeneralLinear.scalar z : GeneralLinear n F) = k)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V)
    (hπ : GeneralLinear.IsSupercuspidal π) (hi : π.IsIrreducible) (B : InvariantPositiveForm π)
    (κ : Fˣ →* Circle) (hκ : IsLocallyConstant κ)
    (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ π A)
    (γ : GeneralLinear n F) (hγ : IsRegularElliptic γ)
    (hT : ∀ t ∈ glCentralizer γ, κ (GeneralLinear.determinant t) = 1) (ψ : Fˣ → ℂ) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI := centralQuotientMeasurableSpace F n
    haveI := centralQuotientBorelSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (δ : ℝ),
      IsCentralFormalDegree (normDeterminantWindowMeasure (K := K) k μ) π δ →
      ∃ Θ : ℂ, HasTwistedCharacterValue π hπ.1 A γ Θ ∧
        ∀ (u : V) (α : ℂ) (φ : GeneralLinear n F → ℂ),
          (∀ x, φ x = determinantWindow K k x * ψ (GeneralLinear.determinant x) *
            (α • B.toSmoothDual hπ.1.1 (A u)).val (π x⁻¹ u)) →
          ∀ (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
            (ν : Measure (LeftQuotient (glCentralizer γ))),
            IsCompatible (glCentralizer γ) μ μT ν →
            (∫ t : glCentralizer γ, determinantWindow K k t.val ∂μT) *
                kappaOrbitalIntegral κ γ ν φ =
              ψ (GeneralLinear.determinant γ) * determinantWindow K k γ *
                star ((δ : ℂ)⁻¹ * (star α * B.inner u u) * Θ) := by
  intro μ _ δ hδ
  obtain ⟨Θ, hΘ, hInt⟩ :=
    kappaWindowedCoefficientOrbital (K := K) hn hk z hz π hπ hi κ hκ A hA γ hγ hT μ δ hδ
  refine ⟨Θ, hΘ, fun u α φ hφ μT _ _ ν hν => ?_⟩
  let ℓ : SmoothDual π := star α • B.toSmoothDual hπ.1.1 u
  have h := hInt u ℓ μT ν hν
  have hconj : ∀ x : GeneralLinear n F, φ (x⁻¹ * γ * x) =
      ψ (GeneralLinear.determinant γ) * (fun g : GeneralLinear n F =>
        determinantWindow K k g * star (ℓ.val (π g (A u)))) (x⁻¹ * γ * x) := by
    intro x
    rw [hφ, InvariantPositiveForm.toSmoothDual_smul_inv_apply, determinant_conj]
    ring
  rw [kappaOrbitalIntegral_congr_conj_mul κ γ ν (ψ (GeneralLinear.determinant γ))
    (fun g : GeneralLinear n F => determinantWindow K k g * star (ℓ.val (π g (A u)))) φ hconj,
    mul_left_comm, h]
  have hℓ : ℓ.val u = star α * B.inner u u := rfl
  rw [hℓ]
  ring

/-- At a regular elliptic `γ`, the windowed orbit `x ↦ w(x) φ(x⁻¹ γ x)` of a windowed,
`ψ ∘ det`-weighted inverse coefficient of a unitary supercuspidal `π` has compact support. -/
theorem hasCompactSupport_windowCoefficient_orbit [CharZero F] (hn : 0 < n) (k : ℕ)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V)
    (hπ : GeneralLinear.IsSupercuspidal π) (B : InvariantPositiveForm π)
    (A : Module.End ℂ V) (γ : GeneralLinear n F) (hγ : IsRegularElliptic γ) (ψ : Fˣ → ℂ)
    (u : V) (α : ℂ) (φ : GeneralLinear n F → ℂ)
    (hφ : ∀ x, φ x = determinantWindow K k x * ψ (GeneralLinear.determinant x) *
      (α • B.toSmoothDual hπ.1.1 (A u)).val (π x⁻¹ u)) :
    HasCompactSupport (fun x => determinantWindow K k x * φ (x⁻¹ * γ * x)) := by
  let ℓ : SmoothDual π := star α • B.toSmoothDual hπ.1.1 u
  have key : (fun x => determinantWindow K k x * φ (x⁻¹ * γ * x)) =
      (fun x => ψ (GeneralLinear.determinant γ) * determinantWindow K k (x⁻¹ * γ * x)) *
        (fun x => determinantWindow K k x * star (ℓ.val (π (x⁻¹ * γ * x) (A u)))) := by
    funext x
    simp only [Pi.mul_apply]
    rw [hφ, InvariantPositiveForm.toSmoothDual_smul_inv_apply, determinant_conj]
    ring
  rw [key]
  exact (hasCompactSupport_determinantWindow_conjCoefficient_orbit (K := K) hn k π hπ (A u) ℓ
    γ hγ).mul_left

/-- At a regular elliptic `γ`, the window has nonzero volume on the centralizer of `γ`,
for every Haar measure there, provided some unitary supercuspidal representation of positive
dimension exists. -/
theorem integral_determinantWindow_glCentralizer_ne_zero [CharZero F] (hn : 0 < n) {k : ℕ}
    (hk : 0 < k) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V)
    (hπ : GeneralLinear.IsSupercuspidal π) (B : InvariantPositiveForm π) {u : V} (hu : u ≠ 0)
    (γ : GeneralLinear n F) (hγ : IsRegularElliptic γ) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    ∀ (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure],
      ∫ t : glCentralizer γ, determinantWindow K k t.val ∂μT ≠ 0 := by
  intro μT _
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let x := π γ⁻¹ u
  let ℓ : SmoothDual π := B.toSmoothDual hπ.1.1 u
  let g : GeneralLinear n F → ℂ :=
    fun y => determinantWindow K k y * star (ℓ.val (π (y⁻¹ * γ * y) x))
  have hg : HasCompactSupport g :=
    hasCompactSupport_determinantWindow_conjCoefficient_orbit (K := K) hn k π hπ x ℓ γ hγ
  have hT : IsClosed ((glCentralizer γ : Subgroup (GeneralLinear n F)) :
      Set (GeneralLinear n F)) := by
    rw [glCentralizer_eq_centralizer]
    exact Set.isClosed_centralizer _
  refine integral_determinantWindow_subgroup_ne_zero (F := K) (glCentralizer γ) hT μT k hk g hg
    fun t ht => ?_
  have hcomm : (t : GeneralLinear n F)⁻¹ * γ * t = γ := by
    have h : (t : GeneralLinear n F) ∈ Subgroup.centralizer {γ} := by
      rw [← glCentralizer_eq_centralizer]
      exact t.2
    rw [Subgroup.mem_centralizer_singleton_iff] at h
    rw [mul_assoc, ← h, inv_mul_cancel_left]
  have hx : π γ x = u := by
    change π γ (π γ⁻¹ u) = u
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  have hℓ : ℓ.val u = B.inner u u := rfl
  change determinantWindow K k (t : GeneralLinear n F) *
    star (ℓ.val (π ((t : GeneralLinear n F)⁻¹ * γ * t) x)) ≠ 0
  rw [hcomm, hx, hℓ, InvariantPositiveForm.star_inner_self B u]
  exact mul_ne_zero ht (InvariantPositiveForm.inner_self_ne_zero B hu)

end Generic

section Traces

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [Module.Finite K F] [IsModuleTopology K F] {n : ℕ}

/-- Traces of a sum of windowed coefficients of pairwise inequivalent irreducible
supercuspidal representations with a common character on the powers of a central `z`:
the trace of the `j`-th representation is `d_j⁻¹ ℓ_j(u_j)`, by Schur orthogonality. -/
theorem distribution_sum_normWindowCoefficient (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (z : Fˣ) (hz : determinantNormOrder K (GeneralLinear.scalar z : GeneralLinear n F) = k)
    {ι : Type*} [Fintype ι] {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (P : ι → Representation ℂ (GeneralLinear n F) W)
    (hP : ∀ i, GeneralLinear.IsSupercuspidal (P i)) (hPi : ∀ i, (P i).IsIrreducible)
    (hne : Pairwise fun i j => IsEmpty ((P i).Equiv (P j)))
    (χ : Subgroup.zpowers (GeneralLinear.scalar z : GeneralLinear n F) →* ℂˣ)
    (hχ : ∀ i, ∀ a : Subgroup.zpowers (GeneralLinear.scalar z : GeneralLinear n F),
      ∀ w, P i a.val w = (χ a : ℂ) • w)
    (u : ι → W) (ℓ : ∀ i, SmoothDual (P i)) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI := centralQuotientMeasurableSpace F n
    haveI := centralQuotientBorelSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (δ : ι → ℝ),
      (∀ i, IsCentralFormalDegree (normDeterminantWindowMeasure (K := K) k μ) (P i) (δ i)) →
      ∀ f : ι → SchwartzBruhat (GeneralLinear n F),
        (∀ i g, f i g = determinantWindow K k g * (ℓ i).val (P i g⁻¹ (u i))) →
        ∀ j, Character.distribution μ (P j) (hP j).1 (∑ i, f i) =
          ((δ j : ℂ))⁻¹ * (ℓ j).val (u j) := by
  intro μ _ δ hδ f hf j
  classical
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  rw [map_sum, Finset.sum_eq_single j]
  · rw [← twistedDistribution_one]
    have h := twistedDistribution_normWindowCoefficient (K := K) (P j) (hP j).1 1 (u j) (ℓ j) k
      μ (δ j) (hδ j) (f j) (hf j)
    rw [h, Module.End.one_apply]
  · intro i _ hij
    have h0 := integratedAction_normWindowCoefficient_eq_zero (K := K) hn hk z hz (P i) (hP i)
      (hPi i) (P j) (hP j).1.1 (hPi j) (hne hij) χ (hχ i) (hχ j) μ (u i) (ℓ i) (f i) (hf i)
    rw [← twistedDistribution_one]
    have h := twistedDistribution_eq_of_integratedAction μ (P j) (hP j).1 1 (f i) 0 0 0
      (fun x => by rw [h0]; simp)
    rw [h]
    simp
  · intro hj
    exact absurd (Finset.mem_univ j) hj

end Traces

section Core

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
  {d m : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [ValuativeRel E] [IsNonarchimedeanLocalField E] [FiniteDimensional F E]
  [IsModuleTopology F E] in
/-- A representation with a unitary central character and all its Galois conjugates have one
and the same character on the powers of a scalar matrix with entries in `F`. -/
theorem exists_zpowers_character_comp_entrywiseAut (σ : E ≃ₐ[F] E)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear m E) W) (cc : UnitaryCentralCharacter τ) (z : Fˣ) :
    ∃ χ : Subgroup.zpowers (GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) z) :
        GeneralLinear m E) →* ℂˣ,
      ∀ (i : ℕ) (a : Subgroup.zpowers (GeneralLinear.scalar
          (Units.map (algebraMap F E : F →* E) z) : GeneralLinear m E)) (w : W),
        τ.comp (entrywiseAut (σ ^ i) m).toMonoidHom a.val w = (χ a : ℂ) • w := by
  have hs : (GeneralLinear.scalar (Units.map (algebraMap F E : F →* E) z) : GeneralLinear m E) ∈
      Subgroup.center (GeneralLinear m E) := (GeneralLinear.scalarToCenter _).property
  have hle := Subgroup.zpowers_le.mpr hs
  refine ⟨cc.character.comp (Subgroup.inclusion hle), fun i a w => ?_⟩
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp a.2
  have hfix : entrywiseAut (σ ^ i) m a.val = a.val := by
    rw [← hj, map_zpow, entrywiseAut_scalar_algebraMap]
  change τ (entrywiseAut (σ ^ i) m a.val) w = _
  rw [hfix]
  exact cc.acts (Subgroup.inclusion hle a) w

/-- **Matching cusp forms for a unitary `κ`-lift.** Let `τ` be a unitary irreducible
supercuspidal representation of `GL_m(E)` isomorphic to none of its conjugates, and `π` a
unitary irreducible supercuspidal `κ`-lift of `τ`. Let `ψ_F`, `ψ_E` be locally constant
functions on `F^×`, `E^×` with `ψ_F(det ι(γ)) = ψ_E(det γ)`. For all Haar measures there are
cusp forms `φ` on `GL_{md}(F)` and `f = (ψ_E ∘ det) f₀` on `GL_m(E)` with matching
`κ`-orbital integrals and a nonzero `a` with `tr (τ ∘ σ₀^k)(f₀) = a` for all `k < d`. -/
theorem cyclicInductionCuspFormMatching_of_unitaryLift {σ₀ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ₀ d) (hm : 0 < m)
    (κ : Fˣ →* Circle) (hκc : Continuous κ) (hκ : κ.ker = LocalClassField.normSubgroup F E)
    (b : Module.Basis (Fin d) F E) {e₀ : E} (he₀ : e₀ ≠ 0)
    (hfix : σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear m E) W) (hτ : GeneralLinear.IsSupercuspidal τ)
    (hτi : τ.IsIrreducible) (Bτ : InvariantPositiveForm τ)
    (hns : ∀ k : ℕ, 0 < k → k < d → ¬ IsSigmaStable (σ₀ ^ k) m τ)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : GeneralLinear.IsSupercuspidal π)
    (hπi : π.IsIrreducible) (Bπ : InvariantPositiveForm π)
    {A : Module.End ℂ V} {c : ℂ} (hLift : IsKappaLift b κ σ₀ e₀ τ hτ.1 π hπ.1 A c)
    (ψF : Fˣ → ℂ) (hψF : IsLocallyConstant ψF) (ψE : Eˣ → ℂ) (hψE : IsLocallyConstant ψE)
    (hψ : ∀ γ : GeneralLinear m E,
      ψF (GeneralLinear.determinant (restrictionEmbedding b m γ)) =
        ψE (GeneralLinear.determinant γ)) :
    letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
    haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear m E) := borel _
    haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
      ∃ (φ : SchwartzBruhat (GeneralLinear (m * d) F))
        (f₀ f : SchwartzBruhat (GeneralLinear m E)) (a : ℂ),
        HasVanishingConstantTerms (φ : GeneralLinear (m * d) F → ℂ) ∧
        HasVanishingConstantTerms (f : GeneralLinear m E → ℂ) ∧
        (∀ x, f x = ψE (GeneralLinear.determinant x) * f₀ x) ∧
        AreKappaMatching b κ σ₀ e₀ μG μH φ f ∧ a ≠ 0 ∧
        ∀ k : ℕ, k < d →
          ∀ hk : IsAdmissible (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom),
            Character.distribution μH (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) hk f₀ =
              a := by
  intro μG _ μH _
  classical
  let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have _ : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear m E) := borel _
  have _ : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  let _ := centralQuotientMeasurableSpace F (m * d)
  have _ := centralQuotientBorelSpace F (m * d)
  let _ := centralQuotientMeasurableSpace E m
  have _ := centralQuotientBorelSpace E m
  have hd : 0 < d := hσ.pos
  have hfr : Module.finrank F E = d := hσ.2.1
  have hmd : 0 < m * d := Nat.mul_pos hm hd
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hκl : IsLocallyConstant κ :=
    IsLocallyConstant.desc _ (fun z : Circle => (z : ℂ))
      (locallyConstant_cyclicInductionCharacter κ hκ) (fun _ _ h => Subtype.ext h)
  have hc : c ≠ 0 := hLift.1
  have hA : IsKappaIntertwiner κ π A := hLift.2.1
  have hVnt : Nontrivial V := by
    have : IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear (m * d) F)) π.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule π).mp hπi
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear (m * d) F)) π.asModule
  have hWnt : Nontrivial W := by
    have : IsSimpleModule (MonoidAlgebra ℂ (GeneralLinear m E)) τ.asModule :=
      (Representation.irreducible_iff_isSimpleModule_asModule τ).mp hτi
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear m E)) τ.asModule
  obtain ⟨uG, huG⟩ := exists_ne (0 : V)
  obtain ⟨uH, huH⟩ := exists_ne (0 : W)
  -- the common determinant window
  have hk : 0 < m * d := hmd
  let zG : Fˣ := uniformizerUnit F
  have hzG : determinantNormOrder F (GeneralLinear.scalar zG : GeneralLinear (m * d) F) =
      ((m * d : ℕ) : ℤ) := by
    rw [determinantNormOrder_scalar_uniformizer, Nat.mul_one]
  let zH : Eˣ := Units.map (algebraMap F E : F →* E) zG
  have hzH : determinantNormOrder F (GeneralLinear.scalar zH : GeneralLinear m E) =
      ((m * d : ℕ) : ℤ) := by
    rw [← baseChange_scalar, determinantNormOrder_baseChange_scalar_uniformizer, hfr]
  -- the Galois conjugates of `τ`
  let P : Fin d → Representation ℂ (GeneralLinear m E) W :=
    fun i => τ.comp (entrywiseAut (σ₀ ^ (i : ℕ)) m).toMonoidHom
  have hPsc : ∀ i, GeneralLinear.IsSupercuspidal (P i) := fun i =>
    isSupercuspidal_comp_entrywiseAut (σ := σ₀ ^ (i : ℕ)) (P := τ) hτ
  have hPi : ∀ i, (P i).IsIrreducible := fun i =>
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff τ _).2 hτi
  let BP : ∀ i, InvariantPositiveForm (P i) := fun i => invariantPositiveFormComp Bτ _
  have hne := conjugates_pairwise_isEmpty_equiv hσ τ hns
  have hτsq : JacquetLanglands.IsSquareIntegrable τ :=
    isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal hm τ hτi hτ ⟨Bτ⟩
  obtain ⟨μZ, _⟩ := exists_isHaarMeasure_centralQuotient E m
  obtain ⟨cc, -⟩ := (hτsq μZ).2
  obtain ⟨χ, hχ⟩ := exists_zpowers_character_comp_entrywiseAut σ₀ τ cc zG
  -- formal degrees for the window measures
  have _ := normDeterminantWindowMeasure_isHaarMeasure (K := F) hmd hk zG hzG μG
  have _ := normDeterminantWindowMeasure_isHaarMeasure (K := F) hm hk zH hzH μH
  obtain ⟨dG, hdG⟩ := exists_isCentralFormalDegree F (m * d)
    (normDeterminantWindowMeasure (K := F) (m * d) μG) π
    (isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal hmd π hπi hπ ⟨Bπ⟩) hπi
  have hδex : ∀ i, ∃ δ : ℝ,
      IsCentralFormalDegree (normDeterminantWindowMeasure (K := F) (m * d) μH) (P i) δ := fun i =>
    exists_isCentralFormalDegree E m _ (P i)
      (isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal hm (P i) (hPi i) (hPsc i)
        ⟨BP i⟩) (hPi i)
  choose δ hδ using hδex
  -- the coefficients
  have hBπ : Bπ.inner uG uG ≠ 0 := InvariantPositiveForm.inner_self_ne_zero Bπ huG
  have hBπr : star (Bπ.inner uG uG) = Bπ.inner uG uG := InvariantPositiveForm.star_inner_self Bπ uG
  have hBτ : Bτ.inner uH uH ≠ 0 := InvariantPositiveForm.inner_self_ne_zero Bτ huH
  have hBτr : star (Bτ.inner uH uH) = Bτ.inner uH uH := InvariantPositiveForm.star_inner_self Bτ uH
  let α : ℂ := (dG : ℂ) / Bπ.inner uG uG
  let β : Fin d → ℂ := fun i => star c * (δ i : ℂ) / Bτ.inner uH uH
  let ℓG : SmoothDual π := α • Bπ.toSmoothDual hπ.1.1 (A uG)
  let ℓH : ∀ i, SmoothDual (P i) := fun i => β i • (BP i).toSmoothDual (hPsc i).1.1 uH
  obtain ⟨φ, hφ, hφc⟩ :=
    supercuspidalWindowCoefficientCuspForm F F (m * d) hmd π hπ (m * d) ψF hψF uG ℓG
  have hf'ex : ∀ i, ∃ g : SchwartzBruhat (GeneralLinear m E),
      (∀ x : GeneralLinear m E, g x = determinantWindow F (m * d) x *
        ψE (GeneralLinear.determinant x) * (ℓH i : Module.Dual ℂ W) (P i x⁻¹ uH)) ∧
      HasVanishingConstantTerms (g : GeneralLinear m E → ℂ) := fun i =>
    supercuspidalWindowCoefficientCuspForm F E m hm (P i) (hPsc i) (m * d) ψE hψE uH (ℓH i)
  choose f' hf' hf'c using hf'ex
  have hf₀ex : ∀ i, ∃ g : SchwartzBruhat (GeneralLinear m E),
      (∀ x : GeneralLinear m E, g x = determinantWindow F (m * d) x *
        (fun _ : Eˣ => (1 : ℂ)) (GeneralLinear.determinant x) *
          (ℓH i : Module.Dual ℂ W) (P i x⁻¹ uH)) ∧
      HasVanishingConstantTerms (g : GeneralLinear m E → ℂ) := fun i =>
    supercuspidalWindowCoefficientCuspForm F E m hm (P i) (hPsc i) (m * d) (fun _ => 1)
      (IsLocallyConstant.const 1) uH (ℓH i)
  choose f₀ hf₀ _ using hf₀ex
  have hsumapp : ∀ (g : Fin d → SchwartzBruhat (GeneralLinear m E)) (x : GeneralLinear m E),
      (∑ i, g i : SchwartzBruhat (GeneralLinear m E)) x = ∑ i, g i x := fun g x => by
    rw [Submodule.coe_sum, Finset.sum_apply]
  have hcusp : HasVanishingConstantTerms
      ((∑ i, f' i : SchwartzBruhat (GeneralLinear m E)) : GeneralLinear m E → ℂ) := by
    have h := hasVanishingConstantTerms_sum Finset.univ
      (fun i => (f' i : GeneralLinear m E → ℂ)) (fun i _ => hf'c i)
    convert h using 1
    funext x
    exact hsumapp f' x
  have hsr : ∀ r : ℝ, star (r : ℂ) = r := fun r => Complex.conj_ofReal r
  refine ⟨φ, ∑ i, f₀ i, ∑ i, f' i, star c, hφc, hcusp, ?_, ?_, star_ne_zero.2 hc, ?_⟩
  · -- `f = (ψ_E ∘ det) f₀`
    intro x
    rw [hsumapp, hsumapp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hf' i x, hf₀ i x]
    ring
  · -- matching
    intro γ hγrs μTH _ _ μTG _ _ νH νG hνH hνG hmap
    have hγE : IsRegularSemisimple γ := isRegularSemisimple_of_restrictionEmbedding hσ b hγrs
    by_cases hell : IsRegularElliptic (restrictionEmbedding b m γ)
    · have hellE : IsRegularElliptic γ :=
        (isRegularElliptic_restrictionEmbedding_iff hσ b hγrs).1 hell
      have hT : ∀ t ∈ glCentralizer (restrictionEmbedding b m γ),
          κ (GeneralLinear.determinant t) = 1 := fun t ht =>
        kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hκ γ hγrs ht
      -- the `G`-side orbital integral
      obtain ⟨ΘG, hΘG, hG⟩ := kappaOrbitalIntegral_windowCoefficient (K := F) hmd hk zG hzG π hπ
        hπi Bπ κ hκl A hA _ hell hT ψF μG dG hdG
      have hGval := hG uG α φ hφ μTG νG hνG
      have hα : (dG : ℂ)⁻¹ * (star α * Bπ.inner uG uG) = 1 := by
        have hdG0 : (dG : ℂ) ≠ 0 := by exact_mod_cast hdG.1.ne'
        simp only [α]
        rw [star_div₀, hBπr, hsr]
        field_simp
      -- the `H`-side orbital integrals
      have hA1 : ∀ i, IsKappaIntertwiner (1 : Eˣ →* Circle) (P i) 1 := fun i =>
        ⟨one_ne_zero, fun g => by ext w; simp⟩
      have hHex : ∀ i : Fin d, ∃ Θ : ℂ,
          HasCharacterValue τ hτ.1 (entrywiseAut (σ₀ ^ (i : ℕ)) m γ) Θ ∧
          (∫ t : glCentralizer γ, determinantWindow F (m * d) t.val ∂μTH) *
              orbitalIntegral γ νH (f' i) =
            ψE (GeneralLinear.determinant γ) * determinantWindow F (m * d) γ *
              star (c * Θ) := by
        intro i
        obtain ⟨Θ, hΘ, hI⟩ := kappaOrbitalIntegral_windowCoefficient (K := F) hm hk zH hzH (P i)
          (hPsc i) (hPi i) (BP i) 1 (IsLocallyConstant.of_constant _ fun _ _ => rfl) 1 (hA1 i)
          γ hellE (fun _ _ => rfl) ψE μH (δ i) (hδ i)
        have h2 := hI uH (β i) (f' i) (fun x => by rw [hf' i x]; rfl) μTH νH hνH
        rw [kappaOrbitalIntegral_one] at h2
        refine ⟨Θ, ?_, ?_⟩
        · have h1 := (hasTwistedCharacterValue_one_iff (P i) (hPsc i).1 γ Θ).1 hΘ
          exact (hasCharacterValue_comp_continuousMulEquiv_iff
            (entrywiseContinuousMulEquiv (σ₀ ^ (i : ℕ)) m) τ hτ.1 (hPsc i).1 γ Θ).1 h1
        · have hβ : ((δ i : ℂ))⁻¹ * (star (β i) * (BP i).inner uH uH) = c := by
            have hδ0 : (δ i : ℂ) ≠ 0 := by exact_mod_cast (hδ i).1.ne'
            change ((δ i : ℂ))⁻¹ * (star (star c * (δ i : ℂ) / Bτ.inner uH uH) *
              Bτ.inner uH uH) = c
            rw [star_div₀, star_mul', star_star, hBτr, hsr]
            field_simp
          rw [h2, hβ]
      choose Θ hΘ hHI using hHex
      -- additivity of the `H`-side orbital integral
      have hVH := integral_determinantWindow_glCentralizer_ne_zero (K := F) hm hk τ hτ Bτ huH γ
        hellE μTH
      have hsum : orbitalIntegral γ νH
          ((∑ i, f' i : SchwartzBruhat (GeneralLinear m E)) : GeneralLinear m E → ℂ) =
          ∑ i, orbitalIntegral γ νH (f' i) := by
        have hfun : ((∑ i, f' i : SchwartzBruhat (GeneralLinear m E)) :
            GeneralLinear m E → ℂ) = fun g => ∑ i ∈ Finset.univ, f' i g := funext (hsumapp f')
        rw [hfun]
        exact orbitalIntegral_finset_sum_of_window γ μTH μH νH hνH (m * d)
          ⟨GeneralLinear.scalar zH, scalar_mem_glCentralizer γ zH⟩ hzH hVH Finset.univ
          (fun i => (f' i : GeneralLinear m E → ℂ))
          (fun i _ => (SchwartzBruhat.locallyConstant _).continuous)
          (fun i _ => hasCompactSupport_windowCoefficient_orbit (K := F) hm (m * d) (P i)
            (hPsc i) (BP i) 1 γ hellE ψE uH (β i) (f' i) (fun x => by rw [hf' i x]; rfl))
      -- equal window volumes on the two centralizers
      have hvol : (∫ t : glCentralizer γ, determinantWindow F (m * d) t.val ∂μTH) =
          ∫ t : glCentralizer (restrictionEmbedding b m γ),
            determinantWindow F (m * d) t.val ∂μTG := by
        have h1 : (∫ t : glCentralizer γ, determinantWindow F (m * d) t.val ∂μTH) =
            ∫ t : glCentralizer γ,
              determinantWindow F (m * d) (restrictionEmbedding b m t.val) ∂μTH := by
          simp_rw [determinantWindow_restrictionEmbedding]
        have hw : Continuous (fun g : GeneralLinear (m * d) F =>
            determinantWindow F (m * d) g) :=
          (isLocallyConstant_determinantWindow (F := F) (m * d)).continuous
        have h2 : (∫ g, determinantWindow F (m * d) g ∂(Measure.map
              (fun t : glCentralizer γ => restrictionEmbedding b m t.val) μTH)) =
            ∫ t : glCentralizer γ,
              determinantWindow F (m * d) (restrictionEmbedding b m t.val) ∂μTH :=
          integral_map ((isClosedEmbedding_restrictionEmbedding b).continuous.comp
            continuous_subtype_val).measurable.aemeasurable hw.aestronglyMeasurable
        have h3 : (∫ g, determinantWindow F (m * d) g ∂(Measure.map
              (fun t : glCentralizer (restrictionEmbedding b m γ) =>
                (t : GeneralLinear (m * d) F)) μTG)) =
            ∫ t : glCentralizer (restrictionEmbedding b m γ),
              determinantWindow F (m * d) t.val ∂μTG :=
          integral_map continuous_subtype_val.measurable.aemeasurable hw.aestronglyMeasurable
        rw [h1, ← h2, hmap, h3]
      -- the character identity from the lift
      have hlift := IsKappaLift.ellipticCharacter_of_localTests hLift hΘG hΘ
        (exists_localizedKappaMatchingTests b κ hσ hκ he₀ hfix hell)
      have hL : (∫ t : glCentralizer γ, determinantWindow F (m * d) t.val ∂μTH) *
          (inductionTransferFactor b κ σ₀ e₀ γ *
            kappaOrbitalIntegral κ (restrictionEmbedding b m γ) νG φ) =
          ψE (GeneralLinear.determinant γ) * determinantWindow F (m * d) γ *
            (inductionTransferFactor b κ σ₀ e₀ γ * star ΘG) := by
        rw [mul_left_comm, hvol, hGval, hψ, determinantWindow_restrictionEmbedding, hα, one_mul]
        ring
      have hR : (∫ t : glCentralizer γ, determinantWindow F (m * d) t.val ∂μTH) *
          orbitalIntegral γ νH
            ((∑ i, f' i : SchwartzBruhat (GeneralLinear m E)) : GeneralLinear m E → ℂ) =
          ψE (GeneralLinear.determinant γ) * determinantWindow F (m * d) γ *
            (star c * ∑ i, star (Θ i)) := by
        rw [hsum]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [hHI i, star_mul]; ring
      apply mul_left_cancel₀ hVH
      rw [hL, hR, hlift]
    · have hellE : ¬ IsRegularElliptic γ := fun h =>
        hell ((isRegularElliptic_restrictionEmbedding_iff hσ b hγrs).2 h)
      have h1 : kappaOrbitalIntegral κ (restrictionEmbedding b m γ) νG φ = 0 :=
        kappaOrbitalIntegral_eq_zero_of_not_regularElliptic hmd κ hκc _ hγrs hell μG μTG νG hνG
          φ (SchwartzBruhat.locallyConstant φ).continuous.measurable
          (fun B hB μU hμU x y => (hφc B (le_of_eq hB.symm) μU hμU).2 x y)
      have h2 : orbitalIntegral γ νH
          ((∑ i, f' i : SchwartzBruhat (GeneralLinear m E)) : GeneralLinear m E → ℂ) = 0 :=
        cuspFormOrbitalVanishing E m hm μH _ hcusp γ hγE hellE μTH νH hνH
      rw [h1, h2, mul_zero]
  · -- traces
    intro j hj hadm
    have hf₀' : ∀ i g, f₀ i g = determinantWindow F (m * d) g * (ℓH i).val (P i g⁻¹ uH) :=
      fun i g => by rw [hf₀ i g]; simp only [mul_one]
    have h := distribution_sum_normWindowCoefficient (K := F) hm hk zH hzH P hPsc hPi hne χ
      (fun i => hχ (i : ℕ)) (fun _ => uH) ℓH μH δ hδ f₀ hf₀' ⟨j, hj⟩
    refine h.trans ?_
    have hℓ : (ℓH ⟨j, hj⟩).val uH = β ⟨j, hj⟩ * Bτ.inner uH uH := rfl
    have hδ0 : (δ ⟨j, hj⟩ : ℂ) ≠ 0 := by exact_mod_cast (hδ ⟨j, hj⟩).1.ne'
    rw [hℓ]
    simp only [β]
    field_simp

end Core

section Final

/-- **Matching cusp forms for cyclic automorphic induction, from the `κ`-lift.** If every
irreducible square-integrable representation of `GL_m(E)` has a `κ`-lift
(`CyclicInductionDiscreteSeriesLiftStatement`) and every irreducible `κ`-lift of a
supercuspidal representation isomorphic to none of its Galois conjugates is supercuspidal
(`CyclicInductionKappaLiftSupercuspidalStatement`), then such a supercuspidal representation
has matching cusp forms (`CyclicInductionSupercuspidalCuspFormMatchingStatement`). -/
theorem cyclicInductionSupercuspidalCuspFormMatching_of_lift
    (hLiftAll : CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW})
    (hSC : CyclicInductionKappaLiftSupercuspidalStatement.{u, v, uV, uW}) :
    CyclicInductionSupercuspidalCuspFormMatchingStatement.{u, v, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hσ hm κ hκc hκ b e₀ he₀ hfix W _ _ τ hτ hτi hns
    μG _ μH _
  classical
  let _ : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have _ : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let _ : MeasurableSpace (GeneralLinear m E) := borel _
  have _ : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have hd : 0 < d := hσ.pos
  -- a unitary real twist of `τ`
  obtain ⟨t, hτui, hτusc, ⟨Bu⟩⟩ := exists_unitary_realPowerTwist τ hm hτi hτ
  let τu := realPowerTwist ((LocalFieldData.ofInstances E).determinantNorm m) t τ
  have hnsu : ∀ k : ℕ, 0 < k → k < d → ¬ IsSigmaStable (σ₀ ^ k) m τu := fun k hk hkd h =>
    hns k hk hkd ((nonempty_equiv_conjugate_realPowerTwist_iff τ (σ₀ ^ k) t).1 h)
  have hτusq : JacquetLanglands.IsSquareIntegrable τu :=
    isSquareIntegrable_of_isUnitarizable_of_isSupercuspidal hm τu hτui hτusc ⟨Bu⟩
  -- its `κ`-lift, unitary and supercuspidal
  obtain ⟨V, _, _, π, hπ, A, c, hπi, ⟨Bπ⟩, -, hLift⟩ :=
    hLiftAll F E σ₀ d m hσ hm κ hκc hκ b e₀ he₀ hfix W τu hτui hτusq
  have hπsc : GeneralLinear.IsSupercuspidal π :=
    hSC F E σ₀ d m hσ hm κ hκc hκ b e₀ he₀ hfix W τu hτusc hτui hnsu V π hπ A c hπi hLift
  -- the real power of the absolute value on both sides
  let ψF : Fˣ → ℂ := fun x =>
    ((realPowerCharacter (LocalFieldData.ofInstances F).normalizedAbsUnits t x : ℂˣ) : ℂ)
  let ψE : Eˣ → ℂ := fun x =>
    ((realPowerCharacter (LocalFieldData.ofInstances E).normalizedAbsUnits t x : ℂˣ) : ℂ)
  have hψ : ∀ γ : GeneralLinear m E,
      ψF (GeneralLinear.determinant (restrictionEmbedding b m γ)) =
        ψE (GeneralLinear.determinant γ) := fun γ =>
    congrArg (fun z : ℂˣ => (z : ℂ)) (realPowerCharacter_determinantNorm_restrictionEmbedding b t γ)
  obtain ⟨φ, f₀, f, a, hφc, hfc, hff₀, hmatch, ha, htr⟩ :=
    cyclicInductionCuspFormMatching_of_unitaryLift hσ hm κ hκc hκ b he₀ hfix τu hτusc hτui Bu
      hnsu π hπsc hπi Bπ hLift ψF (isLocallyConstant_realPowerCharacter_normalizedAbsUnits t) ψE
      (isLocallyConstant_realPowerCharacter_normalizedAbsUnits t) hψ μG μH
  -- `f` is `f₀` multiplied by `|det|^t`
  let χH : GeneralLinear m E →* ℂˣ :=
    realPowerCharacter ((LocalFieldData.ofInstances E).determinantNorm m) t
  let _ := (LocalFieldData.ofInstances E).generalLinearTopologicalGroup m
  have hχH : IsOpen (χH.ker : Set (GeneralLinear m E)) :=
    isOpen_ker_realPowerCharacter _ ((LocalFieldData.ofInstances E).isOpen_ker_determinantNorm m) t
  have hfeq : f = characterMultiplyTest χH hχH f₀ :=
    Subtype.ext (funext fun x => by rw [hff₀ x, characterMultiplyTest_apply]; rfl)
  have htwist : ∀ k : ℕ, twist χH (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) =
      τu.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom := by
    intro k
    refine MonoidHom.ext fun g => LinearMap.ext fun w => ?_
    change (realPowerCharacter ((LocalFieldData.ofInstances E).determinantNorm m) t g : ℂ) •
        τ (entrywiseAut (σ₀ ^ k) m g) w =
      (realPowerCharacter ((LocalFieldData.ofInstances E).determinantNorm m) t
        (entrywiseAut (σ₀ ^ k) m g) : ℂ) • τ (entrywiseAut (σ₀ ^ k) m g) w
    rw [realPowerCharacter_determinantNorm_entrywiseAut]
  have hcongr : ∀ (ρ ρ' : Representation ℂ (GeneralLinear m E) W) (h : IsAdmissible ρ)
      (h' : IsAdmissible ρ'), ρ = ρ' →
        Character.distribution μH ρ h = Character.distribution μH ρ' h' := by
    rintro ρ _ h h' rfl
    rfl
  have hdist : ∀ k : ℕ, k < d →
      ∀ hk : IsAdmissible (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom),
        Character.distribution μH (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) hk f = a := by
    intro k hkd hk
    have hku : IsAdmissible (τu.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) :=
      (isSupercuspidal_comp_entrywiseAut (σ := σ₀ ^ k) (P := τu) hτusc).1
    have htw : IsAdmissible (twist χH (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom)) := by
      rw [htwist k]
      exact hku
    have h := LinearMap.congr_fun (twistedDistribution_twist_eq_comp μH
      (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) hk 1 χH hχH htw) f₀
    rw [LinearMap.comp_apply, twistedDistribution_one, twistedDistribution_one] at h
    rw [hfeq, ← h, hcongr _ _ htw hku (htwist k)]
    exact htr k hkd hku
  have hτ0 : τ.comp (entrywiseAut (σ₀ ^ 0) m).toMonoidHom = τ := by
    rw [pow_zero]
    exact comp_entrywiseAut_one_eq τ
  have hadm0 : IsAdmissible (τ.comp (entrywiseAut (σ₀ ^ 0) m).toMonoidHom) := by
    rw [hτ0]
    exact hτ.1
  refine ⟨φ, f, a, hφc, hfc, hmatch, ha, ?_, hdist⟩
  rw [← hdist 0 hd hadm0, hcongr _ _ hτ.1 hadm0 hτ0.symm]

/-- The existence of `κ`-lifts of discrete series (Henniart–Herb 1995, Theorem 8.1 (A)(i)) and
the supercuspidality of the `κ`-lifts of supercuspidal representations with trivial Galois
stabilizer (Proposition 5.5, case `d₁ = 1`) imply that such a supercuspidal representation has
cusp forms with matching `κ`-orbital integrals on which it and its Galois conjugates have one
nonzero trace (`CyclicInductionSupercuspidalCuspFormMatchingStatement`), at the universes `u`
of the base field, `v` of the extension field, `uV` of the space of the lift and `uW` of the
space of the supercuspidal representation. -/
def CyclicInductionSupercuspidalCuspFormMatchingFromLiftStatement : Prop :=
  CyclicInductionDiscreteSeriesLiftStatement.{u, v, uV, uW} →
    CyclicInductionKappaLiftSupercuspidalStatement.{u, v, uV, uW} →
    CyclicInductionSupercuspidalCuspFormMatchingStatement.{u, v, uW}

/-- Matching cusp forms from the `κ`-lift: `cyclicInductionSupercuspidalCuspFormMatching_of_lift`
at all four universe parameters. -/
theorem cyclicInductionSupercuspidalCuspFormMatchingFromLift :
    CyclicInductionSupercuspidalCuspFormMatchingFromLiftStatement.{u, v, uV, uW} :=
  cyclicInductionSupercuspidalCuspFormMatching_of_lift

end Final

end Langlands.BaseChange
