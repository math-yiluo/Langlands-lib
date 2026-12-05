import Langlands.BaseChange.CyclicInductionDiscreteSeriesSpectralComparisonStatement
import Langlands.BaseChange.CyclicGlobalizationPlaceComparison
import Langlands.Automorphic.Unramified.InducedEulerCuspidalFiberStatement
import Langlands.Automorphic.AssociatedFactorStatement
import Langlands.Global.Factors.CuspidalPairFactorData

/-!
# Statement: the trace identity on the Hecke fibres of a globalized discrete series

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
§§8.2–8.10 (printed pp. 173–177), the output of the comparison of the simple trace formulas for
`GL_m` over `L` and for `GL_{md}` over `K` in the situation of
`CyclicInductionDiscreteSeriesSpectralComparisonStatement`, in an adapted form. For some Haar
measures there are a cuspidal representation `T` of `GL_m` over `L` whose component at the unique
place above `v₀` is `τ`, a family of cuspidal representations of `GL_m` over `L` with the induced
Euler polynomials of `T` that contains every Galois conjugate of `T`, with coefficients that agree
and are nonzero on the conjugates of `T`, and a family of cuspidal representations of `GL_{md}`
over `K` that are weak automorphic inductions of `T`, with `κ`-intertwiners at `v₀` and
coefficients, such that the two weighted sums of local traces at `v₀` agree on every matching pair
of regularly supported test functions. This module states the proposition and does not prove it.
See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Automorphic
open Langlands.Unramified
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open scoped TensorProduct FiniteExtension
open Langlands.Global.CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

universe u v uW

local instance fibreTraceRationalAddCommGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions M n) :=
  Submodule.addCommGroup _
local instance fibreTraceContinuousAddCommGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions M n) :=
  Submodule.addCommGroup _
local instance fibreTraceSmoothAddCommGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions M n) :=
  Submodule.addCommGroup _
local instance fibreTraceFormsAddCommGroup (M : Type) [Field M] [NumberField M] (n : ℕ) :
    AddCommGroup (AutomorphicForms M n) :=
  Submodule.addCommGroup _
local instance fibreTraceLocalSpaceAddCommGroup {M : Type} [Field M] [NumberField M]
    {n : ℕ} {v : Langlands.Global.FinitePlace M} (A : LocalRealization M n v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- The local component at `w` of a spectral presentation of a cuspidal representation of
`GL_{r+1}` over `L`, read on `GL_{r+1}(E)` through a ring isomorphism `θ : E ≃ L_w`. -/
def presentationComponentVia {L : Type} [Field L] [NumberField L]
    [CompactSpace (AdeleQuotient L)] {r : ℕ}
    {U : CuspidalOperatorRealization L r} (Q : CuspidalSpectralPresentation.{0, 0} U)
    (w : Langlands.Global.FinitePlace L) {E : Type v} [Field E] (θ : E ≃+* w.adicCompletion L) :
    Representation ℂ (GeneralLinear (r + 1) E) (Q.localComponent w).Space :=
  (Q.localComponent w).representation.comp (Matrix.GeneralLinearGroup.map θ.toRingHom)

/-- The local component at `v` of a spectral presentation of a cuspidal representation of
`GL_{n+1}` over `K`, read on `GL_N(F)` for `N = n + 1` through a ring isomorphism
`φ : K_v ≃ F` and the relabelling of rows and columns along `n + 1 = N`. -/
def presentationComponentReindexed {K : Type} [Field K] [NumberField K]
    [CompactSpace (AdeleQuotient K)] {n : ℕ}
    {S : CuspidalOperatorRealization K n} (D : CuspidalSpectralPresentation.{0, 0} S)
    (v : Langlands.Global.FinitePlace K) {F : Type u} [Field F] (φ : v.adicCompletion K ≃+* F) {N : ℕ}
    (hn : n + 1 = N) :
    Representation ℂ (GeneralLinear N F) (D.localComponent v).Space :=
  (D.localComponent v).representation.comp
    ((Matrix.GeneralLinearGroup.map φ.symm.toRingHom).comp
      (GeneralLinear.reindex (R := F) (finCongr hn)).symm.toMonoidHom)

/-- Henniart–Herb §§8.2–8.10 in an adapted form: the comparison of the simple trace formula for
`GL_{r+1}` over `L` with the `κ`-weighted simple trace formula for `GL_{(r+1)d}` over `K`,
restricted to the Hecke eigensystem of a cuspidal `T` over `L` whose component at the unique
place `w₀` above `v₀` is `τ`. With the data of `CyclicInductionDiscreteSeriesSpectralComparisonStatement`
for `m = r + 1`, a number `n` with `n + 1 = (r + 1) d`, the unique place `w₀` above `v₀` and
`θ : E ≃ L_{w₀}` composed of `ψ⁻¹` and `tensorUniqueCompletion`, there are Haar measures `μG`, `μH`,
a cuspidal `T` with presentation `P` (irreducible admissible components, component at `w₀` read
through `θ` isomorphic to `τ`), cuspidal `ρ i` over `L` (pairwise non-isomorphic, irreducible
admissible components, the induced Euler polynomials of `T` at almost every place of `K`, every
Galois conjugate of `T` among them) with coefficients `a i` equal to `a₀ ≠ 0` on the conjugates
of `T`, and cuspidal `Π j` of `GL_{n+1}` over `K` (pairwise non-isomorphic, unitary central
character, irreducible admissible components, weak automorphic inductions of `T`) with
`κ`-intertwiners `A j` of their components at `v₀` read on `GL_{(r+1)d}(F)` and coefficients
`c j`, such that for every pair `(φ', f)` of `κ`-matching regularly supported functions,
`∑ i, a i · tr ρ_i(f) = ∑ j, c j · tr(Π_j(φ') ∘ A j)`, both sums converging. -/
def CyclicInductionDiscreteSeriesFibreTraceIdentityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d r : ℕ), IsCyclicAlgebra σ₀ d →
    ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
      [CompactSpace (AdeleQuotient K)] [CompactSpace (AdeleQuotient L)]
      (σK : L ≃ₐ[K] L), IsCyclicAlgebra σK d →
      (∀ w : NumberField.InfinitePlace K, TraceFormula.IsCyclicShiftSplit K L w.Completion σK d) →
    ∀ (v₀ : HeightOneSpectrum (𝓞 K)) (φ : v₀.adicCompletion K ≃+* F)
      (ψ : v₀.adicCompletion K ⊗[K] L ≃+* E),
      Continuous φ → Continuous φ.symm →
      (∀ a : v₀.adicCompletion K, ψ (a ⊗ₜ[K] (1 : L)) = algebraMap F E (φ a)) →
      (∀ y : v₀.adicCompletion K ⊗[K] L,
        ψ (Algebra.TensorProduct.congr
            (AlgEquiv.refl : v₀.adicCompletion K ≃ₐ[v₀.adicCompletion K] _) σK y) =
          σ₀ (ψ y)) →
      (letI : TopologicalSpace (v₀.adicCompletion K ⊗[K] L) :=
        moduleTopology (v₀.adicCompletion K) (v₀.adicCompletion K ⊗[K] L)
       Continuous ψ ∧ Continuous ψ.symm) →
      (∀ (S : Finset (HeightOneSpectrum (𝓞 K))) (N : ℕ),
        ∃ v : HeightOneSpectrum (𝓞 K), v ∉ S ∧ N ≤ Ideal.absNorm v.asIdeal ∧
          (Ideal.map (algebraMap (𝓞 K) (𝓞 L)) v.asIdeal).IsPrime) →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ ((r + 1) * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear (r + 1) E) W),
      τ.IsIrreducible → JacquetLanglands.IsSquareIntegrable τ →
    ∀ (n : ℕ) (hn : n + 1 = (r + 1) * d)
      (w₀ : FinitePlacesAbove L v₀) (hw₀ : ∀ w : FinitePlacesAbove L v₀, w = w₀),
      haveI := LocalFieldTopology.generalLinear_t2Space F ((r + 1) * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F ((r + 1) * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F ((r + 1) * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E (r + 1)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (r + 1)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (r + 1)
      letI : MeasurableSpace (GeneralLinear ((r + 1) * d) F) := borel _
      haveI : BorelSpace (GeneralLinear ((r + 1) * d) F) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear (r + 1) E) := borel _
      haveI : BorelSpace (GeneralLinear (r + 1) E) := ⟨rfl⟩
      let θ : E ≃+* w₀.1.adicCompletion L :=
        ψ.symm.trans (tensorUniqueCompletion v₀ w₀ hw₀).toRingEquiv
      ∃ (μG : Measure (GeneralLinear ((r + 1) * d) F)) (_ : μG.IsHaarMeasure)
        (μH : Measure (GeneralLinear (r + 1) E)) (_ : μH.IsHaarMeasure)
        (T : CuspidalOperatorRealization L r) (P : CuspidalSpectralPresentation.{0, 0} T),
        HasIrreducibleAdmissibleComponents P ∧
        Nonempty (Representation.Equiv (presentationComponentVia P w₀.1 θ) τ) ∧
        ∃ (I : Type) (ρ : I → CuspidalOperatorRealization L r)
          (Q : ∀ i, CuspidalSpectralPresentation.{0, 0} (ρ i))
          (hQ : ∀ i, IsAdmissible (presentationComponentVia (Q i) w₀.1 θ))
          (a : I → ℂ) (a₀ : ℂ),
          Function.Injective (fun i => (ρ i).isoClass) ∧
          (∀ i, HasIrreducibleAdmissibleComponents (Q i)) ∧
          (∀ i, ∀ᶠ v : Langlands.Global.FinitePlace K in Filter.cofinite,
            ∃ (h : ∀ w : FinitePlacesAbove L v, w.1 ∉ P.spectralSystem.exceptional)
              (h' : ∀ w : FinitePlacesAbove L v, w.1 ∉ (Q i).spectralSystem.exceptional),
              SpectralSystem.inducedEulerPolynomial P.spectralSystem v h =
                SpectralSystem.inducedEulerPolynomial (Q i).spectralSystem v h') ∧
          (∀ g : L ≃ₐ[K] L, ∃ i, T.isoClass.IsGaloisConjugate g (ρ i).isoClass) ∧
          (∀ i (g : L ≃ₐ[K] L), T.isoClass.IsGaloisConjugate g (ρ i).isoClass → a i = a₀) ∧
          a₀ ≠ 0 ∧
          ∃ (J : Type) (Ξ : J → CuspidalOperatorRealization K n)
            (D : ∀ j, CuspidalSpectralPresentation.{0, 0} (Ξ j))
            (hD : ∀ j, IsAdmissible (presentationComponentReindexed (D j) v₀ φ hn))
            (A : ∀ j, Module.End ℂ ((D j).localComponent v₀).Space) (c : J → ℂ),
            Function.Injective (fun j => (Ξ j).isoClass) ∧
            (∀ j, HasUnitaryCentralCharacter (Ξ j) ∧
              HasIrreducibleAdmissibleComponents (D j) ∧
              (D j).spectralSystem.IsArithmeticWeakInductionOf P.spectralSystem ∧
              IsKappaIntertwiner κ (presentationComponentReindexed (D j) v₀ φ hn) (A j)) ∧
            ∀ (φ' : SchwartzBruhat (GeneralLinear ((r + 1) * d) F))
              (f : SchwartzBruhat (GeneralLinear (r + 1) E)),
              IsRegularSupported φ' →
              (∀ h : GeneralLinear (r + 1) E, f h ≠ 0 →
                IsRegularSemisimple (restrictionEmbedding b (r + 1) h)) →
              AreKappaMatching b κ σ₀ e₀ μG μH φ' f →
                ∃ s : ℂ,
                  HasSum (fun i => a i * Character.distribution μH
                    (presentationComponentVia (Q i) w₀.1 θ) (hQ i) f) s ∧
                  HasSum (fun j => c j * twistedDistribution μG
                    (presentationComponentReindexed (D j) v₀ φ hn) (hD j) (A j) φ') s

end Langlands.BaseChange
