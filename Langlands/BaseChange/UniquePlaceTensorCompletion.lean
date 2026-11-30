import Langlands.BaseChange.TwistedEllipticNonvanishingTransport
import Langlands.Global.AdelicFunctoriality.UniquePlaceTensor
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction

/-!
# The completed tensor product at a place with a single place above it

For a finite extension of number fields `E/F` and a finite place `v` of `F` with exactly one
place `w` of `E` above it, the `w`-component of the Library's `finiteTensorMap v` is an
isomorphism of `F_v`-algebras `F_v ⊗_F E ≃ E_w`, a homeomorphism for the module topology on
`F_v ⊗_F E`. For a cyclic extension with generator `σ` it carries `id ⊗ σ` to the extension of
`σ` to `E_w`. As an application, `TwistedSupercuspidalEllipticNonvanishingStatement` for `E_w`
gives the nonvanishing of the twisted traces, on the σ-elliptic set, of the pullback to
`GL_n(F_v ⊗_F E)` of an irreducible supercuspidal representation of `GL_n(E_w)`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.JacquetLanglands Langlands.HarmonicAnalysis
open NumberField IsDedekindDomain
open Langlands.Global Langlands.Global.AdelicFunctoriality
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.BaseChange

universe uF uE uW

section Nonvanishing

variable {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] {v : Langlands.Global.FinitePlace F} (w : FinitePlacesAbove E v)
  (hw : ∀ w' : FinitePlacesAbove E v, w' = w)

include hw in
/-- **Twisted traces at a place with a single place above it are detected on the σ-elliptic
set.** Let `E/F` be a cyclic extension of number fields with generator `σ` of degree `l`, `v` a
finite place of `F` with exactly one place `w` of `E` above it, and `τ` an irreducible
supercuspidal representation of `GL_n(E_w)`, `0 < n`. Give `F_v ⊗_F E` its module topology
over `F_v`, and let `PiV` be `τ` viewed as a representation of `GL_n(F_v ⊗_F E)` through the
`w`-component of `finiteTensorMap v`. Assuming `TwistedSupercuspidalEllipticNonvanishingStatement`,
for every `σv = id ⊗ σ`-intertwiner `A` of `PiV` and every Haar measure `μ` on
`GL_n(F_v ⊗_F E)`, some Schwartz–Bruhat function supported in the σv-elliptic set has
`tr (PiV(φ) ∘ A) ≠ 0`. -/
theorem exists_sigmaEllipticSupported_twistedDistribution_ne_zero_uniquePlace
    (hNV : TwistedSupercuspidalEllipticNonvanishingStatement.{uF, uE, uW})
    {σ : E ≃ₐ[F] E} {l : ℕ} (hσ : IsCyclicAlgebra σ l) {n : ℕ} (hn : 0 < n)
    [ValuativeRel (v.adicCompletion F)] [IsNonarchimedeanLocalField (v.adicCompletion F)]
    [TopologicalSpace (v.adicCompletion F ⊗[F] E)]
    [IsModuleTopology (v.adicCompletion F) (v.adicCompletion F ⊗[F] E)]
    [IsTopologicalRing (v.adicCompletion F ⊗[F] E)]
    [T2Space (GeneralLinear n (v.adicCompletion F ⊗[F] E))]
    [LocallyCompactSpace (GeneralLinear n (v.adicCompletion F ⊗[F] E))]
    [TotallyDisconnectedSpace (GeneralLinear n (v.adicCompletion F ⊗[F] E))]
    [MeasurableSpace (GeneralLinear n (v.adicCompletion F ⊗[F] E))]
    [BorelSpace (GeneralLinear n (v.adicCompletion F ⊗[F] E))]
    {W : Type uW} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear n (w.1.adicCompletion E)) W)
    (hsc : GeneralLinear.IsSupercuspidal τ) (hirr : τ.IsIrreducible)
    (hP : IsAdmissible (τ.comp (Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
        (finiteTensorMap v).toRingHom))))
    (A : SigmaIntertwiner (Algebra.TensorProduct.congr AlgEquiv.refl σ :
        (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F] (v.adicCompletion F ⊗[F] E)) n
      (τ.comp (Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
          (finiteTensorMap v).toRingHom))))
    (μ : Measure (GeneralLinear n (v.adicCompletion F ⊗[F] E))) [μ.IsHaarMeasure] :
    ∃ φ : SchwartzBruhat (GeneralLinear n (v.adicCompletion F ⊗[F] E)),
      IsSigmaEllipticSupported (Algebra.TensorProduct.congr AlgEquiv.refl σ :
        (v.adicCompletion F ⊗[F] E) ≃ₐ[v.adicCompletion F] (v.adicCompletion F ⊗[F] E)) l
        (φ : _ → ℂ) ∧
      twistedDistribution μ (τ.comp (Matrix.GeneralLinearGroup.map
        ((Pi.evalRingHom (fun q : FinitePlacesAbove E v => q.1.adicCompletion E) w).comp
          (finiteTensorMap v).toRingHom))) hP A.toLinearMap φ ≠ 0 := by
  obtain ⟨hgal, hgen⟩ := hσ.isGalois_and_zpowers
  have hE' := Langlands.Automorphic.Unramified.isCyclicAlgebra_uniquePlace w hw σ hgen
  rw [hσ.2.1] at hE'
  have := isModuleTopology_adicCompletion w
  have : CharZero (v.adicCompletion F) :=
    charZero_of_injective_algebraMap (algebraMap F (v.adicCompletion F)).injective
  let e := uniquePlaceTensorEquiv w hw
  refine exists_sigmaEllipticSupported_twistedDistribution_ne_zero_of_ringEquiv hNV hE' hn
    e.toRingEquiv (continuous_uniquePlaceTensorEquiv w hw)
    (continuous_uniquePlaceTensorEquiv_symm w hw) (fun a => e.commutes a)
    (fun x => uniquePlaceTensorEquiv_congr w hw σ x) _ ?_ τ hsc hirr hP A μ
  ext g i j
  rfl

end Nonvanishing

end Langlands.BaseChange
