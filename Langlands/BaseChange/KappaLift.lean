import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.TwistedCharacter

/-!
# `κ`-lifts for cyclic automorphic induction

After Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)*
(1995), 3.7 and 3.9 (printed pp. 141 and 143), with the intertwiner convention of
Henniart–Lemaire (2006), §4.2 (printed p. 1252). For a character `κ` of `F^×`:

* `IsKappaIntertwiner κ π A` requires a nonzero linear map `A` from `(κ ∘ det) ⊗ π` to `π`
  intertwining the two actions.
* `IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c` expresses that `π` is a `κ`-lift of `τ` with
  operator `A` and constant `c`. It requires `c ≠ 0`, `IsKappaIntertwiner κ π A`, and
  `tr(π(φ) ∘ A) = c · tr τ(f)` for all Haar measures and all matching (`AreKappaMatching`)
  Schwartz–Bruhat functions `φ` on `GL_{md}(F)` supported in the regular semisimple set and
  `f` on `GL_m(E)` supported in the elements regular semisimple in `GL_{md}(F)`.

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

section Intertwiner

variable {F : Type u} [Field F] {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A nonzero intertwining operator from `(κ ∘ det) ⊗ π` to `π`. This direction gives the
character covariance of Henniart–Herb 3.9 with orbital integrals weighted by `κ ∘ det`. -/
def IsKappaIntertwiner (κ : Fˣ →* Circle) (π : Representation ℂ (GeneralLinear n F) V)
    (A : Module.End ℂ V) : Prop :=
  A ≠ 0 ∧ ∀ g : GeneralLinear n F,
    π g ∘ₗ A = (κ (GeneralLinear.determinant g) : ℂ) • (A ∘ₗ π g)

end Intertwiner

section Lift

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {d m : ℕ}
variable [T2Space (GeneralLinear (m * d) F)] [LocallyCompactSpace (GeneralLinear (m * d) F)]
  [TotallyDisconnectedSpace (GeneralLinear (m * d) F)]
  [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [TotallyDisconnectedSpace (GeneralLinear m E)]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- The `κ`-lift relation of Henniart–Herb 3.7 with the intertwiner direction for the
covariance of 3.9. The constant `c` is nonzero and `A` intertwines the twist with `π`.
For every pair of Haar measures `μG` on `GL_{md}(F)` and
`μH` on `GL_m(E)` and all matching Schwartz–Bruhat functions `φ` on `GL_{md}(F)`, supported in
the regular semisimple set, and `f` on `GL_m(E)`, supported in the elements whose image in
`GL_{md}(F)` is regular semisimple, `tr(π(φ) ∘ A) = c · tr τ(f)`. -/
def IsKappaLift (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E) (e₀ : E)
    (τ : Representation ℂ (GeneralLinear m E) W) (hτ : IsAdmissible τ)
    (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
    (A : Module.End ℂ V) (c : ℂ) : Prop :=
  c ≠ 0 ∧ IsKappaIntertwiner κ π A ∧
    letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
    haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear m E) := borel _
    haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E)),
      IsRegularSupported φ →
      (∀ h : GeneralLinear m E, f h ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m h)) →
      AreKappaMatching b κ σ₀ e₀ μG μH φ f →
        twistedDistribution μG π hπ A φ = c * Character.distribution μH τ hτ f

end Lift

end Langlands.BaseChange
