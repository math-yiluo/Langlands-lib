import Langlands.BaseChange.KappaLift
import Langlands.ClassFieldTheory.Local.Norms
import Langlands.JacquetLanglands.RegularElliptic
import Langlands.Representation.Classification.Supercuspidal
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# Elliptic test functions for cyclic automorphic induction of a supercuspidal representation

For a nonarchimedean local field `F` of characteristic zero, a cyclic extension `E/F` of
degree `d` with generator `σ₀`, a character `κ` of `F^×` whose kernel is the norm group of
`E`, and an irreducible supercuspidal representation `τ` of `GL_m(E)`: for all Haar measures
there are Schwartz–Bruhat functions `φ` on `GL_{md}(F)` and `f` on `GL_m(E)` with matching
`κ`-orbital integrals (`AreKappaMatching`), `φ` supported in the regular elliptic elements of
`GL_{md}(F)` with strongly regular image in `PGL_{md}`, and `f` supported in the elements of
`GL_m(E)` that are regular elliptic in `GL_m(E)` and in `GL_{md}(F)` with strongly regular
images in `PGL_m` and `PGL_{md}`, such that the traces of `τ` and of its conjugates `τ ∘ σ₀^k`
on `f` are one and the same nonzero number. The module also defines the condition
`IsProjectivelyStronglyRegular` on an element of `GL_n`.

This is the local input at the second special place in the simple trace formula comparison
of Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)*
(1995), §7 (7.7, printed pp. 167–169), for a given cuspidal representation whose component
there is `τ`: a function on `GL_{md}(F)` supported near an element at which the sum of the
characters of the conjugates of `τ` does not vanish, and its partner on `GL_m(E)` given by
Theorem 3.8 (i) (printed p. 142). Statement only. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uW

/-- An element `g` of `GL_n(K)` has strongly regular image in `PGL_n`: `g` is regular
semisimple, and over an algebraic closure `K̄` of `K` no conjugate `x g x⁻¹`, `x ∈ GL_n(K̄)`, is
a nontrivial scalar multiple `z g`, `z ∈ K̄^×`, of `g`. For `n > 0` and regular semisimple `g`
the second condition says that the centralizer of the image of `g` in `PGL_n(K̄)` is connected.
For `n = 0` the predicate holds for no element: `GL_0` is trivial, so the equation holds for
every `z ∈ K̄^×`, and `K̄^×` is not trivial. -/
def IsProjectivelyStronglyRegular {K : Type u} [Field K] {n : ℕ} (g : GeneralLinear n K) :
    Prop :=
  IsRegularSemisimple g ∧
    ∀ (z : (AlgebraicClosure K)ˣ) (x : GeneralLinear n (AlgebraicClosure K)),
      x * Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g * x⁻¹ =
          GeneralLinear.scalar z *
            Matrix.GeneralLinearGroup.map (algebraMap K (AlgebraicClosure K)) g →
        z = 1

/-- Elliptic test functions for an irreducible supercuspidal representation `τ` of
`GL_m(E)`. For all Haar measures `μG` on `GL_{md}(F)` and `μH` on `GL_m(E)` (Borel
σ-algebras) there are Schwartz–Bruhat functions `φ` on `GL_{md}(F)` and `f` on `GL_m(E)` and
a nonzero `a` such that `φ` vanishes outside the regular elliptic elements of `GL_{md}(F)`
with strongly regular image in `PGL_{md}`, `f` vanishes outside the elements `h` of `GL_m(E)`
that are regular elliptic with strongly regular image in `PGL_m` and whose image in
`GL_{md}(F)` under the embedding defined by `b` is regular elliptic with strongly regular image
in `PGL_{md}`, `φ` and `f` have matching `κ`-orbital integrals for the basis `b` and the
element `e₀`, `tr τ(f) = a` and `tr (τ ∘ σ₀^k)(f) = a` for every `k < d`. -/
def CyclicInductionSupercuspidalEllipticTestStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W) (hτ : GeneralLinear.IsSupercuspidal τ),
      τ.IsIrreducible →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear m E) := borel _
      haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
      ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
        (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure],
      ∃ (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E))
        (a : ℂ),
        (∀ g : GeneralLinear (m * d) F, φ g ≠ 0 →
          IsRegularElliptic g ∧ IsProjectivelyStronglyRegular g) ∧
        (∀ h : GeneralLinear m E, f h ≠ 0 →
          IsRegularElliptic h ∧ IsProjectivelyStronglyRegular h ∧
            IsRegularElliptic (restrictionEmbedding b m h) ∧
            IsProjectivelyStronglyRegular (restrictionEmbedding b m h)) ∧
        AreKappaMatching b κ σ₀ e₀ μG μH φ f ∧
        a ≠ 0 ∧
        Character.distribution μH τ hτ.1 f = a ∧
        ∀ k : ℕ, k < d →
          ∀ hk : IsAdmissible (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom),
            Character.distribution μH (τ.comp (entrywiseAut (σ₀ ^ k) m).toMonoidHom) hk f = a

end Langlands.BaseChange
