import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.TwistedCharacter
import Langlands.ClassFieldTheory.Local.Norms

/-!
# Statement: regular elements with centralizer in `ker(κ ∘ det)` come from `GL_m(E)`

Let `E/F` be a cyclic extension of degree `d` of nonarchimedean local fields of characteristic
zero and `κ` a character of `F^×` whose kernel is the norm subgroup of `E`. If `γ ∈ GL_n(F)` is
regular semisimple and `κ ∘ det` is trivial on its centralizer, then `d` divides `n` and, for
`n = m d` and every `F`-basis `b` of `E`, `γ` is conjugate in `GL_{md}(F)` to the image of an
element of `GL_m(E)` under `restrictionEmbedding b m`. This is the argument at the end of
Henniart–Herb, *Automorphic induction for `GL(n)` (over local nonarchimedean fields)* (1995),
3.9 (printed pp. 143–144). Statement only; not proved here. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

/-- Let `F` be a nonarchimedean local field of characteristic zero, `E` a nonarchimedean local
field that is a finite-dimensional `F`-algebra with its module topology and cyclic of degree `d`
with generator `σ`, and `κ : F^× → S¹` a character whose kernel is the norm subgroup
`LocalClassField.normSubgroup F E`. Then:

* for every `n` and every regular semisimple `γ ∈ GL_n(F)` such that `κ ∘ det` is trivial on
  the centralizer of `γ`, `d ∣ n`;
* for every `m`, every `F`-basis `b` of `E` and every regular semisimple `γ ∈ GL_{md}(F)` such
  that `κ ∘ det` is trivial on the centralizer of `γ`, there are `g ∈ GL_{md}(F)` and
  `h ∈ GL_m(E)` with `g⁻¹ γ g = restrictionEmbedding b m h`. -/
def KappaTrivialCentralizerRestrictionStatement.{u, v} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (d : ℕ), IsCyclicAlgebra σ d →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
      (∀ (n : ℕ) (γ : GeneralLinear n F), IsRegularSemisimple γ →
        (∀ c ∈ glCentralizer γ, κ (GeneralLinear.determinant c) = 1) → d ∣ n) ∧
      ∀ (m : ℕ) (b : Module.Basis (Fin d) F E) (γ : GeneralLinear (m * d) F),
        IsRegularSemisimple γ →
        (∀ c ∈ glCentralizer γ, κ (GeneralLinear.determinant c) = 1) →
          ∃ (g : GeneralLinear (m * d) F) (h : GeneralLinear m E),
            g⁻¹ * γ * g = restrictionEmbedding b m h

end Langlands.BaseChange
