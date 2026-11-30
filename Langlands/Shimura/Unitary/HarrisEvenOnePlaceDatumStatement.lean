import Langlands.Shimura.Unitary.HarrisCMCompositeSplitCenterStatement
import Langlands.Shimura.Unitary.HarrisReflexAtEmbeddingStatement
import Langlands.Shimura.Unitary.ClozelOnePlaceExistenceStatement
import Langlands.Shimura.Unitary.DivisionCondition

/-! # The one-place division datum of Harris's construction over an even-degree base

For a CM field `E = E₀ K₀`, with `E₀` totally real of even degree over `ℚ` and `K₀`
imaginary quadratic, and a finite place `v` of `E` above a rational prime split in `K₀`:
the division algebra with involution of the second kind of Clozel 1991, Proposition 2.3,
divided at the two places of `E` above the place `v₀` of `E₀` below `v`, of Harris's
signature, quasi-split at the other finite places of `E₀`, with Harris's charts at a
complex embedding above the distinguished real place and the reflex field of the datum
at that embedding. Two local statements on a general datum accompany it: the two places
of the CM field above a split place of the real field are conjugate, and a quasi-split
completion splits at every place above it. The three are statements, not proved here.
See `HarrisEvenOnePlaceDatumStatement.md`.
-/

noncomputable section

universe u v w

set_option autoImplicit false

namespace Langlands.Shimura.FiniteUnitary

open NumberField _root_.Algebra Langlands.Global
open Langlands.GaloisRepresentation (residueCharacteristic)
open scoped NumberField

/-- **The two places above a split place are conjugate.** For a CM field `K`, quadratic
over the totally real field `E`, and a finite place `v₀` of `E` split in `K`
(`IsSplitPlace`), every place `w` of `K` above `v₀` differs from its complex conjugate
`Harris.conjPlace K w`, the conjugate lies above `v₀`, and every place of `K` above `v₀`
is one of the two. -/
def SplitPlaceConjugatePairStatement : Prop :=
  ∀ (E : Type u) (K : Type v) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsCMField K] [Algebra E K] [IsQuadraticExtension E K]
    (v₀ : Langlands.Global.FinitePlace E), IsSplitPlace E K v₀ →
    ∀ w : Langlands.Global.FinitePlace K, w.asIdeal.LiesOver v₀.asIdeal →
      w ≠ Harris.conjPlace K w ∧ (Harris.conjPlace K w).asIdeal.LiesOver v₀.asIdeal ∧
        ∀ q : Langlands.Global.FinitePlace K, q.asIdeal.LiesOver v₀.asIdeal →
          q = w ∨ q = Harris.conjPlace K w

/-- **A quasi-split completion splits above.** If the algebra with involution of the
second kind is Clozel's maximal-Witt model at the finite place `v` of the totally real
field (`IsQuasiSplitAt`), then at every place `w` of the CM field above `v` the completed
algebra `K_w ⊗_K A` is isomorphic to the matrix algebra `M_n(K_w)` (`IsSplitAt`). -/
def QuasiSplitIsSplitAtStatement : Prop :=
  ∀ (E : Type u) (K : Type v) (A : Type w) [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K] [IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    (n : ℕ) (D : CentralSimpleUnitaryData E K A n) (v : Langlands.Global.FinitePlace E),
    IsQuasiSplitAt D.toSecondKindInvolution n v →
    ∀ w : Langlands.Global.FinitePlace K, w.asIdeal.LiesOver v.asIdeal → IsSplitAt K A w n

/-- **The one-place division datum for the CM composite** (Clozel 1991, Proposition 2.3
and the remark allowing the split place to be prescribed, printed pp. 105–106, for the
division and quasi-split profile; Harris 1997, §1, printed pp. 79–80, and §2, printed
pp. 88–89, for the composite field, the split prime, the CM type and the reflex field).
Let `E` be a CM field with intermediate fields `E₀`, totally real of even
degree over `ℚ`, and `K₀`, imaginary quadratic, with `E₀ ⊔ K₀ = ⊤`; let `n = r + 1 ≥ 2`
and let `v` be a finite place of `E` whose rational residue characteristic splits in
`K₀`, with `v₀` the place of `E₀` below `v`. Then `E/E₀` is quadratic, `K₀` is a CM
field quadratic over `ℚ`, and there are a central simple algebra `A` of rank `n` over `E`
with an involution of the second kind `D` (finite over `ℚ`, the rational structure
through `E₀`), a complex embedding `e` of `E` and Harris's charts `C` for the CM-type
section induced from `e` on `K₀`, such that:

* `D` is a division algebra;
* the distinguished real place of `C` is the real place of `E₀` below `e`, the
  distinguished embedding of `C` is `e`, and the reflex field of `D` with these charts is
  `e(E)`;
* `E₀` has a real place other than the distinguished one;
* `v₀` is split in `E`, the algebra is divided at the places above `v₀`, and `D` is
  quasi-split (Clozel's maximal-Witt model) at the other finite places of `E₀`;
* `v` lies above `v₀`, `v` differs from its conjugate `v̄`, the places of `E` above `v₀`
  are `v` and `v̄`, the completed algebra is a division algebra at `v` and at `v̄`, and it
  is a matrix algebra at every other finite place of `E`. -/
def HarrisEvenOnePlaceDatumStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (E₀ K₀ : IntermediateField ℚ E)
    [IsTotallyReal E₀], Module.finrank ℚ K₀ = 2 → IsTotallyComplex K₀ → E₀ ⊔ K₀ = ⊤ →
    Even (Module.finrank ℚ E₀) →
    ∀ (r : ℕ), 1 ≤ r → ∀ v : Langlands.Global.FinitePlace E,
      Harris.IsSplitImaginaryQuadratic (residueCharacteristic v) K₀ →
      ∃ (_ : IsQuadraticExtension E₀ E) (_ : IsCMField K₀) (_ : IsQuadraticExtension ℚ K₀)
        (A : Type) (ringA : Ring A),
        letI : Ring A := ringA
        ∃ (algE : Algebra E A) (algℚ : Algebra ℚ A),
          letI : Algebra E A := algE
          letI : Algebra ℚ A := algℚ
          ∃ (_ : IsScalarTower ℚ E₀ A) (_ : IsScalarTower ℚ E A) (_ : Module.Finite ℚ A)
            (D : CentralSimpleUnitaryData E₀ E A (r + 1)) (e : E →+* ℂ)
            (C : HarrisSignatureCharts D.toSecondKindInvolution (r + 1)
              (harrisCMSection E₀ (algebraMap K₀ E) (e.comp (algebraMap K₀ E)))),
            let v₀ := v.under (𝓞 E₀)
            D.IsDivision ∧
            C.distinguished = realPlaceBelow E₀ e ∧ C.distinguishedEmbedding = e ∧
            D.realReflexField C = e.toRatAlgHom.fieldRange ∧
            (∃ τ, τ ≠ C.distinguished) ∧
            IsSplitPlace E₀ E v₀ ∧ IsDivisionAbove (K := E) (A := A) v₀ ∧
            (∀ u : Langlands.Global.FinitePlace E₀, u ≠ v₀ →
              IsQuasiSplitAt D.toSecondKindInvolution (r + 1) u) ∧
            v.asIdeal.LiesOver v₀.asIdeal ∧ v ≠ Harris.conjPlace E v ∧
            (∀ q : Langlands.Global.FinitePlace E, q.asIdeal.LiesOver v₀.asIdeal →
              q = v ∨ q = Harris.conjPlace E v) ∧
            IsDivisionAt E A v ∧ IsDivisionAt E A (Harris.conjPlace E v) ∧
            ∀ p : Langlands.Global.FinitePlace E, p ≠ v → p ≠ Harris.conjPlace E v →
              IsSplitAt E A p (r + 1)

end Langlands.Shimura.FiniteUnitary
