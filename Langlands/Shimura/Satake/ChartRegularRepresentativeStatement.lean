import Langlands.Shimura.Satake.ChartWeyl

/-! # Regular representatives of chart cocharacters -/

open NumberField IsDedekindDomain WithZero
open scoped NumberField Valued WithZero

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality

variable {E K A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "F" => p.adicCompletion ℚ
local notation "Places" => FinitePlacesAbove K p

/-- Diagonal matrix coordinates with entries in the image of the rational completion. -/
def HasChartDiagonal (c : UnramifiedChart σ p n) (t : c.torus)
    (a : Places → Fin n → Fˣ) : Prop :=
  (pointUnit c.charts t.1 : MatrixProduct K p n) =
    fun w => Matrix.diagonal fun i => FiniteExtension.completionMap p w.1 (a w i : F)

/-- Every cocharacter valuation has a representative whose diagonal entries are
pairwise distinct at each place, with Weyl conjugate obtained by permuting the entries. -/
def ChartRegularRepresentativeStatement (c : UnramifiedChart σ p n)
    (hp : IsUnramifiedAt p K) (hn : 0 < n) : Prop :=
  ∀ (m : localCocharacters E K p n) (s : localWeylGroup E K p n),
    ∃ (t t' : c.torus) (a : Places → Fin n → Fˣ),
      chartValuation c hp hn t.1 = m ∧
      chartValuation c hp hn t'.1 = s • m ∧
      t'.1 = weylPoint c s * t.1 * (weylPoint c s)⁻¹ ∧
      HasChartDiagonal c t a ∧
      HasChartDiagonal c t' (fun w i => a w ((s.1 w)⁻¹ i)) ∧
      (∀ w, Function.Injective (a w)) ∧
      ∀ w i, Valued.v (a w i : F) = exp (-m.1.1 w i)

end Langlands.Shimura.KottwitzUnramified.Satake
