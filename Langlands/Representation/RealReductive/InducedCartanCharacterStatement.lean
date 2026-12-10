import Langlands.Representation.RealReductive.BasicRepresentation
import Langlands.Representation.RealReductive.Cartan
import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.OrbitalIntegral
import Langlands.Representation.RealReductive.RegularCharacter

/-!
# Characters of induced representations on Cartan subgroups

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` with connected real points, a
cuspidal parabolic pair `P = MAN` and basic data `(δ, ν)` (a discrete series or a nondegenerate
limit of discrete series `δ` of `M`, and `ν ∈ 𝔞_ℂ^*`), this module states the formula for a
regular character `Θ` of the basic representation `π_{δ,ν}` on the Cartan subgroups of `⁰G`
(Knapp 1986, §X.3, (10.20)–(10.27), printed pp. 347–353). Here `π_{δ,ν}` is the normalized
induced representation `P.normalizedInduction δ ν = Ind_{MAN}^G(δ ⊗ e^ν ⊗ 1)` of the module
`InducedRepresentation`; for data satisfying `IsBasicData` (module `BasicRepresentation`) the
design note `notes/representation/real-reductive-groups-design.md` (item D7.2) calls it the basic
representation.

* `ParabolicPair.inducingCharacterTerm P Θ_δ ν`: the function
  `z ↦ |D_{MA}(z)|^{1/2} Θ_δ(m) e^{ν(H)}` on `MA = Z_G(A)`, for `z = m exp H` with `m ∈ M`
  and `H ∈ 𝔞`;
* `ParabolicPair.IsLeviClassRepresentatives P h s`: `s` is a set of representatives of the
  `MA`-conjugacy classes of the elements of `MA` that are `⁰G`-conjugate to `h`;
* `InducedCartanCharacterStatement R`: (a) `Θ` vanishes almost everywhere on the regular
  elements of `⁰G` that are not conjugate into `MA`; (b) on a θ-stable Cartan subgroup
  `H' ⊆ MA` of `⁰G`, `|D_G(h)|^{1/2} Θ(h)` is the sum of the terms above over such a set of
  representatives for `h`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open MeasureTheory
open scoped Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- **The inducing character term** `|D_{MA}(z)|^{1/2} (Θ_δ ⊗ e^ν)(z)` at `z ∈ MA =
P.leviSubgroup` (Knapp 1986, §X.3, (10.23), printed p. 349). Write `z = m exp H` with
`H = P.splitCoord z ∈ 𝔞` and `m = z (exp H)⁻¹ ∈ M` (`mul_splitPartExp_inv_mem`); the term is
`|D_{MA}(z)|^{1/2} Θ_δ(m) e^{ν(H)}`, with `D_{MA}` the Weyl discriminant of the real reductive
group `MA = P.leviGroup`. `Θ_δ` is a function on `⁰M = P.zeroLevi.zeroGroup`, and `Θ_δ(m)` is
read as `0` if `m ∉ ⁰M` (this does not occur, as `⁰M = M`). -/
def inducingCharacterTerm (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)
    (z : P.leviSubgroup) : ℂ := by
  classical
  exact
    (Real.sqrt |P.leviGroup.weylDiscriminant z| : ℂ) *
      (if hm : (⟨_, P.mul_splitPartExp_inv_mem z⟩ : P.zeroLeviSubgroup) ∈
          P.zeroLevi.zeroGroup then
        Θδ ⟨_, hm⟩
      else 0) *
      Complex.exp (ν (P.splitCoord z))

/-- **Representatives of the `MA`-classes in the `⁰G`-class of `h`.** The finite set
`s ⊆ MA = P.leviSubgroup` is a set of representatives of the `MA`-conjugacy classes of the
elements of `MA` that are `⁰G`-conjugate to `h ∈ ⁰G`: every element of `s` is `⁰G`-conjugate
to `h`, and every element `g h g⁻¹` (`g ∈ ⁰G`) that lies in `MA` is `MA`-conjugate to exactly
one element of `s`. -/
def IsLeviClassRepresentatives (h : R.zeroGroup) (s : Finset P.leviSubgroup) : Prop :=
  (∀ x ∈ s, ∃ g : R.zeroGroup, (x : G) = ((g * h * g⁻¹ : R.zeroGroup) : G)) ∧
  ∀ g : R.zeroGroup, ((g * h * g⁻¹ : R.zeroGroup) : G) ∈ P.leviSubgroup →
    ∃! x : P.leviSubgroup, x ∈ s ∧
      ∃ m : P.leviSubgroup, (x : G) = (m : G) * ((g * h * g⁻¹ : R.zeroGroup) : G) * (m : G)⁻¹

end ParabolicPair

/-- **Characters of induced representations on Cartan subgroups** (Knapp 1986, §X.3,
(10.20)–(10.23), printed pp. 347–349). Let `R` have connected real points, `P = MAN` a
parabolic pair and `(δ, ν)` basic data (`IsBasicData`: `P` cuspidal, `δ` an irreducible
discrete series of `M` or a nondegenerate limit of discrete series of `M` that is unitary on `M`,
`ν ∈ 𝔞_ℂ^*`), `Θ_δ` a regular character
function of `δ` on `⁰M` for a Haar measure of `⁰M`, `χ` a character of the split component `A_G`
by whose inverse `A_G` acts on the normalized induced representation
`π_{δ,ν} = P.normalizedInduction δ ν = Ind_{MAN}^G(δ ⊗ e^ν ⊗ 1)` (the `A_G`-part of `ν` is
`χ⁻¹`), and `Θ` a regular character function of `π_{δ,ν}` for `χ` and a Haar measure `μ` of
`⁰G`. Then:

(a) for `μ`-almost every regular `g ∈ ⁰G` that is not conjugate into `MA = P.leviSubgroup`,
`Θ(g) = 0`;

(b) for every θ-stable Cartan subalgebra `𝔥` whose Cartan subgroup `H' ⊆ ⁰G` lies in `MA` and
every Haar measure of `H'`, for almost every regular `h ∈ H'`: the `MA`-conjugacy classes of
the elements of `MA` that are `⁰G`-conjugate to `h` have a finite set of representatives, and
for every such set `s` (`IsLeviClassRepresentatives`),
`|D_G(h)|^{1/2} Θ(h) = Σ_{x ∈ s} |D_{MA}(x)|^{1/2} (Θ_δ ⊗ e^ν)(x)`,
the terms being `inducingCharacterTerm`. When the Cartan subgroups of `MA` that are
`⁰G`-conjugate to `H'` are `MA`-conjugate to `H'`, the `w⁻¹ h w`, `w` running over
representatives of `W(⁰G, H') / W(MA, H')`, form such a set: this is Knapp's form (10.27). -/
def InducedCartanCharacterStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  R.IsConnectedRealPoints →
  ∀ (P : ParabolicPair R) (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup)
    (ν : P.ComplexDual), P.IsBasicData δ ν →
  ∀ (μM : Measure P.zeroLevi.zeroGroup), μM.IsHaarMeasure →
  ∀ (χM : P.zeroLevi.splitComponent →* ℂˣ) (Θδ : P.zeroLevi.zeroGroup → ℂ),
    IsRegularCharacterFunction (R := P.zeroLevi) δ χM μM Θδ →
  ∀ (χ : R.splitComponent →* ℂˣ),
    (∀ (a : R.splitComponent) (x : (P.normalizedInduction δ ν).Space),
      (P.normalizedInduction δ ν).action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) →
  ∀ (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
  ∀ Θ : R.zeroGroup → ℂ, IsRegularCharacterFunction (R := R) (P.normalizedInduction δ ν) χ μ Θ →
    -- (a) vanishing off the conjugates of `MA`
    (∀ᵐ (g : R.zeroGroup) ∂μ, R.IsRegular (g : G) → (∀ x : G, x * (g : G) * x⁻¹ ∉ P.leviSubgroup) →
      Θ g = 0) ∧
    -- (b) the values on a θ-stable Cartan subgroup `H' ⊆ MA`
    ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥 →
      (∀ h ∈ R.cartanSubgroup 𝔥, ((h : R.zeroGroup) : G) ∈ P.leviSubgroup) →
      ∀ (μH : Measure (R.cartanSubgroup 𝔥)), μH.IsHaarMeasure →
      ∀ᵐ (h : R.cartanSubgroup 𝔥) ∂μH, R.IsRegular ((h : R.zeroGroup) : G) →
        (∃ s : Finset P.leviSubgroup, P.IsLeviClassRepresentatives (h : R.zeroGroup) s) ∧
        ∀ s : Finset P.leviSubgroup, P.IsLeviClassRepresentatives (h : R.zeroGroup) s →
          (Real.sqrt |R.weylDiscriminant ((h : R.zeroGroup) : G)| : ℂ) * Θ h =
            ∑ x ∈ s, P.inducingCharacterTerm Θδ ν x

end Langlands.RealReductive
