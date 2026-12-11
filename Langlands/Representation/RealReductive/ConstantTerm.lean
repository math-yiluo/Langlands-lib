import Langlands.Representation.RealReductive.Induction
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.ParabolicInducingSlice
import Langlands.Representation.RealReductive.ParabolicZeroLeviSlice

/-! # The `K`-conjugation average and the constant term along a parabolic pair

For a linear real reductive group `G` with maximal compact subgroup `K` and a parabolic pair
`P = MAN`, this file defines

* `RealReductiveGroup.conjugationAverage`: the average `x ↦ ∫_K f(k x k⁻¹) dk` of a function on
  `⁰G` over conjugation by `K`, for the normalized Haar measure of `K`
  (Wallach 1988, 7.4.4, printed p. 245);
* `ParabolicPair.constantTerm`: Harish-Chandra's constant term
  `f^P(m) = e^{-ρ(H(m))} ∫_N f(n m) dn` on the Levi slice `MA ∩ ⁰G`
  (Wallach 1988, 7.2.1, printed p. 231);
* the two pieces of the Levi slice that carry the analysis of the constant term: the subspace
  `ParabolicPair.splitZeroPart` of `𝔞` whose one-parameter subgroups stay in `⁰G`, with its
  exponential `ParabolicPair.splitZeroExp` into the Levi slice, and the inclusion
  `ParabolicPair.leviZeroToSlice` of the zero group `⁰(MA) = M` of the Levi group into the Levi
  slice.
-/

noncomputable section

open MeasureTheory
open Langlands.LinearLieGroup Langlands.Shimura

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-- **The `K`-conjugation average** of a function `f` on `⁰G` (Wallach 1988, 7.4.4, printed
p. 245): `x ↦ ∫_K f(k x k⁻¹) dk`, for the normalized Haar measure `dk` of `K`. -/
def conjugationAverage (f : R.zeroGroup → ℂ) (x : R.zeroGroup) : ℂ :=
  ∫ k, f (Subgroup.inclusion R.maximalCompact_le_zeroGroup k * x *
    (Subgroup.inclusion R.maximalCompact_le_zeroGroup k)⁻¹) ∂R.maximalCompactHaar

end RealReductiveGroup

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

/-- **The constant term along `P`** (Harish-Chandra; Wallach 1988, 7.2.1, printed p. 231) of a
function `f` on `⁰G`, for a Haar measure `dn` of the nilradical subgroup `N`: the function
`m ↦ e^{-ρ(H(m))} ∫_N f(n m) dn` on the Levi slice `MA ∩ ⁰G`, where `H(m) ∈ 𝔞` is the split
coordinate of `m` and `ρ` the half-sum of the positive roots of `𝔞` with multiplicities. Writing
`m = m₀ a` with `m₀ ∈ M` and `a = exp H(m) ∈ A`, the factor is `a^{-ρ}`. -/
def constantTerm [MeasurableSpace P.nilradicalSubgroup] (μN : Measure P.nilradicalSubgroup)
    (f : R.zeroGroup → ℂ) (m : P.leviSlice) : ℂ :=
  Real.exp (-P.rho (P.splitCoord ⟨((m : R.zeroGroup) : G), m.2⟩)) *
    ∫ n, f (⟨(n : G), P.nilradicalSubgroup_le_zeroGroup n.2⟩ * m) ∂μN

/-- **The zero part `𝔞 ∩ ⁰𝔤` of the split component**: the vectors `Y ∈ 𝔞` with
`exp(tY) ∈ ⁰G` for every real `t`. -/
def splitZeroPart : Submodule ℝ P.splitPart :=
  R.lieZeroGroup.comap (Submodule.inclusion P.splitPart_le : P.splitPart →ₗ[ℝ] R.lieAlgebra)

theorem mem_splitZeroPart {Y : P.splitPart} :
    Y ∈ P.splitZeroPart ↔ ∀ t : ℝ, R.exp (t • ⟨(Y : 𝔸), P.splitPart_le Y.2⟩) ∈ R.zeroGroup :=
  Iff.rfl

/-- `exp Y` for `Y ∈ 𝔞 ∩ ⁰𝔤`, as an element of the Levi slice `MA ∩ ⁰G`. -/
def splitZeroExp (Y : P.splitZeroPart) : P.leviSlice :=
  ⟨⟨(P.splitPartExp Y : G), by
      rw [P.coe_splitPartExp]
      simpa using P.mem_splitZeroPart.mp Y.2 1⟩,
    (P.splitPartExp Y).2⟩

@[simp] theorem coe_splitZeroExp (Y : P.splitZeroPart) :
    (((P.splitZeroExp Y : R.zeroGroup)) : G) = R.exp ⟨((Y : P.splitPart) : 𝔸),
      P.splitPart_le (Y : P.splitPart).2⟩ :=
  rfl

/-- The inclusion of the zero group `⁰(MA) = M` of the Levi group into the Levi slice
`MA ∩ ⁰G`. -/
def leviZeroToSlice : P.leviGroup.zeroGroup →* P.leviSlice where
  toFun m := ⟨⟨((m : P.leviSubgroup) : G),
      P.zeroLeviSubgroup_le_zeroGroup ⟨(m : P.leviSubgroup).2, m.2⟩⟩, (m : P.leviSubgroup).2⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem coe_leviZeroToSlice (m : P.leviGroup.zeroGroup) :
    (((P.leviZeroToSlice m : R.zeroGroup)) : G) = ((m : P.leviSubgroup) : G) :=
  rfl

theorem continuous_leviZeroToSlice : Continuous P.leviZeroToSlice :=
  (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _)

end ParabolicPair

end Langlands.RealReductive
