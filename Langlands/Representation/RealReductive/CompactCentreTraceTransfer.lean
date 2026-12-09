import Langlands.Representation.RealReductive.IntegratedOperator
import Langlands.Representation.RealReductive.ZeroReductive

/-!
# Passage from `G` to `⁰G`: representations, test functions and traces

For a linear real reductive group `R : RealReductiveGroup 𝔸 G` of inner type, `⁰G` carries the
linear real reductive structure `R.zeroReductive hR`, and `G = ⁰G × A_G` with
`A_G = R.splitComponent` central (`SplitComponentProductStatement`, part (i)). This module
defines `HilbertRepresentation.restrict π H`, the restriction of a Hilbert representation of
`G` to a subgroup `H` on the same Hilbert space, and states, without proving it,
`CompactCentreTraceTransferStatement`: `⁰G` is a real reductive group of inner type with
trivial split component and compact centre; for a fixed continuous character `χ` of `A_G`,
restriction to `⁰G` is a bijection from the equivalence classes of Hilbert representations of
`G` on which `A_G` acts by `χ⁻¹` onto the equivalence classes of Hilbert representations of
`⁰G`, and it preserves and reflects irreducibility, admissibility and, together with
unitarity of `χ`, unitarity; restriction of functions is a bijection from `TestFunction R χ`
onto `TestFunction R₀ 1`, `R₀ = R.zeroReductive hR`; and it preserves the traces over `⁰G`.

Sources: Clozel–Delorme 1985, remark on printed p. 387; Kottwitz 1992, (4.1), printed p. 660;
Wallach 1988, 2.2.2–2.2.3, printed pp. 48–49; Borel–Wallach 2000, 0.3.1–0.3.2, printed p. 5.
-/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

namespace HilbertRepresentation

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- **Restriction to a subgroup**: the Hilbert representation `π|_H` of the subgroup `H` on the
Hilbert space of `π`, in which `h ∈ H` acts by `π(h)`. Joint continuity is that of `π`
composed with the inclusion `H × V → G × V`. -/
def restrict (π : HilbertRepresentation.{u, w} G) (H : Subgroup G) :
    HilbertRepresentation.{u, w} H where
  Space := π.Space
  action := π.action.comp H.subtype
  continuous_action := π.continuous_action.comp (continuous_subtype_val.prodMap continuous_id)

/-- An element of `H` acts in `π|_H` as it acts in `π`. -/
@[simp] theorem restrict_action_apply (π : HilbertRepresentation.{u, w} G) (H : Subgroup G)
    (h : H) (x : π.Space) : (π.restrict H).action h x = π.action (h : G) x :=
  rfl

end HilbertRepresentation

/-- **Passage from `G` to `⁰G` for groups of inner type** (Clozel–Delorme 1985, remark on
printed p. 387; Kottwitz 1992, (4.1), printed p. 660; Wallach 1988, 2.2.2–2.2.3, printed
pp. 48–49). For every linear real reductive group `R` of inner type, with
`R₀ = R.zeroReductive hR` the real reductive group `⁰G`, and every character `χ` of
`A_G = R.splitComponent` with `a ↦ (χ a : ℂ)` continuous, say that a Hilbert representation
`π` of `G` has `A_G`-character `χ⁻¹` if `π(a) x = (χ a)⁻¹ x` for all `a ∈ A_G` and all `x`.
Then:

* (o) `R₀` is of inner type, its split component is trivial, its group `⁰(⁰G)` is all of `⁰G`,
  and the centre of `⁰G` is compact;
* (a) every Hilbert representation of `⁰G` is equivalent to the restriction of a Hilbert
  representation of `G` with `A_G`-character `χ⁻¹`, and two Hilbert representations of `G`
  with `A_G`-character `χ⁻¹` are equivalent if and only if their restrictions to `⁰G` are;
* (b) for `π` with `A_G`-character `χ⁻¹`, restriction to `⁰G` preserves and reflects
  irreducibility and admissibility (for `R.maximalCompact` and `R₀.maximalCompact`), and, on a
  nonzero space, `π` is unitary if and only if `π|⁰G` is unitary and `χ` is unitary;
* (c) restriction to `⁰G` maps `TestFunction R χ` into `TestFunction R₀ 1`, every element of
  `TestFunction R₀ 1` is the restriction of exactly one element of `TestFunction R χ`, and for
  `π` with `A_G`-character `χ⁻¹`, measures `μ` on `⁰G` and `μ₀` on `R₀.zeroGroup` with
  `μ₀.map Subtype.val = μ`, and `c : ℂ`, `π` has trace `c` at `f` over `⁰G` for `μ` if and only
  if `π|⁰G` has trace `c` at `f|⁰G` over `R₀.zeroGroup` for `μ₀`. -/
def CompactCentreTraceTransferStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (hR : R.IsInnerType)
    (χ : R.splitComponent →* ℂˣ), Continuous (fun a : R.splitComponent => (χ a : ℂ)) →
    -- (o) `⁰G` as a real reductive group
    ((R.zeroReductive hR).IsInnerType ∧ (R.zeroReductive hR).splitComponent = ⊥ ∧
      (R.zeroReductive hR).zeroGroup = ⊤ ∧
      IsCompact (Subgroup.center R.zeroGroup : Set R.zeroGroup)) ∧
    -- (a) bijection on equivalence classes for the fixed `χ`
    ((∀ σ : HilbertRepresentation.{v, w} R.zeroGroup,
        ∃ π : HilbertRepresentation.{v, w} G,
          (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x) ∧
            σ.IsEquivalent (π.restrict R.zeroGroup)) ∧
      ∀ π π' : HilbertRepresentation.{v, w} G,
        (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x) →
        (∀ (a : R.splitComponent) (x : π'.Space), π'.action (a : G) x = (χ a : ℂ)⁻¹ • x) →
          (π.IsEquivalent π' ↔ (π.restrict R.zeroGroup).IsEquivalent (π'.restrict R.zeroGroup))) ∧
    -- (b) irreducibility, admissibility and unitarity
    (∀ π : HilbertRepresentation.{v, w} G,
      (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x) →
      (π.IsIrreducible ↔ (π.restrict R.zeroGroup).IsIrreducible) ∧
      (Langlands.Archimedean.IsAdmissible π.action R.maximalCompact ↔
        Langlands.Archimedean.IsAdmissible (π.restrict R.zeroGroup).action
          (R.zeroReductive hR).maximalCompact) ∧
      (Nontrivial π.Space →
        (π.IsUnitary ↔
          (π.restrict R.zeroGroup).IsUnitary ∧ ∀ a : R.splitComponent, ‖(χ a : ℂ)‖ = 1))) ∧
    -- (c) test functions and traces
    ((∀ f : TestFunction R χ,
        (fun h : R.zeroGroup => f.val (h : G)) ∈ TestFunction (R.zeroReductive hR) 1) ∧
      (∀ φ : TestFunction (R.zeroReductive hR) 1,
        ∃! f : TestFunction R χ, (fun h : R.zeroGroup => f.val (h : G)) = φ.val) ∧
      ∀ π : HilbertRepresentation.{v, w} G,
        (∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (χ a : ℂ)⁻¹ • x) →
        ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
          [MeasurableSpace (R.zeroReductive hR).zeroGroup]
          [BorelSpace (R.zeroReductive hR).zeroGroup]
          (μ : Measure R.zeroGroup) (μ₀ : Measure (R.zeroReductive hR).zeroGroup),
          μ₀.map Subtype.val = μ →
          ∀ (f : TestFunction R χ) (c : ℂ),
            HasTraceOn π.action R.zeroGroup μ f.val c ↔
              HasTraceOn (π.restrict R.zeroGroup).action (R.zeroReductive hR).zeroGroup μ₀
                (fun h : R.zeroGroup => f.val (h : G)) c)

end Langlands.RealReductive
