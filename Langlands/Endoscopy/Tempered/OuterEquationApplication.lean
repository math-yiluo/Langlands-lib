import Langlands.Endoscopy.Tempered.OuterConjugateCell
import Langlands.Endoscopy.Tempered.SignedOuterNormalizationStatement
import Langlands.Endoscopy.GenericIntertwining.Equations

/-! # The exceptional outer equation on the conjugate cell

Let `δ` be an element of `G` such that `δ` and `δ⁻¹` preserve `U` and `χ`. For the parabolic
decomposition `D` take the conjugate decomposition `D.conj δ`, the conjugator `D.conjugator δ`
with representative `δ`, and for a Jacquet cell `C` the conjugate cell `C.conj δ _`. The
exceptional equation of AGIKMS Theorem 1.8.1(1) for the functional `D.conjFunctional δ _ Λ₀` is
the Whittaker equation `Λ ∘ R = Λ₀ ∘ I(δ⁻¹)`, whose source functional
`D.translateFunctional δ _ Λ₀` is `Λ₀` after right translation by `δ⁻¹`.

This gives `Tempered.OuterEquationData` from two values of continued Jacquet integrals on the
same cell `C`, one at `τ` and one at `u.act τ`, together with the exceptional equation and the
remaining conditions on `C`, the lift and the parabolic. The exceptional equation itself follows
from the comparison `Lift.Comparison` of the specialization argument of §2.1, through
`Lift.Comparison.exceptional`, when the comparison's source functional is `Ω z` after right
translation by `δ⁻¹` and `δ` lies in the flatness subgroup. -/

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v

/-- The conjugate `g K g⁻¹` of a subgroup `K` by an element `g` of `K` is `K`. -/
theorem conjugateSubgroup_eq_self {G : Type u} [Group G] {g : G} {K : Subgroup G} (hg : g ∈ K) :
    conjugateSubgroup g K = K := by
  ext x
  rw [mem_conjugateSubgroup]
  constructor
  · intro hx
    have e : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [← e]
    exact K.mul_mem (K.mul_mem hg hx) (K.inv_mem hg)
  · intro hx
    exact K.mul_mem (K.mul_mem (K.inv_mem hg) hx) hg

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

namespace Parabolic

variable (D : Parabolic G) (g : G)

/-- The Whittaker functional `Λ ∘ I(g⁻¹)` on the sections of `D`, for `I = D.ind π`. It is a
Whittaker functional for `U` and `χ` when `g⁻¹` preserves them. -/
def translateFunctional {U : Subgroup G} {χ : U →* ℂˣ} (hg : Outer.Preserves g⁻¹ U χ)
    {π : Representation ℂ D.M V} (Λ : Whittaker.functionals U χ (D.ind π)) :
    Whittaker.functionals U χ (D.ind π) :=
  ⟨Λ.val ∘ₗ D.ind π g⁻¹, by
    intro n v
    obtain ⟨m, hm, hχ⟩ := hg n
    change Λ.val (D.ind π g⁻¹ (D.ind π n v)) = (χ n : ℂ) * Λ.val (D.ind π g⁻¹ v)
    rw [ind_ind, hm, ← ind_ind, Λ.property m, hχ]⟩

@[simp] theorem translateFunctional_apply {U : Subgroup G} {χ : U →* ℂˣ}
    (hg : Outer.Preserves g⁻¹ U χ) {π : Representation ℂ D.M V}
    (Λ : Whittaker.functionals U χ (D.ind π)) (f : D.sections π) :
    (D.translateFunctional g hg Λ).val f = Λ.val (D.ind π g⁻¹ f) :=
  rfl

/-- After left translation by `g`, the conjugate functional is the original functional after
right translation by `g⁻¹`. -/
theorem conjFunctional_left {U : Subgroup G} {χ : U →* ℂˣ} (hg : Outer.Preserves g⁻¹ U χ)
    {π : Representation ℂ D.M V} (Λ : Whittaker.functionals U χ (D.ind π)) (f : D.sections π) :
    (D.conjFunctional g hg Λ).val ((D.conjugator g).left π f) = Λ.val (D.ind π g⁻¹ f) := by
  change Λ.val (D.ind π g⁻¹ (((D.conjugator g).left π).symm ((D.conjugator g).left π f))) = _
  rw [Representation.Equiv.symm_apply_apply]

/-- `conjFunctional_left` as an equality of linear forms: the conjugate functional after left
translation by `g` is `translateFunctional`. -/
theorem conjFunctional_comp_left {U : Subgroup G} {χ : U →* ℂˣ} (hg : Outer.Preserves g⁻¹ U χ)
    {π : Representation ℂ D.M V} (Λ : Whittaker.functionals U χ (D.ind π)) :
    (D.conjFunctional g hg Λ).val.comp ((D.conjugator g).left π).toIntertwiningMap.toLinearMap =
      (D.translateFunctional g hg Λ).val :=
  LinearMap.ext fun f => D.conjFunctional_left g hg Λ f

/-- The exceptional equation for the conjugator `D.conjugator g` and the conjugate functional of
`Λ₀` is the Whittaker equation with source functional `Λ₀ ∘ I(g⁻¹)`. -/
theorem exceptionalEquation_conjFunctional_iff (w : Lift D D) {U : Subgroup G} {χ : U →* ℂˣ}
    (hg : Outer.Preserves g⁻¹ U χ) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (D.ind (w.act π)))
    (Λ₀ : Whittaker.functionals U χ (D.ind π))
    (Λ : Whittaker.functionals U χ (D.ind (w.act π))) :
    w.ExceptionalEquation (D.conjugator g) π R (D.conjFunctional g hg Λ₀) Λ ↔
      w.WhittakerEquation π R (D.translateFunctional g hg Λ₀) Λ := by
  unfold Lift.ExceptionalEquation Lift.WhittakerEquation
  rw [conjFunctional_comp_left]

/-- The Whittaker equation with source functional `Λ₀ ∘ I(g⁻¹)`, pointwise:
`Λ (R f) = Λ₀ (I(g⁻¹) f)` for every section `f`. -/
theorem whittakerEquation_translateFunctional_iff (w : Lift D D) {U : Subgroup G}
    {χ : U →* ℂˣ} (hg : Outer.Preserves g⁻¹ U χ) (π : Representation ℂ D.M V)
    (R : (D.ind π).IntertwiningMap (D.ind (w.act π)))
    (Λ₀ : Whittaker.functionals U χ (D.ind π))
    (Λ : Whittaker.functionals U χ (D.ind (w.act π))) :
    w.WhittakerEquation π R (D.translateFunctional g hg Λ₀) Λ ↔
      ∀ f, Λ.val (R f) = Λ₀.val (D.ind π g⁻¹ f) := by
  unfold Lift.WhittakerEquation
  constructor
  · intro h f
    exact LinearMap.congr_fun h f
  · intro h
    exact LinearMap.ext h

end Parabolic

variable [MeasurableSpace G] [BorelSpace G]

/-- The exceptional equation for the conjugate parabolic `D.conj δ` and the conjugate functional
of `Ω 0`, from a comparison along the line `π` whose source functional is `Ω z ∘ I(δ⁻¹)`
(`translateFunctional`). Here `Ω` is continued on the cell `C` for the subgroup `K`, and `δ` lies
in `K`. -/
theorem Lift.Comparison.exceptional_conj {U : Subgroup G} {χ : U →* ℂˣ} {D : Parabolic G}
    {w : Lift D D} {δ : G} {K : Subgroup G} {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (w.act (π z)))}
    {Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (D.ind (w.act (π z)))}
    {c r : ℂ → ℂ} {s : ℂ} {S A : Set ℂ} {C : JacquetCell U} {ω : Module.Dual ℂ V}
    (hδ : Outer.Preserves δ U χ) (hδ' : Outer.Preserves δ⁻¹ U χ) (hδK : δ ∈ K)
    (h : w.Comparison K π J R (fun z => (D.translateFunctional δ hδ' (Ω z)).val) Ωw c r s S)
    (hc : C.Continues χ D K π ω Ω S A)
    (hp : Tendsto (c * r) (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    w.ExceptionalEquation (D.conjugator δ) (π 0) (R 0) (D.conjFunctional δ hδ' (Ω 0))
      (Ωw 0) := by
  have hc' := hc.conj (g := δ) (h := fun _ hn => hδ.conj_mem (C.le hn))
    (fun _ hn => hδ.conj_character (C.le hn)) hδ'
  rw [conjugateSubgroup_eq_self hδK] at hc'
  have h' : w.Comparison K π J R
      (fun z => (D.conjFunctional δ hδ' (Ω z)).val.comp
        ((D.conjugator δ).left (π z)).toIntertwiningMap.toLinearMap) Ωw c r s S := by
    simp only [Parabolic.conjFunctional_comp_left]
    exact h
  exact h'.exceptional hδK hc' hp

end Langlands.Endoscopy.GenericIntertwining

namespace Langlands.Endoscopy.Tempered

open GenericIntertwining Whittaker

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- `OuterEquationData` from two values of continued Jacquet integrals on the same cell `C`:
`Λ₀` at `τ` and `Λ` at `u.act τ`. The parabolic, conjugator, cell and conjugation of the
existential are `P.conj δ`, `P.conjugator δ`, `C.conj δ _` and `C.conjEquiv δ _`, and the
second Jacquet value is `P.conjFunctional δ hδ' Λ₀`. -/
theorem outerEquationData_of_jacquetValue {H U : Subgroup G} {χ : U →* ℂˣ} {δ : G}
    {P : Parabolic G} {u : Lift P P} {τ : Representation ℂ P.M V}
    {T : (P.ind τ).IntertwiningMap (P.ind (u.act τ))} {ω : Module.Dual ℂ V}
    (C : JacquetCell U) (Λ₀ : functionals U χ (P.ind τ))
    (Λ : functionals U χ (P.ind (u.act τ)))
    (hu : u.rep ∉ H) (hs : IsSmooth (τ.comp P.split.projection)) (hP : IsClosed (P.P : Set G))
    (hδ : Outer.Preserves δ U χ) (hδ' : Outer.Preserves δ⁻¹ U χ)
    (hlong : C.long ∈ H) (hdom : IsClosed (C.domain : Set G))
    (hemb : Topology.IsOpenEmbedding
      (fun b : P.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)))
    (hker : IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain))
    (hΛ₀ : JacquetValue C χ P τ ω Λ₀) (hΛ : JacquetValue C χ P (u.act τ) ω Λ)
    (hT : u.ExceptionalEquation (P.conjugator δ) τ T (P.conjFunctional δ hδ' Λ₀) Λ) :
    OuterEquationData H U χ δ P u τ T ω :=
  ⟨hu, hs, hP, P.conj δ, P.conjugator δ, C, C.conj δ fun _ hn => hδ.conj_mem (C.le hn),
    C.conjEquiv δ _, Λ, P.conjFunctional δ hδ' Λ₀, rfl, hlong, rfl, fun _ => rfl,
    C.measurePreserving_conjEquiv δ _, hdom, hemb, hker, hΛ, hΛ₀.conj δ hδ hδ', hT⟩

/-- `outerEquationData_of_jacquetValue` with the exceptional equation in the form of the Whittaker
equation `Λ ∘ T = Λ₀ ∘ I(δ⁻¹)`. -/
theorem outerEquationData_of_translate {H U : Subgroup G} {χ : U →* ℂˣ} {δ : G}
    {P : Parabolic G} {u : Lift P P} {τ : Representation ℂ P.M V}
    {T : (P.ind τ).IntertwiningMap (P.ind (u.act τ))} {ω : Module.Dual ℂ V}
    (C : JacquetCell U) (Λ₀ : functionals U χ (P.ind τ))
    (Λ : functionals U χ (P.ind (u.act τ)))
    (hu : u.rep ∉ H) (hs : IsSmooth (τ.comp P.split.projection)) (hP : IsClosed (P.P : Set G))
    (hδ : Outer.Preserves δ U χ) (hδ' : Outer.Preserves δ⁻¹ U χ)
    (hlong : C.long ∈ H) (hdom : IsClosed (C.domain : Set G))
    (hemb : Topology.IsOpenEmbedding
      (fun b : P.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)))
    (hker : IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain))
    (hΛ₀ : JacquetValue C χ P τ ω Λ₀) (hΛ : JacquetValue C χ P (u.act τ) ω Λ)
    (hT : u.WhittakerEquation τ T (P.translateFunctional δ hδ' Λ₀) Λ) :
    OuterEquationData H U χ δ P u τ T ω :=
  outerEquationData_of_jacquetValue C Λ₀ Λ hu hs hP hδ hδ' hlong hdom hemb hker hΛ₀ hΛ
    ((P.exceptionalEquation_conjFunctional_iff δ u hδ' τ T Λ₀ Λ).mpr hT)

/-- `OuterEquationData` at the point `π 0` of a line, with the operator `R 0`, from a comparison
along the line whose source functional is `Ω z ∘ I(δ⁻¹)`, the
continuation of `Ω` on the cell `C` for a subgroup `K` containing `δ` and `C.long`, the Jacquet
value of `Ωw 0` on `C`, and the remaining conditions on `C`, the lift and the parabolic. -/
theorem outerEquationData_of_comparison {H U : Subgroup G} {χ : U →* ℂˣ} {δ : G}
    {P : Parabolic G} {u : Lift P P} {K : Subgroup G} {π : ℂ → Representation ℂ P.M V}
    {J R : ∀ z, (P.ind (π z)).IntertwiningMap (P.ind (u.act (π z)))}
    {Ω : ∀ z, functionals U χ (P.ind (π z))}
    {Ωw : ∀ z, functionals U χ (P.ind (u.act (π z)))}
    {c r : ℂ → ℂ} {s : ℂ} {S A : Set ℂ} {ω : Module.Dual ℂ V} (C : JacquetCell U)
    (hu : u.rep ∉ H) (hs : IsSmooth ((π 0).comp P.split.projection))
    (hP : IsClosed (P.P : Set G))
    (hδ : Outer.Preserves δ U χ) (hδ' : Outer.Preserves δ⁻¹ U χ) (hδK : δ ∈ K)
    (hlong : C.long ∈ H) (hlongK : C.long ∈ K) (hdom : IsClosed (C.domain : Set G))
    (hemb : Topology.IsOpenEmbedding
      (fun b : P.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)))
    (hker : IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain))
    (hc : C.Continues χ P K π ω Ω S A) (hw : JacquetValue C χ P (u.act (π 0)) ω (Ωw 0))
    (h : u.Comparison K π J R (fun z => (P.translateFunctional δ hδ' (Ω z)).val) Ωw c r s S)
    (hp : Tendsto (c * r) (𝓝[≠] (0 : ℂ)) (𝓝 1)) :
    OuterEquationData H U χ δ P u (π 0) (R 0) ω :=
  outerEquationData_of_jacquetValue C (Ω 0) (Ωw 0) hu hs hP hδ hδ' hlong hdom hemb hker
    ⟨K, π, Ω, S, A, hlongK, hc, rfl, HEq.rfl⟩ hw (h.exceptional_conj hδ hδ' hδK hc hp)

end Langlands.Endoscopy.Tempered
