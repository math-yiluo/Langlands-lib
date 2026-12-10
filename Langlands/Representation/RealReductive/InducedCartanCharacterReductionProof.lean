import Langlands.Representation.RealReductive.InducedCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.CartanWeylIntegral
import Langlands.Representation.RealReductive.HasTraceUniqueProof
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.ZeroGroupTestFunction
import Langlands.Analysis.Local.QuotientMeasureExistence
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# The four parts imply the characters of induced representations on Cartan subgroups

This module proves `InducedCartanCharacterReductionStatement R` for every real reductive group
`R` (`inducedCartanCharacterReduction`). The nonvanishing of normalized induced representations,
the induced character formula in distribution form, the finiteness of the `MA`-classes in a
regular `⁰G`-class and the invariance of the inducing character term together imply
`InducedCartanCharacterStatement R`. The main steps are:

* `ParabolicPair.inducedCharacter_eq`, `ParabolicPair.inducedCharacter_eq_zero` and
  `ParabolicPair.inducedCharacter_conj`: when the terms are invariant under conjugation by `MA`,
  the induced class function `Θ_ind` has the value given by any set of representatives, vanishes
  at the regular points with no conjugate in `MA`, and is invariant under conjugation by `⁰G`;
* `continuous_splitCharacter_of_nontrivial`: a character `χ` of `A_G` by whose inverse `A_G` acts
  on a nonzero Hilbert representation is continuous;
* `ae_eq_of_hasTraceOn`: for continuous `χ`, two functions on `⁰G` with the same traces at all
  test functions agree almost everywhere;
* `ae_cartanSubgroup_of_ae_eq`: almost-everywhere equality on `⁰G` of a function continuous on
  the regular set and a class function passes to almost every regular point of a θ-stable
  Cartan subgroup.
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

/-! ## Sets of representatives of the `MA`-classes -/

/-- A set of representatives for `h` is one for every `⁰G`-conjugate `y h y⁻¹`. -/
theorem IsLeviClassRepresentatives.conj {h : R.zeroGroup} {s : Finset P.leviSubgroup}
    (hs : P.IsLeviClassRepresentatives h s) (y : R.zeroGroup) :
    P.IsLeviClassRepresentatives (y * h * y⁻¹) s := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨fun x hx => ?_, fun g hg => ?_⟩
  · obtain ⟨g, hg⟩ := h1 x hx
    refine ⟨g * y⁻¹, ?_⟩
    rw [hg]
    congr 1
    group
  · have he : g * (y * h * y⁻¹) * g⁻¹ = (g * y) * h * (g * y)⁻¹ := by group
    rw [he] at hg ⊢
    exact h2 (g * y) hg

theorem isLeviClassRepresentatives_conj_iff {h : R.zeroGroup} {s : Finset P.leviSubgroup}
    (y : R.zeroGroup) :
    P.IsLeviClassRepresentatives (y * h * y⁻¹) s ↔ P.IsLeviClassRepresentatives h s := by
  refine ⟨fun hs => ?_, fun hs => hs.conj P y⟩
  have he : y⁻¹ * (y * h * y⁻¹) * y⁻¹⁻¹ = h := by group
  simpa only [he] using hs.conj P y⁻¹

/-- If every `⁰G`-conjugate of `h` that lies in `MA` is `MA`-conjugate to exactly one element of
`t` and `p` singles out that element, the sum over `t` of `F` on the elements satisfying `p` is
the value of `F` there. -/
private theorem sum_ite_eq_of_existsUnique {α : Type*} (t : Finset α) (p : α → Prop)
    [DecidablePred p] (F : α → ℂ) (a : α) (ha : a ∈ t ∧ p a)
    (huniq : ∀ b, b ∈ t ∧ p b → b = a) :
    ∑ b ∈ t, (if p b then F b else 0) = F a := by
  rw [Finset.sum_eq_single_of_mem a ha.1 fun b hb hne => ite_eq_right fun hp => hne (huniq b ⟨hb, hp⟩),
    ite_eq_left ha.2]

/-- **Two sets of representatives give the same sum** of a function invariant under
conjugation by `MA`. -/
theorem sum_eq_of_isLeviClassRepresentatives {h : R.zeroGroup} {s s' : Finset P.leviSubgroup}
    (hs : P.IsLeviClassRepresentatives h s) (hs' : P.IsLeviClassRepresentatives h s')
    (F : P.leviSubgroup → ℂ) (hF : ∀ x m : P.leviSubgroup, F (m * x * m⁻¹) = F x) :
    ∑ x ∈ s, F x = ∑ x ∈ s', F x := by
  classical
  -- `r x x'`: `x'` is `MA`-conjugate to `x`
  let r : P.leviSubgroup → P.leviSubgroup → Prop := fun x x' =>
    ∃ m : P.leviSubgroup, (x' : G) = (m : G) * (x : G) * (m : G)⁻¹
  have hr : ∀ x ∈ s, ∃! x' : P.leviSubgroup, x' ∈ s' ∧ r x x' := by
    intro x hx
    obtain ⟨y, hy⟩ := hs.1 x hx
    have hmem : ((y * h * y⁻¹ : R.zeroGroup) : G) ∈ P.leviSubgroup := hy ▸ x.2
    simpa only [r, ← hy] using hs'.2 y hmem
  have hr' : ∀ x' ∈ s', ∃! x : P.leviSubgroup, x ∈ s ∧ r x x' := by
    intro x' hx'
    obtain ⟨y, hy⟩ := hs'.1 x' hx'
    have hmem : ((y * h * y⁻¹ : R.zeroGroup) : G) ∈ P.leviSubgroup := hy ▸ x'.2
    obtain ⟨x, ⟨hx, m, hm⟩, huniq⟩ := hs.2 y hmem
    have hconv : ∀ z : P.leviSubgroup, r z x' ↔
        ∃ m : P.leviSubgroup, (z : G) = (m : G) * ((y * h * y⁻¹ : R.zeroGroup) : G) * (m : G)⁻¹ := by
      intro z
      rw [← hy]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨m⁻¹, ?_⟩
        rw [hm]
        simp only [Subgroup.coe_inv, inv_inv]
        group
      · rintro ⟨m, hm⟩
        refine ⟨m⁻¹, ?_⟩
        rw [hm]
        simp only [Subgroup.coe_inv, inv_inv]
        group
    refine ⟨x, ⟨hx, (hconv x).mpr ⟨m, hm⟩⟩, fun z hz => huniq z ⟨hz.1, (hconv z).mp hz.2⟩⟩
  have hF' : ∀ x x', r x x' → F x' = F x := by
    rintro x x' ⟨m, hm⟩
    have : x' = m * x * m⁻¹ := Subtype.ext (by simpa using hm)
    rw [this, hF]
  calc
    ∑ x ∈ s, F x = ∑ x ∈ s, ∑ x' ∈ s', (if r x x' then F x' else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      obtain ⟨x', ⟨hx', hrx⟩, huniq⟩ := hr x hx
      rw [sum_ite_eq_of_existsUnique s' (r x) F x' ⟨hx', hrx⟩ huniq, hF' x x' hrx]
    _ = ∑ x' ∈ s', ∑ x ∈ s, (if r x x' then F x' else 0) := Finset.sum_comm
    _ = ∑ x' ∈ s', F x' := by
      refine Finset.sum_congr rfl fun x' hx' => ?_
      obtain ⟨x, ⟨hx, hrx⟩, huniq⟩ := hr' x' hx'
      rw [sum_ite_eq_of_existsUnique s (fun z => r z x') (fun _ => F x') x ⟨hx, hrx⟩ huniq]

/-- A regular `g` none of whose conjugates lies in `MA` has the empty set as its only set of
representatives. -/
theorem eq_empty_of_isLeviClassRepresentatives {h : R.zeroGroup} {s : Finset P.leviSubgroup}
    (hs : P.IsLeviClassRepresentatives h s)
    (hnot : ∀ x : G, x * (h : G) * x⁻¹ ∉ P.leviSubgroup) : s = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨y, hy⟩ := hs.1 x hx
  apply hnot (y : G)
  have := x.2
  rw [hy] at this
  simpa using this

/-! ## The induced class function -/

variable (Θδ : P.zeroLevi.zeroGroup → ℂ) (ν : P.ComplexDual)

/-- The value of `Θ_ind` at a regular `g` with a set of representatives `s`, when the terms are
invariant under conjugation by `MA`. -/
theorem inducedCharacter_eq
    (hF : ∀ x m : P.leviSubgroup,
      P.inducingCharacterTerm Θδ ν (m * x * m⁻¹) = P.inducingCharacterTerm Θδ ν x)
    {g : R.zeroGroup} (hg : R.IsRegular (g : G)) {s : Finset P.leviSubgroup}
    (hs : P.IsLeviClassRepresentatives g s) :
    P.inducedCharacter Θδ ν g =
      ((Real.sqrt |R.weylDiscriminant (g : G)| : ℂ))⁻¹ *
        ∑ x ∈ s, P.inducingCharacterTerm Θδ ν x := by
  have h : R.IsRegular (g : G) ∧ ∃ s : Finset P.leviSubgroup, P.IsLeviClassRepresentatives g s :=
    ⟨hg, s, hs⟩
  unfold inducedCharacter
  rw [dite_eq_left h]
  congr 1
  exact P.sum_eq_of_isLeviClassRepresentatives h.2.choose_spec hs _ hF

/-- `Θ_ind` vanishes at a regular `g` none of whose conjugates lies in `MA`. -/
theorem inducedCharacter_eq_zero {g : R.zeroGroup}
    (hnot : ∀ x : G, x * (g : G) * x⁻¹ ∉ P.leviSubgroup) :
    P.inducedCharacter Θδ ν g = 0 := by
  unfold inducedCharacter
  split_ifs with h
  · rw [P.eq_empty_of_isLeviClassRepresentatives h.2.choose_spec hnot, Finset.sum_empty, mul_zero]
  · rfl

/-- **`Θ_ind` is invariant under conjugation by `⁰G`** when the terms are invariant under
conjugation by `MA`. -/
theorem inducedCharacter_conj (hR : R.IsConnectedRealPoints)
    (hF : ∀ x m : P.leviSubgroup,
      P.inducingCharacterTerm Θδ ν (m * x * m⁻¹) = P.inducingCharacterTerm Θδ ν x)
    (g y : R.zeroGroup) :
    P.inducedCharacter Θδ ν (y * g * y⁻¹) = P.inducedCharacter Θδ ν g := by
  have hD : R.weylDiscriminant ((y * g * y⁻¹ : R.zeroGroup) : G) = R.weylDiscriminant (g : G) := by
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using R.weylDiscriminant_conj hR (y : G) (g : G)
  have hreg : R.IsRegular ((y * g * y⁻¹ : R.zeroGroup) : G) ↔ R.IsRegular (g : G) := by
    simp only [RealReductiveGroup.IsRegular, hD]
  by_cases h : R.IsRegular (g : G) ∧ ∃ s : Finset P.leviSubgroup, P.IsLeviClassRepresentatives g s
  · obtain ⟨hg, s, hs⟩ := h
    rw [P.inducedCharacter_eq Θδ ν hF hg hs, P.inducedCharacter_eq Θδ ν hF (hreg.mpr hg) (hs.conj P y),
      hD]
  · have h' : ¬ (R.IsRegular ((y * g * y⁻¹ : R.zeroGroup) : G) ∧
        ∃ s : Finset P.leviSubgroup, P.IsLeviClassRepresentatives (y * g * y⁻¹) s) := by
      simpa only [hreg, P.isLeviClassRepresentatives_conj_iff] using h
    unfold inducedCharacter
    rw [dite_eq_right h, dite_eq_right h']

end ParabolicPair

/-! ## Continuity of the character of `A_G` -/

/-- If `A_G` acts by the inverse of `χ` on a nonzero Hilbert representation, `χ` is
continuous. -/
theorem continuous_splitCharacter_of_nontrivial {R : RealReductiveGroup 𝔸 G}
    {π : HilbertRepresentation.{v, w} G} [Nontrivial π.Space] (χ : R.splitComponent →* ℂˣ)
    (hχ : ∀ (a : R.splitComponent) (x : π.Space), π.action (a : G) x = (↑((χ a)⁻¹) : ℂ) • x) :
    Continuous fun a : R.splitComponent => (χ a : ℂ) := by
  obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
  have hc : Continuous fun a : R.splitComponent => π.action (a : G) x :=
    π.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hc' : Continuous fun a : R.splitComponent => (↑((χ a)⁻¹) : ℂ) := by
    have hi : Continuous fun a : R.splitComponent => inner ℂ x (π.action (a : G) x) :=
      continuous_const.inner hc
    have hxx : (inner ℂ x x : ℂ) ≠ 0 := inner_self_ne_zero.mpr hx
    have he : (fun a : R.splitComponent => (↑((χ a)⁻¹) : ℂ)) =
        fun a : R.splitComponent => inner ℂ x (π.action (a : G) x) / inner ℂ x x := by
      funext a
      rw [hχ, inner_smul_right, mul_div_assoc, div_self hxx, mul_one]
    rw [he]
    exact hi.div_const _
  have he : (fun a : R.splitComponent => (χ a : ℂ)) = fun a => ((↑((χ a)⁻¹) : ℂ))⁻¹ := by
    funext a
    rw [Units.val_inv_eq_inv_val, inv_inv]
  rw [he]
  exact hc'.inv₀ fun a => Units.ne_zero _

/-! ## Almost everywhere equality on `⁰G` -/

section AEEq

open scoped ContDiff Manifold

variable {R : RealReductiveGroup 𝔸 G}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- A real function on `⁰G`, smooth for the exponential charts of `R.zeroReductive hR` and
compactly supported, lies in `TestFunction (R.zeroReductive hR) 1` as a complex function. -/
theorem ofReal_mem_testFunction_zeroReductive (hR : R.IsInnerType) {b : R.zeroGroup → ℝ}
    (hb : letI := (R.zeroReductive hR).expChartedSpace
      ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℝ) ∞ b)
    (hbc : HasCompactSupport b) :
    (fun g => (b g : ℂ)) ∈ TestFunction (R.zeroReductive hR) 1 := by
  let := (R.zeroReductive hR).expChartedSpace
  refine ⟨Complex.ofRealCLM.contDiff.contMDiff.comp hb,
    (hbc.comp_left Complex.ofReal_zero).comp_homeomorph (R.zeroGroupHomeomorph hR), ?_⟩
  intro a g
  have ha : a = 1 := by
    have hb : (a : R.zeroGroup) ∈ (⊥ : Subgroup R.zeroGroup) := by
      rw [← R.zeroReductive_splitComponent hR]; exact a.2
    exact Subtype.ext (Subgroup.mem_bot.mp hb)
  subst ha
  simp

/-- A function `Ψ` on `⁰G` with `f Ψ` integrable for every test function `f ∈ C_c^∞(G, χ)` is
locally integrable, for a continuous `χ`: a smooth bump function at a point extends to a test
function. -/
theorem locallyIntegrable_of_integrable_testFunction (hR : R.IsInnerType)
    (χ : R.splitComponent →* ℂˣ) (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    (μ : Measure R.zeroGroup) {Ψ : R.zeroGroup → ℂ}
    (hΨ : ∀ f ∈ TestFunction R χ, Integrable (fun g : R.zeroGroup => f (g : G) * Ψ g) μ) :
    LocallyIntegrable Ψ μ := by
  let := (R.zeroReductive hR).expChartedSpace
  have : IsManifold 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) ∞ R.zeroGroup :=
    (R.zeroReductive hR).isManifold ∞
  have : T2Space G := R.t2Space
  intro x
  obtain ⟨b, -⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra)) x).ex_mem
  have hφ := ofReal_mem_testFunction_zeroReductive hR b.contMDiff b.hasCompactSupport
  have hint := hΨ _ (R.extendTestFunction_mem_testFunction hR χ hχ hφ)
  have hres : ∀ g : R.zeroGroup,
      R.extendTestFunction hR χ (fun g => (b g : ℂ)) (g : G) = (b g : ℂ) :=
    fun g => congrFun (R.extendTestFunction_restrict hR χ _) g
  simp only [hres] at hint
  obtain ⟨U, hU1, hUo, hxU⟩ := eventually_nhds_iff.mp b.eventuallyEq_one
  refine ⟨U, hUo.mem_nhds hxU, ?_⟩
  refine (hint.integrableOn (s := U)).congr_fun (fun y hy => ?_) hUo.measurableSet
  simp [hU1 y hy]

/-- **Two functions with the same traces are equal almost everywhere.** Let `χ` be continuous
and `Θ`, `Θ'` functions on `⁰G` such that for every test function `f ∈ C_c^∞(G, χ)` the
products `f Θ`, `f Θ'` are integrable and `π` has the traces `∫ f Θ` and `∫ f Θ'` at `f`. Then
`Θ = Θ'` almost everywhere: smooth compactly supported functions on the manifold `⁰G` extend to
test functions (`extendTestFunction_mem_testFunction`), the two traces agree
(`hasTraceUnique`), and such functions separate locally integrable functions
(`ae_eq_of_integral_contMDiff_smul_eq`). -/
theorem ae_eq_of_hasTraceOn (hR : R.IsInnerType) (π : HilbertRepresentation.{v, w} G)
    (χ : R.splitComponent →* ℂˣ) (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    (μ : Measure R.zeroGroup) {Θ Θ' : R.zeroGroup → ℂ}
    (hΘ : ∀ f ∈ TestFunction R χ, Integrable (fun g : R.zeroGroup => f (g : G) * Θ g) μ ∧
      HasTraceOn π.action R.zeroGroup μ f (∫ g : R.zeroGroup, f (g : G) * Θ g ∂μ))
    (hΘ' : ∀ f ∈ TestFunction R χ, Integrable (fun g : R.zeroGroup => f (g : G) * Θ' g) μ ∧
      HasTraceOn π.action R.zeroGroup μ f (∫ g : R.zeroGroup, f (g : G) * Θ' g ∂μ)) :
    Θ =ᵐ[μ] Θ' := by
  let := (R.zeroReductive hR).expChartedSpace
  have : IsManifold 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) ∞ R.zeroGroup :=
    (R.zeroReductive hR).isManifold ∞
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hloc := locallyIntegrable_of_integrable_testFunction hR χ hχ μ fun f hf => (hΘ f hf).1
  have hloc' := locallyIntegrable_of_integrable_testFunction hR χ hχ μ fun f hf => (hΘ' f hf).1
  refine ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) hloc hloc'
    fun b hb hbc => ?_
  have hφ := ofReal_mem_testFunction_zeroReductive hR hb hbc
  have hF := R.extendTestFunction_mem_testFunction hR χ hχ hφ
  have he := hasTraceUnique 𝔸 G R π R.zeroGroup μ _ _ _ (hΘ _ hF).2 (hΘ' _ hF).2
  have hres : ∀ g : R.zeroGroup,
      R.extendTestFunction hR χ (fun g => (b g : ℂ)) (g : G) = (b g : ℂ) :=
    fun g => congrFun (R.extendTestFunction_restrict hR χ _) g
  simp only [hres] at he
  simpa only [Complex.real_smul] using he

end AEEq

/-! ## Passage to a Cartan subgroup -/

section Transfer

open Langlands.QuotientIntegration MeasureTheory.Measure
open scoped _root_.Topology ENNReal

/-- A compatible quotient measure on `H\Γ` is positive on nonempty open sets: it is invariant
under the transitive right translations, and countably many translates of an open set cover the
second countable quotient. -/
theorem measure_pos_of_isCompatible {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ] {H : Subgroup Γ}
    [MeasurableSpace H] [BorelSpace H] [MeasurableMul H] {μ : Measure Γ} {μH : Measure H}
    [IsMulRightInvariant μH] [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    [SecondCountableTopology (LeftQuotient H)] {ν : Measure (LeftQuotient H)}
    (hν : IsCompatible H μ μH ν) {W : Set (LeftQuotient H)} (hW : IsOpen W)
    (hne : W.Nonempty) : 0 < ν W := by
  rw [pos_iff_ne_zero]
  intro h0
  obtain ⟨q₀, hq₀⟩ := hne
  obtain ⟨x₀, rfl⟩ := Quotient.exists_rep q₀
  let U : Γ → Set (LeftQuotient H) := fun g => rightTranslate H g ⁻¹' W
  have hUo : ∀ g, IsOpen (U g) := fun g => hW.preimage (rightTranslate H g).continuous
  have hcover : (⋃ g, U g) = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨y, rfl⟩ := Quotient.exists_rep q
    refine Set.mem_iUnion.mpr ⟨y⁻¹ * x₀, ?_⟩
    change rightTranslate H (y⁻¹ * x₀) (Quotient.mk _ y) ∈ W
    rwa [rightTranslate_mk, mul_inv_cancel_left]
  obtain ⟨T, hT, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable U hUo
  have hnull : ∀ g, ν (U g) = 0 := fun g => by
    rw [(hν.right_invariant g).measure_preimage hW.measurableSet.nullMeasurableSet, h0]
  have huniv : ν Set.univ = 0 := by
    rw [← hcover, ← hTU]
    exact (measure_biUnion_null_iff hT).mpr fun g _ => hnull g
  exact hν.nonzero (Measure.measure_univ_eq_zero.mp huniv)

variable {R : RealReductiveGroup 𝔸 G}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- **From `⁰G` to a θ-stable Cartan subgroup.** Let `Θ` be continuous on the regular set of
`⁰G` and `Θ'` invariant under conjugation by `⁰G`, with `Θ = Θ'` almost everywhere on `⁰G`.
Then `Θ = Θ'` at almost every regular point of a θ-stable Cartan subgroup `H`. The conjugation
map `H\⁰G × H → ⁰G` carries `ν × |D| μ_H` to a multiple of Haar measure on the regular
conjugates of `H` (`map_cartanConjOrbit_eq_smul`), so the orbit of almost every regular `h ∈ H`
meets the null set `{Θ ≠ Θ'}` in a null set. If `Θ(h) ≠ Θ'(h)`, continuity of `Θ` and
invariance of `Θ'` put the conjugates of `h` by a neighbourhood of `1` in that set, and their
image in `H\⁰G` has positive measure (`measure_pos_of_isCompatible`). -/
theorem ae_cartanSubgroup_of_ae_eq (hR : R.IsConnectedRealPoints)
    {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] {Θ Θ' : R.zeroGroup → ℂ}
    (hΘ : ContinuousOn Θ {g : R.zeroGroup | R.IsRegular (g : G)})
    (hΘ' : ∀ g y : R.zeroGroup, Θ' (y * g * y⁻¹) = Θ' g) (hae : Θ =ᵐ[μ] Θ') :
    ∀ᵐ h : R.cartanSubgroup 𝔥 ∂μH, R.IsRegular ((h : R.zeroGroup) : G) → Θ h = Θ' h := by
  classical
  let H := R.cartanSubgroup 𝔥
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  have : T2Space G := R.t2Space
  have := R.locallyCompactSpace_zeroGroup
  have := R.secondCountableTopology_zeroGroup
  have hHc : IsClosed (H : Set R.zeroGroup) := R.isClosed_cartanSubgroup 𝔥
  have : LocallyCompactSpace H := hHc.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : SecondCountableTopology (LeftQuotient H) :=
    Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  have : T2Space (LeftQuotient H) := leftQuotient_t2Space H hHc
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar hI μ
  have : IsMulRightInvariant μH := ⟨fun g => by
    have he : (fun x : H => x * g) = fun x => g * x := funext fun x =>
      Subtype.ext (R.commute_of_mem_cartanSubgroup hR h𝔥.1 x.2 g.2).eq
    rw [he]
    exact map_mul_left_eq_self μH g⟩
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hHc μ μH
  have : ν.Regular := hν.regular
  let ρ := R.cartanWeylDensity 𝔥
  let η := μH.withDensity ρ
  let ψ := R.cartanConjOrbit hR h𝔥.1
  have hψ : Measurable ψ := (R.continuous_cartanConjOrbit hR h𝔥.1).measurable
  have hD : Continuous fun s : H => |R.weylDiscriminant ((s : R.zeroGroup) : G)| := by
    have hden := R.isExpLieAlgebra_zeroGroupUnits.continuous_weylDenominator
      (R.isAbelianLieSubgroup_cartanRange hR h𝔥.1)
    have hcont := hden.abs.comp (R.cartanRangeEquiv 𝔥).continuous
    change Continuous (fun s : H => |R.isExpLieAlgebra_zeroGroupUnits.weylDenominator
      (R.cartanLieSubmoduleInZeroGroup 𝔥) (R.cartanRangeEquiv 𝔥 s)|) at hcont
    simpa only [R.weylDenominator_cartanRangeEquiv hR h𝔥.1] using hcont
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp hD.measurable
  have hmap := R.map_cartanConjOrbit_eq_smul hR h𝔥 μ μH ν hν
  -- the null set where the two functions differ
  let N := {g : R.zeroGroup | Θ g ≠ Θ' g}
  have hN : μ N = 0 := ae_iff.mp hae
  have hN'm : MeasurableSet (toMeasurable μ N) := measurableSet_toMeasurable μ N
  have hN' : μ (toMeasurable μ N) = 0 := by rw [measure_toMeasurable]; exact hN
  have hprod : (ν.prod η) (ψ ⁻¹' toMeasurable μ N) = 0 := by
    rw [← Measure.map_apply hψ hN'm, hmap, Measure.smul_apply, Measure.restrict_apply hN'm,
      smul_eq_mul, measure_mono_null Set.inter_subset_left hN', mul_zero]
  have hae2 : ∀ᵐ z ∂(ν.prod η), ψ z ∉ toMeasurable μ N := measure_eq_zero_iff_ae_notMem.mp hprod
  have hmeas : MeasurableSet {z : LeftQuotient H × H | ψ (z.1, z.2) ∉ toMeasurable μ N} :=
    (hψ hN'm).compl
  have hae3 : ∀ᵐ s ∂η, ∀ᵐ q ∂ν, ψ (q, s) ∉ toMeasurable μ N :=
    (Measure.ae_ae_comm hmeas).mp (Measure.ae_ae_of_ae_prod hae2)
  filter_upwards [(ae_withDensity_iff hρ).mp hae3] with s hs hreg
  have hρs : ρ s ≠ 0 := (ENNReal.ofReal_pos.mpr (abs_pos.mpr hreg)).ne'
  have hs' := hs hρs
  by_contra hne
  have hc1 : Continuous fun x : R.zeroGroup => x⁻¹ * (s : R.zeroGroup) * x :=
    (continuous_inv.mul continuous_const).mul continuous_id
  have hreg1 : ((1 : R.zeroGroup)⁻¹ * (s : R.zeroGroup) * 1) ∈
      {g : R.zeroGroup | R.IsRegular (g : G)} := by simpa using hreg
  have hcont : ContinuousAt (fun x : R.zeroGroup => Θ (x⁻¹ * (s : R.zeroGroup) * x)) 1 :=
    ContinuousAt.comp (f := fun x : R.zeroGroup => x⁻¹ * (s : R.zeroGroup) * x)
      (hΘ.continuousAt (R.isOpen_regularZeroGroup.mem_nhds hreg1)) hc1.continuousAt
  have hV : {x : R.zeroGroup | Θ (x⁻¹ * (s : R.zeroGroup) * x) ≠ Θ' s} ∈ 𝓝 (1 : R.zeroGroup) :=
    hcont.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds (by simpa using hne))
  obtain ⟨V, hVsub, hVo, h1V⟩ := mem_nhds_iff.mp hV
  have hWo : IsOpen (leftQuotientMap H '' V) :=
    (leftQuotient_isOpenQuotientMap H).isOpenMap V hVo
  have hpos := measure_pos_of_isCompatible hν hWo ⟨_, 1, h1V, rfl⟩
  refine hpos.ne' (measure_mono_null ?_ (ae_iff.mp hs'))
  rintro _ ⟨x, hx, rfl⟩
  simp only [Set.mem_ofPred_eq, not_not]
  apply subset_toMeasurable
  change Θ (R.cartanConjOrbit hR h𝔥.1 (Quotient.mk _ x, s)) ≠
    Θ' (R.cartanConjOrbit hR h𝔥.1 (Quotient.mk _ x, s))
  rw [R.cartanConjOrbit_mk hR h𝔥.1]
  have h' := hΘ' (s : R.zeroGroup) x⁻¹
  rw [inv_inv] at h'
  rw [h']
  exact hVsub hx

end Transfer

/-! ## The reduction -/

/-- **The four parts imply `InducedCartanCharacterStatement`.** The first part makes `χ`
continuous, the second and `ae_eq_of_hasTraceOn` give `Θ = Θ_ind` almost everywhere on `⁰G`,
which yields (a) by `ParabolicPair.inducedCharacter_eq_zero`; `ae_cartanSubgroup_of_ae_eq`, with
the invariance of `Θ_ind` from the fourth part, gives `Θ = Θ_ind` at almost every regular point
of a θ-stable Cartan subgroup, and (b) follows from the third part and
`ParabolicPair.inducedCharacter_eq`. -/
theorem inducedCartanCharacterReduction (R : RealReductiveGroup 𝔸 G) :
    InducedCartanCharacterReductionStatement.{u, v, w} R := by
  intro P0 P1 P2a P2b hR P δ ν hδ μM hμM χM Θδ hΘδ χ hχ μ hμ Θ hΘ
  have := hμ
  have hI : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hR
  -- `χ` is continuous
  have hδirr : δ.IsIrreducible := by
    rcases hδ.2 with h | h
    · exact h.1
    · exact h.1.1
  have : Nontrivial δ.Space := hδirr.1
  have := P0 hR P δ ν inferInstance
  have hχc := continuous_splitCharacter_of_nontrivial χ hχ
  -- the terms are invariant under conjugation by `MA`
  have hF : ∀ x m : P.leviSubgroup,
      P.inducingCharacterTerm Θδ ν (m * x * m⁻¹) = P.inducingCharacterTerm Θδ ν x :=
    fun x m => P2b hR P δ μM hμM χM Θδ hΘδ ν x m
  -- `Θ = Θ_ind` almost everywhere on `⁰G`
  have hae : Θ =ᵐ[μ] P.inducedCharacter Θδ ν :=
    ae_eq_of_hasTraceOn hI (P.normalizedInduction δ ν) χ hχc μ
      (fun f hf => ⟨hΘ.2.1 f hf, hΘ.2.2 f hf⟩)
      (P1 hR P δ ν hδ μM hμM χM Θδ hΘδ χ hχ μ hμ)
  refine ⟨?_, fun 𝔥 h𝔥 _ μH hμH => ?_⟩
  · filter_upwards [hae] with g hg _ hnot
    rw [hg]
    exact P.inducedCharacter_eq_zero Θδ ν hnot
  · have := hμH
    have hcart := ae_cartanSubgroup_of_ae_eq hR h𝔥 μ μH hΘ.1
      (fun g y => P.inducedCharacter_conj Θδ ν hR hF g y) hae
    filter_upwards [hcart] with h hh hreg
    refine ⟨P2a hR P h hreg, fun s hs => ?_⟩
    have hD : (Real.sqrt |R.weylDiscriminant ((h : R.zeroGroup) : G)| : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hreg))
    rw [hh hreg, P.inducedCharacter_eq Θδ ν hF hreg hs, ← mul_assoc, mul_inv_cancel₀ hD, one_mul]

end Langlands.RealReductive
