import Langlands.Shimura.Unitary.KottwitzSplitChartHeckeIdentification
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularParts
import Langlands.BaseChange.FundamentalLemmaTwistedMatching
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar
import Langlands.Shimura.Unitary.KottwitzSplitChartPoints

/-!
# Kottwitz's matching at the regular semisimple elements of the split charts

Let `c` be an unramified chart above a prime `p` at which every place of `E` splits in `K`,
`D` a local test datum and `B` a spherical base change datum for `D`. This module proves Parts 5
and 6 of Kottwitz's matching (Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties*, Invent. Math. 108 (1992), §5, pp. 662–663) at the regular
semisimple elements of the base group, from the base change fundamental lemma for `GL_n`
(`fundamentalLemma`):

* `splitChartRegularOrbitalIdentity`: the orbital integral of `f_j` at an element stably
  conjugate to a regular semisimple `γ` equals the twisted orbital integral of `φ_j` at an
  element whose norm is stably conjugate to `γ`, for norm associated centralizer measures;
* `splitChartRegularOrbitalVanishing`: if such a `γ` is not a norm, the orbital integrals of
  `f_j` at the elements stably conjugate to `γ` vanish.

With Parts 1–4 at the split charts (modules `KottwitzSplitChartPoints`,
`KottwitzSplitChartNormFibre`, `KottwitzSplitChartCentralizer`, `KottwitzSplitChartTangentHaar`)
this gives `splitChartRegularStableOrbitalMatching`, and
`splitChartStableOrbitalMatching_of_passage` derives the matching at all elements from the
passage statement `SplitChartSingularPassageStatement`.

The proof writes the base group in the coordinates `Π_{w upper} GL_{r+1}(K_w) × GL_1(ℚ_p)` and
the extension group in the coordinates `Π_{w upper} GL_{r+1}(K_w ⊗ L) × GL_1(L)`, where `f_j`
and `φ_j` are products (modules `KottwitzSplitChartHeckeIdentification`,
`KottwitzSplitChartTestFunctions`), and applies the fundamental lemma factor by factor.
-/

noncomputable section

open NumberField IsDedekindDomain Topology MeasureTheory
open scoped TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w uU uF v'

namespace Langlands.TraceFormula

open Langlands.QuotientIntegration

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

section FintypePi

/-- Twisted matching is preserved by finite products indexed by any nonempty finite type: the
version of `TwistedMatchingVia.pi` for an arbitrary index type. -/
theorem TwistedMatchingVia.fintype_pi {ι : Type*} [Fintype ι] [Nonempty ι]
    {G : ι → Type v} {G' : ι → Type v'} [∀ i, Group (G i)] [∀ i, Group (G' i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, TopologicalSpace (G' i)]
    [∀ i, IsTopologicalGroup (G i)] [∀ i, IsTopologicalGroup (G' i)]
    [∀ i, T2Space (G i)] [∀ i, T2Space (G' i)]
    [∀ i, LocallyCompactSpace (G i)] [∀ i, LocallyCompactSpace (G' i)]
    [∀ i, SecondCountableTopology (G i)] [∀ i, SecondCountableTopology (G' i)]
    [∀ i, MeasurableSpace (G i)] [∀ i, MeasurableSpace (G' i)]
    [∀ i, BorelSpace (G i)] [∀ i, BorelSpace (G' i)]
    (θ : ∀ i, G i →* G i) (θ' : ∀ i, G' i →* G' i) (δ : ∀ i, G i) (δ' : ∀ i, G' i)
    (Ψ : ∀ i, twistedCentralizer (θ i) (δ i) ≃ₜ* twistedCentralizer (θ' i) (δ' i))
    (μ : ∀ i, Measure (G i)) (μ' : ∀ i, Measure (G' i))
    [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    [∀ i, (μ' i).IsHaarMeasure] [∀ i, (μ' i).IsMulRightInvariant]
    (f : ∀ i, G i → ℂ) (f' : ∀ i, G' i → ℂ)
    (hc : ∀ i, Continuous (θ i)) (hc' : ∀ i, Continuous (θ' i))
    (hcomm : ∀ i, ∀ x y : twistedCentralizer (θ i) (δ i), x * y = y * x)
    (h : ∀ i, TwistedMatchingVia (θ i) (θ' i) (δ i) (δ' i) (Ψ i) (μ i) (μ' i) (f i) (f' i)) :
    ∃ Ψ' : twistedCentralizer (piTwist θ) δ ≃ₜ* twistedCentralizer (piTwist θ') δ',
      (∀ c i, (Ψ' c : ∀ i, G' i) i = (Ψ i (piCentralizerEval θ δ c i) : G' i)) ∧
      TwistedMatchingVia (piTwist θ) (piTwist θ') δ δ' Ψ' (Measure.pi μ) (Measure.pi μ')
        (fun x => ∏ i, f i (x i)) (fun x => ∏ i, f' i (x i)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 1 :=
    ⟨Fintype.card ι - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let e : Fin (m + 1) ≃ ι := (Fintype.equivFinOfCardEq hm).symm
  obtain ⟨Ψ₀, hΨ₀, h₀⟩ := TwistedMatchingVia.pi m (G := fun k => G (e k))
    (G' := fun k => G' (e k)) (fun k => θ (e k)) (fun k => θ' (e k)) (fun k => δ (e k))
    (fun k => δ' (e k)) (fun k => Ψ (e k)) (fun k => μ (e k)) (fun k => μ' (e k))
    (fun k => f (e k)) (fun k => f' (e k)) (fun k => hc (e k)) (fun k => hc' (e k))
    (fun k => hcomm (e k)) (fun k => h (e k))
  let ψ : (∀ i, G i) ≃ₜ* (∀ k, G (e k)) :=
    { toMulEquiv :=
        { (Homeomorph.piCongrLeft (Y := G) e).symm.toEquiv with map_mul' := fun _ _ => rfl }
      continuous_toFun := (Homeomorph.piCongrLeft (Y := G) e).symm.continuous
      continuous_invFun := (Homeomorph.piCongrLeft (Y := G) e).continuous }
  let ψ' : (∀ i, G' i) ≃ₜ* (∀ k, G' (e k)) :=
    { toMulEquiv :=
        { (Homeomorph.piCongrLeft (Y := G') e).symm.toEquiv with map_mul' := fun _ _ => rfl }
      continuous_toFun := (Homeomorph.piCongrLeft (Y := G') e).symm.continuous
      continuous_invFun := (Homeomorph.piCongrLeft (Y := G') e).continuous }
  have hψ : ∀ x, ψ (piTwist θ x) = piTwist (fun k => θ (e k)) (ψ x) := fun _ => rfl
  have hψ' : ∀ x, ψ' (piTwist θ' x) = piTwist (fun k => θ' (e k)) (ψ' x) := fun _ => rfl
  have hμ : Measure.map ψ (Measure.pi μ) = Measure.pi fun k => μ (e k) :=
    (measurePreserving_piCongrLeft μ e).symm.map_eq
  have hμ' : Measure.map ψ' (Measure.pi μ') = Measure.pi fun k => μ' (e k) :=
    (measurePreserving_piCongrLeft μ' e).symm.map_eq
  rw [← hμ, ← hμ'] at h₀
  have h₁ := TwistedMatchingVia.of_equiv (ψ := ψ) (ψ' := ψ') (θ := piTwist θ) (θ' := piTwist θ')
    (hψ := hψ) (hψ' := hψ') (δ := δ) (δ' := δ') h₀
  refine ⟨pullbackTwistedCentralizerEquiv ψ ψ' (piTwist θ) (piTwist θ')
    (piTwist fun k => θ (e k)) (piTwist fun k => θ' (e k)) hψ hψ' δ δ' Ψ₀, fun c i => ?_, ?_⟩
  · obtain ⟨k, rfl⟩ := e.surjective i
    have h2 := congrFun (pullbackTwistedCentralizerEquiv_apply ψ ψ' (piTwist θ) (piTwist θ')
      (piTwist fun k => θ (e k)) (piTwist fun k => θ' (e k)) hψ hψ' δ δ' Ψ₀ c) k
    exact h2.trans (hΨ₀ _ k)
  · refine h₁.congr (fun _ => rfl) (fun x => ?_) (fun x => ?_)
    · exact e.prod_comp fun i => f i (x i)
    · exact e.prod_comp fun i => f' i (x i)

end FintypePi

section ProdMap

variable {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂] [Group G₁'] [Group G₂']
  [TopologicalSpace G₁] [TopologicalSpace G₂] [TopologicalSpace G₁'] [TopologicalSpace G₂']
  [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] [IsTopologicalGroup G₁']
  [IsTopologicalGroup G₂']
  [T2Space G₁] [T2Space G₂] [T2Space G₁'] [T2Space G₂']
  [LocallyCompactSpace G₁] [LocallyCompactSpace G₂] [LocallyCompactSpace G₁']
  [LocallyCompactSpace G₂']
  [SecondCountableTopology G₁] [SecondCountableTopology G₂] [SecondCountableTopology G₁']
  [SecondCountableTopology G₂']
  [MeasurableSpace G₁] [MeasurableSpace G₂] [MeasurableSpace G₁'] [MeasurableSpace G₂']
  [BorelSpace G₁] [BorelSpace G₂] [BorelSpace G₁'] [BorelSpace G₂']

/-- Twisted matching is preserved by binary products of groups with the product twists, through
an isomorphism of the twisted centralizers acting by the two factor isomorphisms on the
components. -/
theorem TwistedMatchingVia.prodMap {θ₁ : G₁ →* G₁} {θ₂ : G₂ →* G₂} {θ₁' : G₁' →* G₁'}
    {θ₂' : G₂' →* G₂'} {δ₁ : G₁} {δ₂ : G₂} {δ₁' : G₁'} {δ₂' : G₂'}
    {Ψ₁ : twistedCentralizer θ₁ δ₁ ≃ₜ* twistedCentralizer θ₁' δ₁'}
    {Ψ₂ : twistedCentralizer θ₂ δ₂ ≃ₜ* twistedCentralizer θ₂' δ₂'}
    (hc₁ : Continuous θ₁) (hc₂ : Continuous θ₂) (hc₁' : Continuous θ₁')
    (hc₂' : Continuous θ₂')
    {μ₁ : Measure G₁} {μ₂ : Measure G₂} {μ₁' : Measure G₁'} {μ₂' : Measure G₂'}
    [μ₁.IsHaarMeasure] [μ₁.IsMulRightInvariant] [μ₂.IsHaarMeasure] [μ₂.IsMulRightInvariant]
    [μ₁'.IsHaarMeasure] [μ₁'.IsMulRightInvariant] [μ₂'.IsHaarMeasure] [μ₂'.IsMulRightInvariant]
    {f₁ : G₁ → ℂ} {f₂ : G₂ → ℂ} {f₁' : G₁' → ℂ} {f₂' : G₂' → ℂ}
    (h₁ : TwistedMatchingVia θ₁ θ₁' δ₁ δ₁' Ψ₁ μ₁ μ₁' f₁ f₁')
    (h₂ : TwistedMatchingVia θ₂ θ₂' δ₂ δ₂' Ψ₂ μ₂ μ₂' f₂ f₂')
    (hcomm₁ : ∀ x y : twistedCentralizer θ₁ δ₁, x * y = y * x)
    (hcomm₂ : ∀ x y : twistedCentralizer θ₂ δ₂, x * y = y * x) :
    ∃ Ψ : twistedCentralizer (θ₁.prodMap θ₂) (δ₁, δ₂) ≃ₜ*
        twistedCentralizer (θ₁'.prodMap θ₂') (δ₁', δ₂'),
      (∀ (c : twistedCentralizer (θ₁.prodMap θ₂) (δ₁, δ₂))
        (h₁ : (c : G₁ × G₂).1 ∈ twistedCentralizer θ₁ δ₁)
        (h₂ : (c : G₁ × G₂).2 ∈ twistedCentralizer θ₂ δ₂),
        (Ψ c : G₁' × G₂') = ((Ψ₁ ⟨_, h₁⟩ : G₁'), (Ψ₂ ⟨_, h₂⟩ : G₂'))) ∧
      TwistedMatchingVia (θ₁.prodMap θ₂) (θ₁'.prodMap θ₂') (δ₁, δ₂) (δ₁', δ₂') Ψ
        (μ₁.prod μ₂) (μ₁'.prod μ₂') (fun x => f₁ x.1 * f₂ x.2) (fun x => f₁' x.1 * f₂' x.2) := by
  have hc : Continuous (θ₁.prodMap θ₂) := (hc₁.comp continuous_fst).prodMk (hc₂.comp continuous_snd)
  have hc' : Continuous (θ₁'.prodMap θ₂') :=
    (hc₁'.comp continuous_fst).prodMk (hc₂'.comp continuous_snd)
  have h := TwistedMatchingVia.prod (D := ContinuousMulEquiv.refl (G₁ × G₂))
    (D' := ContinuousMulEquiv.refl (G₁' × G₂')) (θ := θ₁.prodMap θ₂) (θ' := θ₁'.prodMap θ₂')
    (hθ := fun _ => rfl) (hθ' := fun _ => rfl) (δ := (δ₁, δ₂)) (δ' := (δ₁', δ₂'))
    (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂) hc₁ hc₂ hc hc₁' hc₂' hc' h₁ h₂ hcomm₁ hcomm₂
  have hm : Measure.map (ContinuousMulEquiv.refl (G₁ × G₂)) (μ₁.prod μ₂) = μ₁.prod μ₂ :=
    Measure.map_id
  have hm' : Measure.map (ContinuousMulEquiv.refl (G₁' × G₂')) (μ₁'.prod μ₂') = μ₁'.prod μ₂' :=
    Measure.map_id
  rw [hm, hm'] at h
  refine ⟨_, fun c h₁ h₂ => ?_, h.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨h₁', h₂', hv⟩ := productTwistedCentralizerEquiv_apply
    (ContinuousMulEquiv.refl (G₁ × G₂)) (ContinuousMulEquiv.refl (G₁' × G₂')) θ₁ θ₂
    (θ₁.prodMap θ₂) θ₁' θ₂' (θ₁'.prodMap θ₂') (fun _ => rfl) (fun _ => rfl) (δ₁, δ₂)
    (δ₁', δ₂') Ψ₁ Ψ₂ c
  exact hv

end ProdMap

section SelfMatching

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A continuous compactly supported function matches itself through the identity of the
twisted centralizer, when the twisted orbit map is a closed embedding. -/
theorem TwistedMatchingVia.self {θ : G →* G} (hθ : Continuous θ) {δ : G}
    (he : IsClosedEmbedding (twistedOrbitFunction θ δ id)) (μ : Measure G) {f : G → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    TwistedMatchingVia θ θ δ δ (ContinuousMulEquiv.refl _) μ μ f f := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  have hm : μC' = μC := by
    rw [← hmap]
    exact Measure.map_id
  subst hm
  have hC : IsClosed (twistedCentralizer θ δ : Set G) :=
    isClosed_eq ((continuous_inv.mul continuous_const).mul hθ) continuous_const
  have hνν : ν = ν' := IsCompatible.unique hC hν hν'
  subst hνν
  have : IsFiniteMeasureOnCompacts ν := by
    have := hν.regular
    infer_instance
  have hi := Langlands.BaseChange.integrable_twistedOrbitFunction_of_isClosedEmbedding θ δ he ν
    f hf hfc
  exact ⟨hi, hi, rfl⟩

/-- A continuous compactly supported function whose twisted orbital integrals at `δ` vanish
for all compatible quotient measures matches the zero function through the identity of the
twisted centralizer, when the twisted orbit map is a closed embedding. -/
theorem TwistedMatchingVia.zero_right {θ : G →* G} {δ : G}
    (he : IsClosedEmbedding (twistedOrbitFunction θ δ id)) (μ : Measure G) {f : G → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (hvan : ∀ (μC : Measure (twistedCentralizer θ δ)) [μC.IsHaarMeasure]
      [μC.IsMulRightInvariant] (ν : Measure (LeftQuotient (twistedCentralizer θ δ))),
      IsCompatible (twistedCentralizer θ δ) μ μC ν → twistedOrbitalIntegral θ δ ν f = 0) :
    TwistedMatchingVia θ θ δ δ (ContinuousMulEquiv.refl _) μ μ f 0 := by
  intro μC _ _ μC' _ ν ν' hν hν' hmap
  have : IsFiniteMeasureOnCompacts ν := by
    have := hν.regular
    infer_instance
  have h0 : twistedOrbitFunction θ δ (0 : G → ℂ) = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  refine ⟨Langlands.BaseChange.integrable_twistedOrbitFunction_of_isClosedEmbedding θ δ he ν
    f hf hfc, ?_, ?_⟩
  · rw [h0]
    exact integrable_zero _ _ _
  · rw [hvan μC ν hν]
    unfold twistedOrbitalIntegral
    rw [h0]
    simp

/-- A continuous compactly supported function matches, through the identity of the twisted
centralizer, itself when `P` holds and the zero function when `P` fails, provided its twisted
orbital integrals at `δ` vanish when `P` fails and the twisted orbit map is a closed
embedding. -/
theorem TwistedMatchingVia.ite {θ : G →* G} (hθ : Continuous θ) {δ : G}
    (he : IsClosedEmbedding (twistedOrbitFunction θ δ id)) (μ : Measure G) {f : G → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (P : Prop) [Decidable P]
    (hvan : ¬ P → ∀ (μC : Measure (twistedCentralizer θ δ)) [μC.IsHaarMeasure]
      [μC.IsMulRightInvariant] (ν : Measure (LeftQuotient (twistedCentralizer θ δ))),
      IsCompatible (twistedCentralizer θ δ) μ μC ν → twistedOrbitalIntegral θ δ ν f = 0) :
    TwistedMatchingVia θ θ δ δ (ContinuousMulEquiv.refl _) μ μ f (if P then f else 0) := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    exact TwistedMatchingVia.self hθ he μ hf hfc
  · simp only [hP, ↓reduceIte]
    exact TwistedMatchingVia.zero_right he μ hf hfc (hvan hP)

omit [T2Space G] [LocallyCompactSpace G] [BorelSpace G] [MeasurableSpace G] in
/-- The twisted orbital integral of the zero function vanishes. -/
theorem twistedOrbitalIntegral_zero_function (θ : G →* G) (δ : G)
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) :
    twistedOrbitalIntegral θ δ ν (0 : G → ℂ) = 0 := by
  have h0 : twistedOrbitFunction θ δ (0 : G → ℂ) = 0 := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rfl
  unfold twistedOrbitalIntegral
  rw [h0]
  simp

end SelfMatching

/-- The components of an element of the twisted centralizer of a product twist lie in the
twisted centralizers of the components. -/
theorem mem_twistedCentralizer_prodMap {G₁ G₂ : Type*} [Group G₁] [Group G₂] {θ₁ : G₁ →* G₁}
    {θ₂ : G₂ →* G₂} {δ g : G₁ × G₂} (h : g ∈ twistedCentralizer (θ₁.prodMap θ₂) δ) :
    g.1 ∈ twistedCentralizer θ₁ δ.1 ∧ g.2 ∈ twistedCentralizer θ₂ δ.2 := by
  have h' : g⁻¹ * δ * θ₁.prodMap θ₂ g = δ := h
  refine ⟨?_, ?_⟩
  · change g.1⁻¹ * δ.1 * θ₁ g.1 = δ.1
    simpa using congrArg Prod.fst h'
  · change g.2⁻¹ * δ.2 * θ₂ g.2 = δ.2
    simpa using congrArg Prod.snd h'

/-- A product of compactly supported functions of the coordinates of a finite product of
Hausdorff spaces has compact support. -/
theorem hasCompactSupport_prod_apply {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)] (f : ∀ i, X i → ℂ)
    (hf : ∀ i, HasCompactSupport (f i)) :
    HasCompactSupport (fun x : ∀ i, X i => ∏ i, f i (x i)) := by
  refine HasCompactSupport.intro (K := Set.univ.pi fun i => tsupport (f i))
    (isCompact_univ_pi fun i => hf i) fun x hx => ?_
  simp only [Set.mem_univ_pi, not_forall] at hx
  obtain ⟨i, hi⟩ := hx
  exact Finset.prod_eq_zero (Finset.mem_univ i) (image_eq_zero_of_notMem_tsupport hi)

end Langlands.TraceFormula

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.BaseChange Langlands.TraceFormula Langlands.Unramified Langlands.Correspondence
open Langlands.QuotientIntegration

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

section CanonicalMultiplier

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable (D : TestDatum.{u, v, w, uU} c θ nfun j)

include D in
/-- A local test datum forces positive rank. For `n = 0` the chart identifies `ℚ_p ⊗ A` with the
zero ring, so the hyperspecial level is the whole group, and the multiplier maps the group onto
`ℚ_p^×`, which is not compact. -/
theorem TestDatum.rank_pos : 0 < n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · exfalso
    subst hn
    have hsub : Subsingleton (BaseField p ⊗[ℚ] A) := by
      refine ⟨fun a b => (chartEquiv c.charts).injective ?_⟩
      funext w
      ext k l
      exact k.elim0
    have hlev : (c.level : Set (LocalPoints σ (rationalPrimePlace p))) = Set.univ := by
      refine Set.eq_univ_of_forall fun g => (c.mem_level g).mpr ⟨?_, ?_⟩
      · rw [mem_integralMatrices]
        exact fun w k => k.elim0
      · rw [mem_integralMatrices]
        exact fun w k => k.elim0
    have hsurj : Function.Surjective
        (AlgebraInvolution.Points.multiplier σ.rationalInvolution (BaseField p)) := by
      intro l
      have hmem : ((1, l) : (BaseField p ⊗[ℚ] A)ˣ × (BaseField p)ˣ) ∈
          (σ.rationalInvolution.baseChange (BaseField p)).similitudes := by
        rw [AlgebraInvolution.mem_similitudes_iff]
        exact Subsingleton.elim _ _
      exact ⟨⟨(1, l), hmem⟩, rfl⟩
    have hc : IsCompact (Set.univ : Set (LocalPoints σ (rationalPrimePlace p))) := by
      rw [← hlev]
      exact D.baseCompact
    have hcU : IsCompact (Set.univ : Set (BaseField p)ˣ) := by
      have := hc.image
        (AlgebraInvolution.Points.continuous_multiplier σ.rationalInvolution (BaseField p))
      rwa [Set.image_univ, hsurj.range_eq] at this
    have : CompactSpace (BaseField p)ˣ := ⟨hcU⟩
    have hK : IsCompact (Set.range (Units.val : (BaseField p)ˣ → BaseField p)) :=
      isCompact_range Units.continuous_val
    have hrange : Set.range (Units.val : (BaseField p)ˣ → BaseField p) = {0}ᶜ := by
      ext x
      simp only [Set.mem_range, Set.mem_compl_singleton_iff]
      exact ⟨fun ⟨u, hu⟩ => hu ▸ u.ne_zero, fun hx => ⟨Units.mk0 x hx, rfl⟩⟩
    have hcl : IsClosed ({0}ᶜ : Set (BaseField p)) := hrange ▸ hK.isClosed
    have h0 : (0 : BaseField p) ∈ closure ({0}ᶜ : Set (BaseField p)) := by
      let _ : NontriviallyNormedField (BaseField p) :=
        Valued.toNontriviallyNormedField (BaseField p) (WithZero (Multiplicative ℤ))
      exact mem_closure_iff_nhdsWithin_neBot.mpr (NormedField.nhdsNE_neBot (0 : BaseField p))
    rw [hcl.closure_eq] at h0
    exact h0 rfl
  · exact hn

/-- The group `GL_1(L)` of the unramified extension `L` of a test datum, as a type carrying the
canonical topology of `L` and its Borel σ-algebra. -/
def CanonicalMultiplierGroup : Type uU :=
  GeneralLinear 1 D.extension.field.Carrier

instance : Group (CanonicalMultiplierGroup D) :=
  inferInstanceAs (Group (GeneralLinear 1 D.extension.field.Carrier))

instance : TopologicalSpace (CanonicalMultiplierGroup D) :=
  D.extension.field.canonicalGeneralLinearTopology 1

instance : IsTopologicalGroup (CanonicalMultiplierGroup D) :=
  D.extension.field.canonicalGeneralLinearTopologicalGroup 1

instance : T2Space (CanonicalMultiplierGroup D) :=
  D.extension.field.canonicalGeneralLinearT2Space 1

instance : LocallyCompactSpace (CanonicalMultiplierGroup D) :=
  D.extension.field.canonicalGeneralLinearLocallyCompactSpace 1

instance : SecondCountableTopology (CanonicalMultiplierGroup D) :=
  padicGeneralLinear_secondCountable D.extension.field 1

instance : MeasurableSpace (CanonicalMultiplierGroup D) := borel _

instance : BorelSpace (CanonicalMultiplierGroup D) := ⟨rfl⟩

/-- The Frobenius of `L` acting entrywise on `GL_1(L)`. -/
def canonicalMultiplierTwist : CanonicalMultiplierGroup D →* CanonicalMultiplierGroup D :=
  (entrywiseAut D.extension.frobenius 1).toMonoidHom

end CanonicalMultiplier

section SplitMatching

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

local instance matchingGeneralLinearSecondCountable (F' : PadicField.{uF} p) (m : ℕ) :
    SecondCountableTopology (GeneralLinear m F'.Carrier) :=
  padicGeneralLinear_secondCountable F' m

local instance matchingGeneralLinearLocallyCompact (F' : PadicField.{uF} p) (m : ℕ) :
    LocallyCompactSpace (GeneralLinear m F'.Carrier) :=
  F'.canonicalGeneralLinearLocallyCompactSpace m

local instance matchingSphericalHaarRightInvariant (F' : PadicField.{uF} p) (m : ℕ) :
    (sphericalHaar F' m).IsMulRightInvariant := by
  rw [sphericalHaar_eq_generalLinearHaar F' m]
  exact RankinSelberg.generalLinearHaarRightInvariant F'.Carrier m

local instance matchingFactorGeneralLinearLocallyCompact (D' : TestDatum.{u, v, w, uU} c θ nfun j)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (m : ℕ) :
    LocallyCompactSpace
      (GeneralLinear m (w.1.adicCompletion K ⊗[BaseField p] D'.extension.field.Carrier)) :=
  (factorGeneralLinear_locallyCompact_t2 D' w m).1

local instance matchingFactorGeneralLinearT2 (D' : TestDatum.{u, v, w, uU} c θ nfun j)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (m : ℕ) :
    T2Space (GeneralLinear m (w.1.adicCompletion K ⊗[BaseField p] D'.extension.field.Carrier)) :=
  (factorGeneralLinear_locallyCompact_t2 D' w m).2

local instance matchingFactorGeneralLinearSecondCountable
    (D' : TestDatum.{u, v, w, uU} c θ nfun j)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) (m : ℕ) :
    SecondCountableTopology
      (GeneralLinear m (w.1.adicCompletion K ⊗[BaseField p] D'.extension.field.Carrier)) := by
  have : SecondCountableTopology (splitPlaceField w).Carrier := by
    have := (splitPlaceField w).canonicalTopologicalData.moduleTopology
    have := (splitPlaceField w).finiteDimensional
    exact secondCountable_of_isModuleTopology ℚ_[p] (splitPlaceField w).Carrier
  have := factor_moduleFinite D' w
  have : IsTopologicalRing (splitPlaceField w).Carrier := splitPlaceField_isTopologicalRing w
  have : SecondCountableTopology
      (w.1.adicCompletion K ⊗[BaseField p] D'.extension.field.Carrier) :=
    secondCountable_of_isModuleTopology (splitPlaceField w).Carrier _
  exact Langlands.Automorphic.generalLinear_secondCountableTopology _ m

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)
variable (F : ∀ w : UpperPlace E K p,
  SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))

/-- The normalized spherical Haar measure of `GL_1(L)`, on the canonical multiplier group. -/
def canonicalMultiplierHaar : Measure (CanonicalMultiplierGroup D) :=
  sphericalHaar D.extension.field 0

instance : (canonicalMultiplierHaar D).IsHaarMeasure :=
  sphericalHaar_isHaar D.extension.field 0

instance : (canonicalMultiplierHaar D).IsMulRightInvariant :=
  matchingSphericalHaarRightInvariant D.extension.field 0

theorem canonicalMultiplierHaar_level :
    canonicalMultiplierHaar D (sphericalSubgroup D.extension.field 0 :
      Set (GeneralLinear 1 D.extension.field.Carrier)) = 1 :=
  sphericalHaar_self D.extension.field 0

theorem isOpen_canonicalMultiplier_sphericalSubgroup :
    @IsOpen (CanonicalMultiplierGroup D) _
      (sphericalSubgroup D.extension.field 0 : Set (GeneralLinear 1 D.extension.field.Carrier)) :=
  (sphericalOpenSubgroup D.extension.field 0).isOpen

/-- The fundamental lemma for `GL_1` and the unramified extension `L / ℚ_p`: at an exact norm, the
multiplier test function matches its base change to `GL_1(ℚ_p)` through scalar extension of the
centralizer. -/
theorem multiplier_twistedMatchingVia
    (b₁ : SphericalHeckeAlgebra D.extension.field 0 →ₐ[ℂ]
      SphericalHeckeAlgebra (PadicField.rational p) 0)
    (hb₁ : IsUnramifiedBaseChangeHom (PadicField.rational p) D.extension.field
      (localDegree p θ nfun * j) 0 b₁)
    {x₁ : GeneralLinear 1 (PadicField.rational p).Carrier} {δ₁ : CanonicalMultiplierGroup D}
    (hn : cyclicNorm D.extension.frobenius (localDegree p θ nfun * j)
        (δ₁ : GeneralLinear 1 D.extension.field.Carrier) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier) x₁) :
    ∃ Ψ : twistedCentralizer (MonoidHom.id _) x₁ ≃ₜ*
        twistedCentralizer (canonicalMultiplierTwist D) δ₁,
      (∀ t, (Ψ t : CanonicalMultiplierGroup D) =
        Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier)
          (t : GeneralLinear 1 (PadicField.rational p).Carrier)) ∧
      TwistedMatchingVia (MonoidHom.id _) (canonicalMultiplierTwist D) x₁ δ₁ Ψ
        (sphericalHaar (PadicField.rational p) 0) (canonicalMultiplierHaar D)
        ⇑(b₁ (multiplierTestFunction D)) ⇑(multiplierTestFunction D) := by
  let instL : Algebra (PadicField.rational p).Carrier D.extension.field.Carrier :=
    D.extension.field.algebra
  have instT : IsScalarTower (Padic p) (PadicField.rational p).Carrier
      D.extension.field.Carrier :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hσ : @IsCyclicAlgebra (PadicField.rational p).Carrier _ D.extension.field.Carrier _ instL
      D.extension.frobenius (localDegree p θ nfun * j) := D.extension.cyclic
  have hram : D.extension.field.canonicalTopologicalData.ramificationIndex =
      (PadicField.rational p).canonicalTopologicalData.ramificationIndex := by
    rw [extension_canonical_ramificationIndex, rational_canonical_ramificationIndex]
  have hx : JacquetLanglands.IsRegularSemisimple x₁ := isRegularSemisimple_generalLinear_one x₁
  exact ⟨_, fun t => rfl, fundamentalLemma_twistedMatchingVia (PadicField.rational p)
    D.extension.field D.extension.frobenius hσ hram b₁ hb₁ (multiplierTestFunction D) hx hn⟩

/-- The transported product of normalized spherical Haar measures of the factor field on the
factor `GL_{r+1}(K_w ⊗[ℚ_p] L)`. -/
def upperFactorHaar (w : UpperPlace E K p) :
    Measure (GeneralLinear (r + 1)
      (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :=
  Measure.map (cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc').symm
    (Measure.pi fun _ : Fin ((F w).m + 1) =>
      sphericalHaar (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r)

/-- The product of the factor test functions in the twisted factor coordinates. -/
def upperFactorFunction (w : UpperPlace E K p)
    (y : GeneralLinear (r + 1) (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) :
    ℂ :=
  ∏ s, factorTestFunction D hsplit F w s
    (cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc' y s)

theorem continuous_upperFactorFunction (w : UpperPlace E K p) :
    Continuous (upperFactorFunction D hsplit F w) :=
  continuous_finsetProd _ fun s _ =>
    (factorTestFunction D hsplit F w s).val.locallyConstant.continuous.comp
      ((continuous_apply s).comp
        (cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc').continuous)

theorem hasCompactSupport_upperFactorFunction (w : UpperPlace E K p) :
    HasCompactSupport (upperFactorFunction D hsplit F w) :=
  (hasCompactSupport_prod_apply _ fun s =>
    (factorTestFunction D hsplit F w s).val.hasCompactSupport).comp_homeomorph
    (cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc').toHomeomorph

/-- The fundamental lemma on the factor `K_w ⊗[ℚ_p] L` of an upper place `w`: at an exact
regular norm, the product of the factor test functions matches its unramified base change to
`GL_{r+1}(K_w)` through scalar extension of the centralizer. -/
theorem upperFactor_twistedMatchingVia (w : UpperPlace E K p)
    (b : SphericalHeckeAlgebra
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r →ₐ[ℂ]
      SphericalHeckeAlgebra (splitPlaceField w.1) r)
    (hb : IsUnramifiedBaseChangeHom (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r b)
    {x : GeneralLinear (r + 1) (splitPlaceField w.1).Carrier}
    {δ : GeneralLinear (r + 1) (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)}
    (hx : JacquetLanglands.IsRegularSemisimple x)
    (hn : cyclicNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) δ =
      baseChange (splitPlaceField w.1).Carrier _ (r + 1) x) :
    ∃ Ψ : twistedCentralizer (MonoidHom.id _) x ≃ₜ*
        twistedCentralizer (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom δ,
      (∀ t, (Ψ t : GeneralLinear (r + 1)
          (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) =
        baseChange (splitPlaceField w.1).Carrier _ (r + 1)
          (t : GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)) ∧
      TwistedMatchingVia (MonoidHom.id _)
        (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom x δ Ψ
        (sphericalHaar (splitPlaceField w.1) r) (upperFactorHaar D F w)
        ⇑(b (List.ofFn (factorTestFunction D hsplit F w)).prod)
        (upperFactorFunction D hsplit F w) := by
  have := (factorGeneralLinear_locallyCompact_t2 D w.1 (r + 1)).2
  exact ⟨factorCentralizerEquiv D w.1 hx hn, factorCentralizerEquiv_apply_val D w.1 hx hn,
    factor_twistedMatchingVia D w.1 _ (F w).cc (F w).τ (F w).hmd (F w).hτ (F w).hshift
      (F w).hwrap (F w).hc (F w).hc'
      ((F w).concord r b hb (factorTestFunction D hsplit F w))
      (b (List.ofFn (factorTestFunction D hsplit F w)).prod).val.locallyConstant.continuous
      (b (List.ofFn (factorTestFunction D hsplit F w)).prod).val.hasCompactSupport
      (continuous_upperFactorFunction D hsplit F w)
      (hasCompactSupport_upperFactorFunction D hsplit F w) hx hn⟩

omit [Module.Finite ℚ A] in
/-- At a split prime there is an upper place: of a place and its conjugate, one is upper. -/
theorem nonempty_upperPlace (hsplit : IsSplitAbovePrime E K p) :
    Nonempty (UpperPlace E K p) := by
  obtain ⟨w⟩ : Nonempty (FinitePlacesAbove K (rationalPrimePlace p)) := inferInstance
  by_cases hw : IsUpperPlace E w
  · exact ⟨⟨w, hw⟩⟩
  · exact ⟨⟨_, (isUpperPlace_placeConj_iff hsplit w).mpr hw⟩⟩

instance (w : UpperPlace E K p) : (upperFactorHaar D F w).IsHaarMeasure :=
  (cyclicProductGLCoordinates (n := r + 1) (F w).cc (F w).hc (F w).hc').symm.isHaarMeasure_map _

instance (w : UpperPlace E K p) : (upperFactorHaar D F w).IsMulRightInvariant :=
  isMulRightInvariant_map _ _

/-- The extension group in factor coordinates: the factors `GL_{r+1}(K_w ⊗[ℚ_p] L)` at the
upper places `w`, and `GL_1(L)` with the canonical topology of `L`. -/
abbrev CanonicalExtensionProduct :=
  (∀ w : UpperPlace E K p,
      GeneralLinear (r + 1) (w.1.1.adicCompletion K ⊗[BaseField p] D.extension.field.Carrier)) ×
    CanonicalMultiplierGroup D

/-- The twist of the extension group in factor coordinates: the tensor Frobenius `1 ⊗ φ` on
each upper factor and the Frobenius of `L` on the multiplier. -/
def canonicalExtensionTwist : CanonicalExtensionProduct D →* CanonicalExtensionProduct D :=
  (piTwist fun w : UpperPlace E K p =>
    (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom).prodMap
    (canonicalMultiplierTwist D)

/-- The product of the transported factor measures and the multiplier measure. -/
def canonicalExtensionHaar : Measure (CanonicalExtensionProduct D) :=
  (Measure.pi fun w => upperFactorHaar D F w).prod (canonicalMultiplierHaar D)

/-- The product of the factor test functions and the multiplier test function. -/
def canonicalExtensionFunction (y : CanonicalExtensionProduct D) : ℂ :=
  (∏ w, upperFactorFunction D hsplit F w (y.1 w)) * multiplierTestFunction D y.2

theorem continuous_canonicalMultiplierTwist : Continuous (canonicalMultiplierTwist D) := by
  have := D.extension.field.canonicalTopologicalData.moduleTopology
  exact continuous_entrywiseAut_of_isModuleTopology D.extension.frobenius 1

theorem continuous_canonicalExtensionTwist : Continuous (canonicalExtensionTwist D) :=
  ((continuous_piTwist _ fun _ => continuous_entrywiseAut_of_isModuleTopology _ _).comp
    continuous_fst).prodMk ((continuous_canonicalMultiplierTwist D).comp continuous_snd)

/-- The fundamental lemma in factor coordinates: at a point of the base group in coordinates
with regular semisimple components at the upper places, and a point of the extension group in
factor coordinates whose componentwise norms are the scalar extensions of those components,
the product of the factor and multiplier test functions matches the product of their unramified
base changes through componentwise scalar extension of the centralizers. -/
theorem extensionProduct_twistedMatchingVia
    (b : ∀ w : UpperPlace E K p, SphericalHeckeAlgebra
        (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) r →ₐ[ℂ]
      SphericalHeckeAlgebra (splitPlaceField w.1) r)
    (hb : ∀ w : UpperPlace E K p, IsUnramifiedBaseChangeHom (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r (b w))
    (b₁ : SphericalHeckeAlgebra D.extension.field 0 →ₐ[ℂ]
      SphericalHeckeAlgebra (PadicField.rational p) 0)
    (hb₁ : IsUnramifiedBaseChangeHom (PadicField.rational p) D.extension.field
      (localDegree p θ nfun * j) 0 b₁)
    {x : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
      GeneralLinear 1 (PadicField.rational p).Carrier}
    {δ : CanonicalExtensionProduct D}
    (hx : ∀ w, JacquetLanglands.IsRegularSemisimple (x.1 w))
    (hn : ∀ w, cyclicNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) (δ.1 w) =
      baseChange (splitPlaceField w.1).Carrier _ (r + 1) (x.1 w))
    (hn₁ : cyclicNorm D.extension.frobenius (localDegree p θ nfun * j)
        (δ.2 : GeneralLinear 1 D.extension.field.Carrier) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier) x.2) :
    ∃ Ψ : twistedCentralizer ((piTwist fun w : UpperPlace E K p =>
          MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)).prodMap
          (MonoidHom.id (GeneralLinear 1 (PadicField.rational p).Carrier))) x ≃ₜ*
        twistedCentralizer (canonicalExtensionTwist D) δ,
      (∀ t w, (Ψ t : CanonicalExtensionProduct D).1 w =
        baseChange (splitPlaceField w.1).Carrier _ (r + 1)
          ((t : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
            GeneralLinear 1 (PadicField.rational p).Carrier).1 w)) ∧
      (∀ t, ((Ψ t : CanonicalExtensionProduct D).2 : GeneralLinear 1 D.extension.field.Carrier) =
        Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier)
          (t : (∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
            GeneralLinear 1 (PadicField.rational p).Carrier).2) ∧
      TwistedMatchingVia ((piTwist fun w : UpperPlace E K p =>
          MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)).prodMap
          (MonoidHom.id (GeneralLinear 1 (PadicField.rational p).Carrier)))
        (canonicalExtensionTwist D) x δ Ψ (baseProductHaar (E := E) (K := K) (p := p) (r := r))
        (canonicalExtensionHaar D F) (splitProductBaseChange D hsplit F b b₁)
        (canonicalExtensionFunction D hsplit F) := by
  classical
  have := nonempty_upperPlace hsplit
  choose Ψw hΨw hw using fun w : UpperPlace E K p =>
    upperFactor_twistedMatchingVia D hsplit F w (b w) (hb w) (hx w) (hn w)
  obtain ⟨Ψ₁, hΨ₁, h₁⟩ := multiplier_twistedMatchingVia D b₁ hb₁ hn₁
  have hcommw : ∀ w (c d : twistedCentralizer
      (MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)) (x.1 w)),
      c * d = d * c := fun w => glCentralizer_mul_comm (hx w)
  obtain ⟨Ψπ, hΨπ, hπ⟩ := TwistedMatchingVia.fintype_pi
    (fun w : UpperPlace E K p => MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier))
    (fun w : UpperPlace E K p =>
      (entrywiseAut (factorFrobeniusOver D w.1) (r + 1)).toMonoidHom) x.1 δ.1 Ψw
    (fun w => sphericalHaar (splitPlaceField w.1) r) (fun w => upperFactorHaar D F w)
    (fun w => ⇑(b w (List.ofFn (factorTestFunction D hsplit F w)).prod))
    (fun w => upperFactorFunction D hsplit F w) (fun _ => continuous_id)
    (fun _ => continuous_entrywiseAut_of_isModuleTopology _ _) hcommw hw
  have hcommπ : ∀ c d : twistedCentralizer (piTwist fun w : UpperPlace E K p =>
      MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)) x.1, c * d = d * c := by
    intro c d
    apply Subtype.ext
    funext w
    exact congrArg Subtype.val (hcommw w (piCentralizerEval _ x.1 c w) (piCentralizerEval _ x.1 d w))
  obtain ⟨Ψ, hΨ, h⟩ := TwistedMatchingVia.prodMap
    (continuous_piTwist _ fun _ => continuous_id) continuous_id
    (continuous_piTwist _ fun _ => continuous_entrywiseAut_of_isModuleTopology _ _)
    (continuous_canonicalMultiplierTwist D) hπ h₁ hcommπ
    (glCentralizer_mul_comm (isRegularSemisimple_generalLinear_one x.2))
  refine ⟨Ψ, fun t w => ?_, fun t => ?_, h.congr (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  · obtain ⟨h1, h2⟩ := mem_twistedCentralizer_prodMap t.2
    exact (congrArg (fun z => z.1 w) (hΨ t h1 h2)).trans ((hΨπ _ w).trans (hΨw w _))
  · obtain ⟨h1, h2⟩ := mem_twistedCentralizer_prodMap t.2
    exact (congrArg Prod.snd (hΨ t h1 h2)).trans (hΨ₁ _)

/-- The fundamental lemma on the group of a split chart, against the extension group in factor
coordinates: at a point `x` whose coordinates at the upper places are regular semisimple, and a
point of the extension group in factor coordinates whose componentwise norms are the scalar
extensions of the coordinates of `x`, the function `f_j` matches the product of the factor and
multiplier test functions through componentwise scalar extension of the centralizers, for a
Haar measure on the base group giving the hyperspecial level volume one. -/
theorem base_twistedMatchingVia (B : SphericalBaseChange hΦ D)
    {x : LocalPoints σ (rationalPrimePlace p)} {δ : CanonicalExtensionProduct D}
    (hx : ∀ w, JacquetLanglands.IsRegularSemisimple ((baseCoordinates c hsplit x).1 w))
    (hn : ∀ w, cyclicNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) (δ.1 w) =
      baseChange (splitPlaceField w.1).Carrier _ (r + 1) ((baseCoordinates c hsplit x).1 w))
    (hn₁ : cyclicNorm D.extension.frobenius (localDegree p θ nfun * j)
        (δ.2 : GeneralLinear 1 D.extension.field.Carrier) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier)
        (baseCoordinates c hsplit x).2)
    (mF : Measure (LocalPoints σ (rationalPrimePlace p))) [mF.IsHaarMeasure]
    (hmF : mF (c.level : Set (LocalPoints σ (rationalPrimePlace p))) = 1) :
    ∃ Ψ : twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x ≃ₜ*
        twistedCentralizer (canonicalExtensionTwist D) δ,
      (∀ t w, (Ψ t : CanonicalExtensionProduct D).1 w =
        baseChange (splitPlaceField w.1).Carrier _ (r + 1)
          ((baseCoordinates c hsplit (t : LocalPoints σ (rationalPrimePlace p))).1 w)) ∧
      (∀ t, ((Ψ t : CanonicalExtensionProduct D).2 : GeneralLinear 1 D.extension.field.Carrier) =
        Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier)
          (baseCoordinates c hsplit (t : LocalPoints σ (rationalPrimePlace p))).2) ∧
      TwistedMatchingVia (MonoidHom.id (LocalPoints σ (rationalPrimePlace p)))
        (canonicalExtensionTwist D) x δ Ψ mF (canonicalExtensionHaar D F)
        (complexHeckeFunction B.fj) (canonicalExtensionFunction D hsplit F) := by
  classical
  choose b hb using fun w : UpperPlace E K p =>
    (unramifiedBaseChangeHom p (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r).exists
  obtain ⟨b₁, hb₁⟩ := (unramifiedBaseChangeHom p (PadicField.rational p) D.extension.field
    (localDegree p θ nfun * j) 0).exists
  obtain ⟨Ψ, hΨ1, hΨ2, h⟩ := extensionProduct_twistedMatchingVia D hsplit F b hb b₁ hb₁ hx hn hn₁
  let ψ := baseCoordinates c hsplit
  let ψ' := ContinuousMulEquiv.refl (CanonicalExtensionProduct D)
  have hψ : ∀ g, ψ (MonoidHom.id (LocalPoints σ (rationalPrimePlace p)) g) =
      ((piTwist fun w : UpperPlace E K p =>
        MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)).prodMap
        (MonoidHom.id (GeneralLinear 1 (PadicField.rational p).Carrier))) (ψ g) := fun _ => rfl
  have hψ' : ∀ g, ψ' (canonicalExtensionTwist D g) = canonicalExtensionTwist D (ψ' g) :=
    fun _ => rfl
  have hmap : Measure.map ψ mF = baseProductHaar (E := E) (K := K) (p := p) (r := r) := by
    rw [eq_map_baseCoordinates_symm D.geometric hsplit D.baseOpen mF hmF,
      Measure.map_map (map_continuous ψ).measurable (map_continuous _).measurable]
    have : (ψ ∘ (baseCoordinates c hsplit).symm) = id :=
      funext fun y => ContinuousMulEquiv.apply_symm_apply _ y
    rw [this, Measure.map_id]
  have hmap' : Measure.map ψ' (canonicalExtensionHaar D F) = canonicalExtensionHaar D F :=
    Measure.map_id
  have h₀ : TwistedMatchingVia ((piTwist fun w : UpperPlace E K p =>
        MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)).prodMap
        (MonoidHom.id (GeneralLinear 1 (PadicField.rational p).Carrier)))
      (canonicalExtensionTwist D) (ψ x) (ψ' δ) Ψ (Measure.map ψ mF)
      (Measure.map ψ' (canonicalExtensionHaar D F)) (splitProductBaseChange D hsplit F b b₁)
      (canonicalExtensionFunction D hsplit F) := by
    rw [hmap, hmap']
    exact h
  have h₁ := TwistedMatchingVia.of_equiv (hψ := hψ) (hψ' := hψ') h₀
  refine ⟨_, fun t w => ?_, fun t => ?_, h₁.congr (fun _ => rfl) (fun g => ?_) (fun _ => rfl)⟩
  · have := pullbackTwistedCentralizerEquiv_apply ψ ψ' _ _ _ _ hψ hψ' x δ Ψ t
    exact (congrArg (fun z => z.1 w) this).trans (hΨ1 _ w)
  · have := pullbackTwistedCentralizerEquiv_apply ψ ψ' _ _ _ _ hψ hψ' x δ Ψ t
    exact (congrArg Prod.snd this).trans (hΨ2 _)
  · change splitProductBaseChange D hsplit F b b₁ (ψ g) = complexHeckeFunction B.fj g
    rw [← complexHeckeFunction_fj_eq_splitProductBaseChange D hsplit F B b hb b₁ hb₁ (ψ g)]
    exact congrArg _ (ContinuousMulEquiv.symm_apply_apply _ g)

include F in
/-- The fundamental lemma off the norms, on the group of a split chart. Let the coordinates of
`x` at the upper places be regular semisimple, and let one of them, or the multiplier coordinate
of `x`, not be a norm. Then `f_j` matches the zero function through the identity of the
centralizer of `x`, for a Haar measure giving the hyperspecial level volume one. -/
theorem base_twistedMatchingVia_zero (B : SphericalBaseChange hΦ D)
    {x : LocalPoints σ (rationalPrimePlace p)}
    (hx : ∀ w, JacquetLanglands.IsRegularSemisimple ((baseCoordinates c hsplit x).1 w))
    (hnorm : ¬ ((∀ w : UpperPlace E K p, IsNorm (factorFrobeniusOver D w.1)
        (localDegree p θ nfun * j) ((baseCoordinates c hsplit x).1 w)) ∧
      IsNorm D.extension.frobenius (localDegree p θ nfun * j) (baseCoordinates c hsplit x).2))
    (mF : Measure (LocalPoints σ (rationalPrimePlace p))) [mF.IsHaarMeasure]
    (hmF : mF (c.level : Set (LocalPoints σ (rationalPrimePlace p))) = 1) :
    ∃ Ψ : twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x ≃ₜ*
        twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x,
      (∀ t, (Ψ t : LocalPoints σ (rationalPrimePlace p)) = t) ∧
      TwistedMatchingVia (MonoidHom.id (LocalPoints σ (rationalPrimePlace p)))
        (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x x Ψ mF mF
        (complexHeckeFunction B.fj) 0 := by
  classical
  have := nonempty_upperPlace hsplit
  choose b hb using fun w : UpperPlace E K p =>
    (unramifiedBaseChangeHom p (splitPlaceField w.1)
      (factorField D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1)) (F w).d r).exists
  obtain ⟨b₁, hb₁⟩ := (unramifiedBaseChangeHom p (PadicField.rational p) D.extension.field
    (localDegree p θ nfun * j) 0).exists
  let instL : Algebra (PadicField.rational p).Carrier D.extension.field.Carrier :=
    D.extension.field.algebra
  have instT : IsScalarTower (Padic p) (PadicField.rational p).Carrier
      D.extension.field.Carrier :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hσ : @IsCyclicAlgebra (PadicField.rational p).Carrier _ D.extension.field.Carrier _ instL
      D.extension.frobenius (localDegree p θ nfun * j) := D.extension.cyclic
  have hram : D.extension.field.canonicalTopologicalData.ramificationIndex =
      (PadicField.rational p).canonicalTopologicalData.ramificationIndex := by
    rw [extension_canonical_ramificationIndex, rational_canonical_ramificationIndex]
  have hV₁ := (fundamentalLemma p (PadicField.rational p) D.extension.field
    D.extension.frobenius (localDegree p θ nfun * j) 0 hσ hram b₁ hb₁
    (multiplierTestFunction D)).1
  let y := baseCoordinates c hsplit x
  let fw : ∀ w : UpperPlace E K p, GeneralLinear (r + 1) (splitPlaceField w.1).Carrier → ℂ :=
    fun w => ⇑(b w (List.ofFn (factorTestFunction D hsplit F w)).prod)
  let f₁ : GeneralLinear 1 (PadicField.rational p).Carrier → ℂ :=
    ⇑(b₁ (multiplierTestFunction D))
  have hw : ∀ w, TwistedMatchingVia (MonoidHom.id _) (MonoidHom.id _) (y.1 w) (y.1 w)
      (ContinuousMulEquiv.refl _) (sphericalHaar (splitPlaceField w.1) r)
      (sphericalHaar (splitPlaceField w.1) r) (fw w)
      (if IsNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) (y.1 w) then fw w
        else 0) := fun w =>
    TwistedMatchingVia.ite continuous_id (isClosedEmbedding_glOrbit (hx w)) _
      (b w _).val.locallyConstant.continuous (b w _).val.hasCompactSupport _
      (fun hn μC _ _ ν hν =>
        ((F w).concord r (b w) (hb w) (factorTestFunction D hsplit F w)).1 _ (hx w) hn μC ν hν)
  have h₁ : TwistedMatchingVia (MonoidHom.id _) (MonoidHom.id _) y.2 y.2
      (ContinuousMulEquiv.refl _) (sphericalHaar (PadicField.rational p) 0)
      (sphericalHaar (PadicField.rational p) 0) f₁
      (if IsNorm D.extension.frobenius (localDegree p θ nfun * j) y.2 then f₁ else 0) :=
    TwistedMatchingVia.ite continuous_id
      (isClosedEmbedding_glOrbit (isRegularSemisimple_generalLinear_one y.2)) _
      (b₁ _).val.locallyConstant.continuous (b₁ _).val.hasCompactSupport _
      (fun hn μC _ _ ν hν => hV₁ _ (isRegularSemisimple_generalLinear_one y.2) hn μC ν hν)
  have hcommw : ∀ w (c d : twistedCentralizer
      (MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)) (y.1 w)),
      c * d = d * c := fun w => glCentralizer_mul_comm (hx w)
  obtain ⟨Ψπ, hΨπ, hπ⟩ := TwistedMatchingVia.fintype_pi
    (fun w : UpperPlace E K p => MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier))
    (fun w : UpperPlace E K p => MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier))
    y.1 y.1 (fun _ => ContinuousMulEquiv.refl _)
    (fun w => sphericalHaar (splitPlaceField w.1) r) (fun w => sphericalHaar (splitPlaceField w.1) r)
    fw (fun w => if IsNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) (y.1 w)
      then fw w else 0)
    (fun _ => continuous_id) (fun _ => continuous_id) hcommw hw
  have hcommπ : ∀ c d : twistedCentralizer (piTwist fun w : UpperPlace E K p =>
      MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)) y.1, c * d = d * c := by
    intro c d
    apply Subtype.ext
    funext w
    exact congrArg Subtype.val (hcommw w (piCentralizerEval _ y.1 c w) (piCentralizerEval _ y.1 d w))
  obtain ⟨Ψ, hΨ, h⟩ := TwistedMatchingVia.prodMap
    (continuous_piTwist _ fun _ => continuous_id) continuous_id
    (continuous_piTwist _ fun _ => continuous_id) continuous_id hπ h₁ hcommπ
    (glCentralizer_mul_comm (isRegularSemisimple_generalLinear_one y.2))
  have hΨid : ∀ t, (Ψ t : (∀ w : UpperPlace E K p,
      GeneralLinear (r + 1) (splitPlaceField w.1).Carrier) ×
        GeneralLinear 1 (PadicField.rational p).Carrier) = t := by
    intro t
    obtain ⟨t1, t2⟩ := mem_twistedCentralizer_prodMap t.2
    rw [hΨ t t1 t2]
    exact Prod.ext (funext fun w => hΨπ _ w) rfl
  let ψ := baseCoordinates c hsplit
  have hψ : ∀ g, ψ (MonoidHom.id (LocalPoints σ (rationalPrimePlace p)) g) =
      ((piTwist fun w : UpperPlace E K p =>
        MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)).prodMap
        (MonoidHom.id (GeneralLinear 1 (PadicField.rational p).Carrier))) (ψ g) := fun _ => rfl
  have hmap : Measure.map ψ mF = baseProductHaar (E := E) (K := K) (p := p) (r := r) := by
    rw [eq_map_baseCoordinates_symm D.geometric hsplit D.baseOpen mF hmF,
      Measure.map_map (map_continuous ψ).measurable (map_continuous _).measurable]
    have : (ψ ∘ (baseCoordinates c hsplit).symm) = id :=
      funext fun y => ContinuousMulEquiv.apply_symm_apply _ y
    rw [this, Measure.map_id]
  have h₀ : TwistedMatchingVia ((piTwist fun w : UpperPlace E K p =>
        MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)).prodMap
        (MonoidHom.id (GeneralLinear 1 (PadicField.rational p).Carrier)))
      ((piTwist fun w : UpperPlace E K p =>
        MonoidHom.id (GeneralLinear (r + 1) (splitPlaceField w.1).Carrier)).prodMap
        (MonoidHom.id (GeneralLinear 1 (PadicField.rational p).Carrier)))
      (ψ x) (ψ x) Ψ (Measure.map ψ mF) (Measure.map ψ mF)
      (splitProductBaseChange D hsplit F b b₁)
      (fun z => (∏ w, (if IsNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) (y.1 w)
          then fw w else 0) (z.1 w)) *
        (if IsNorm D.extension.frobenius (localDegree p θ nfun * j) y.2 then f₁ else 0) z.2) := by
    rw [hmap]
    exact h
  have h₂ := TwistedMatchingVia.of_equiv (hψ := hψ) (hψ' := hψ) h₀
  refine ⟨_, fun t => ?_, h₂.congr (fun _ => rfl) (fun g => ?_) (fun g => ?_)⟩
  · apply ψ.injective
    have := pullbackTwistedCentralizerEquiv_apply ψ ψ _ _ _ _ hψ hψ x x Ψ t
    exact this.trans (hΨid _)
  · change splitProductBaseChange D hsplit F b b₁ (ψ g) = complexHeckeFunction B.fj g
    rw [← complexHeckeFunction_fj_eq_splitProductBaseChange D hsplit F B b hb b₁ hb₁ (ψ g)]
    exact congrArg _ (ContinuousMulEquiv.symm_apply_apply _ g)
  · simp only [Function.comp_apply, Pi.zero_apply]
    by_cases h1 : IsNorm D.extension.frobenius (localDegree p θ nfun * j) y.2
    · obtain ⟨w, hw'⟩ := not_forall.mp fun hA => hnorm ⟨hA, h1⟩
      have hw'' : ¬ IsNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j) (y.1 w) := hw'
      rw [Finset.prod_eq_zero (Finset.mem_univ w), zero_mul]
      simp only [hw'', ↓reduceIte, Pi.zero_apply]
    · simp only [h1, ↓reduceIte, Pi.zero_apply, mul_zero]

end SplitMatching

section ExtensionTransport

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
variable {σ : SecondKindInvolution E K A} {r p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) (r + 1)} {θ : ℂ →+* PadicAlgCl p}
variable {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}

attribute [local instance] padicFieldCharZero

attribute [local instance] splitGeometricBaseAlgebra extensionAlgebraInst extensionScalarTowerInst
  factorAlgebra factorFieldAlgebra factorField_isScalarTower

attribute [local instance] splitPlaceFieldTopology extensionFieldTopology

attribute [local instance] factorTopology factor_isModuleTopology factor_isTopologicalRing

attribute [local instance] productGeneralLinearMeasurable productGeneralLinearBorel

attribute [local instance] matchingFactorGeneralLinearLocallyCompact matchingFactorGeneralLinearT2
  matchingFactorGeneralLinearSecondCountable

local instance transportExtensionTopologicalRing (D' : TestDatum.{u, v, w, uU} c θ nfun j) :
    IsTopologicalRing D'.extension.field.Carrier :=
  extension_isTopologicalRing D'

variable (D : TestDatum.{u, v, w, uU} c θ nfun j) (hsplit : IsSplitAbovePrime E K p)

/-- The identity of `GL_1(L)`, from the topology of the local data of `L` to the canonical
multiplier group. -/
def multiplierCanonicalEquiv :
    GeneralLinear 1 D.extension.field.Carrier ≃ₜ* CanonicalMultiplierGroup D :=
  extensionGeneralLinearCanonicalEquiv D 1

/-- The product coordinates `extensionCoordinates` of the extension group, with the multiplier
coordinate in the canonical multiplier group. -/
def canonicalExtensionCoordinates : D.ExtensionPoints ≃ₜ* CanonicalExtensionProduct D :=
  (extensionCoordinates D hsplit).trans
    { toMulEquiv := MulEquiv.prodCongr (MulEquiv.refl _) (multiplierCanonicalEquiv D).toMulEquiv
      continuous_toFun := continuous_fst.prodMk
        ((map_continuous (multiplierCanonicalEquiv D)).comp continuous_snd)
      continuous_invFun := continuous_fst.prodMk
        ((map_continuous (multiplierCanonicalEquiv D).symm).comp continuous_snd) }

theorem canonicalExtensionCoordinates_fst (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    (canonicalExtensionCoordinates D hsplit δ).1 w = (extensionCoordinates D hsplit δ).1 w :=
  rfl

theorem canonicalExtensionCoordinates_snd (δ : D.ExtensionPoints) :
    ((canonicalExtensionCoordinates D hsplit δ).2 : GeneralLinear 1 D.extension.field.Carrier) =
      (extensionCoordinates D hsplit δ).2 :=
  rfl

/-- The coordinates intertwine the Frobenius twist with the componentwise Frobenius. -/
theorem canonicalExtensionCoordinates_twist (δ : D.ExtensionPoints) :
    canonicalExtensionCoordinates D hsplit (D.twist δ) =
      canonicalExtensionTwist D (canonicalExtensionCoordinates D hsplit δ) := by
  have h := extensionCoordinates_twist D hsplit δ
  refine Prod.ext (funext fun w => ?_) ?_
  · exact congrArg (fun z => z.1 w) h
  · exact congrArg Prod.snd h

theorem canonicalExtensionCoordinates_norm_fst (δ : D.ExtensionPoints) (w : UpperPlace E K p) :
    (canonicalExtensionCoordinates D hsplit (D.norm δ)).1 w =
      cyclicNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j)
        ((canonicalExtensionCoordinates D hsplit δ).1 w) :=
  congrArg (fun z => z.1 w) (extensionCoordinates_norm D hsplit δ)

theorem canonicalExtensionCoordinates_norm_snd (δ : D.ExtensionPoints) :
    ((canonicalExtensionCoordinates D hsplit (D.norm δ)).2 :
        GeneralLinear 1 D.extension.field.Carrier) =
      cyclicNorm D.extension.frobenius (localDegree p θ nfun * j)
        ((canonicalExtensionCoordinates D hsplit δ).2 :
          GeneralLinear 1 D.extension.field.Carrier) :=
  congrArg Prod.snd (extensionCoordinates_norm D hsplit δ)

variable (F : ∀ w : UpperPlace E K p,
  SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1))

/-- A Haar measure on the extension group giving the extension level volume one is carried by
the coordinates to the product of the transported factor measures and the multiplier
measure. -/
theorem map_canonicalExtensionCoordinates (mU : Measure D.ExtensionPoints) [mU.IsHaarMeasure]
    (hmU : mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1) :
    Measure.map (canonicalExtensionCoordinates D hsplit) mU = canonicalExtensionHaar D F := by
  let e₁ := multiplierCanonicalEquiv D
  let μ₁ : Measure (GeneralLinear 1 D.extension.field.Carrier) :=
    Measure.map e₁.symm (canonicalMultiplierHaar D)
  have : μ₁.IsHaarMeasure := e₁.symm.isHaarMeasure_map _
  have hopen := isOpen_canonicalMultiplier_sphericalSubgroup D
  have hS : MeasurableSet (Correspondence.sphericalSubgroup D.extension.field 0 :
      Set (GeneralLinear 1 D.extension.field.Carrier)) :=
    (hopen.preimage (map_continuous e₁)).measurableSet
  have hμ₁ : μ₁ (Correspondence.sphericalSubgroup D.extension.field 0 :
      Set (GeneralLinear 1 D.extension.field.Carrier)) = 1 := by
    rw [Measure.map_apply (map_continuous e₁.symm).measurable hS]
    exact canonicalMultiplierHaar_level D
  rw [eq_map_extensionCoordinates_symm D hsplit F (fun w => upperFactorHaar D F w)
    (fun w => map_cyclicCoordinates_symm_level D w.1 _ (F w).cc (F w).hc (F w).hc') μ₁ hμ₁
    D.extensionOpen mU hmU]
  rw [Measure.map_map (map_continuous _).measurable (map_continuous _).measurable]
  have hcomp : (canonicalExtensionCoordinates D hsplit ∘ (extensionCoordinates D hsplit).symm) =
      Prod.map id e₁ := by
    funext y
    change ((extensionCoordinates D hsplit ((extensionCoordinates D hsplit).symm y)).1,
      e₁ (extensionCoordinates D hsplit ((extensionCoordinates D hsplit).symm y)).2) = _
    rw [ContinuousMulEquiv.apply_symm_apply]
    rfl
  rw [hcomp, ← Measure.map_prod_map _ _ measurable_id (map_continuous e₁).measurable,
    Measure.map_id, Measure.map_map (map_continuous e₁).measurable
      (map_continuous e₁.symm).measurable]
  have hid : (e₁ ∘ e₁.symm) = id := funext fun y => e₁.apply_symm_apply y
  rw [hid, Measure.map_id]
  rfl

/-- In the coordinates, `φ_j` is the product of the factor and multiplier test functions. -/
theorem canonicalExtensionFunction_coordinates (δ : D.ExtensionPoints) :
    canonicalExtensionFunction D hsplit F (canonicalExtensionCoordinates D hsplit δ) =
      complexHeckeFunction D.phi δ := by
  classical
  rw [complexHeckeFunction_phi_eq_prod D hsplit F δ]
  rfl

include hsplit in
/-- **The fundamental lemma at a regular semisimple element of a split chart.** Let `x` be
stably conjugate to a regular semisimple `gamma` and let the norm of `δ` be stably conjugate to
`gamma`. Some `h` conjugates `δ` to an exact norm `h⁻¹ δ τ(h)` of `x`, and for ambient Haar
measures giving the levels volume one, `f_j` at `x` matches `φ_j` at `δ` through the
isomorphism of centralizers `t ↦ h t_L h⁻¹`. -/
theorem regular_twistedMatchingVia (B : SphericalBaseChange hΦ D)
    {gamma x : LocalPoints σ (rationalPrimePlace p)} {δ : D.ExtensionPoints}
    (hreg : IsRegularSemisimple D.geometric gamma) (hx : IsStablyConjugate gamma x)
    (hδ : D.IsNormOf gamma δ)
    (mF : Measure (LocalPoints σ (rationalPrimePlace p))) [mF.IsHaarMeasure]
    (hmF : mF (c.level : Set (LocalPoints σ (rationalPrimePlace p))) = 1)
    (mU : Measure D.ExtensionPoints) [mU.IsHaarMeasure]
    (hmU : mU (D.extensionSubgroup : Set D.ExtensionPoints) = 1) :
    ∃ (h : D.ExtensionPoints)
      (Ψ : twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x ≃ₜ*
        twistedCentralizer D.twist δ),
      D.norm (h⁻¹ * δ * D.twist h) = D.extendPoints x ∧
      (∀ t, (Ψ t : D.ExtensionPoints) =
        h * D.extendPoints (t : LocalPoints σ (rationalPrimePlace p)) * h⁻¹) ∧
      TwistedMatchingVia (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) D.twist x δ Ψ
        mF mU (complexHeckeFunction B.fj) (complexHeckeFunction D.phi) := by
  classical
  have F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1) := fun w =>
    (nonempty_splitFactorData D w.1 _ D.cmUnramified
      (placeLabelAlgHom_mem_iff D.geometric (Nat.succ_pos r) w.1)).some
  obtain ⟨h, hN, -⟩ := exists_twistedConj_norm_eq_extendPoints D hsplit hreg hx hδ
  let ψ' := canonicalExtensionCoordinates D hsplit
  have hn : ∀ w, cyclicNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j)
      ((ψ' (h⁻¹ * δ * D.twist h)).1 w) =
      baseChange (splitPlaceField w.1).Carrier _ (r + 1) ((baseCoordinates c hsplit x).1 w) := by
    intro w
    rw [← canonicalExtensionCoordinates_norm_fst, hN]
    exact extensionCoordinates_extendPoints_fst D hsplit x w
  have hn₁ : cyclicNorm D.extension.frobenius (localDegree p θ nfun * j)
      ((ψ' (h⁻¹ * δ * D.twist h)).2 : GeneralLinear 1 D.extension.field.Carrier) =
      Matrix.GeneralLinearGroup.map (algebraMap ℚ_[p] D.extension.field.Carrier)
        (baseCoordinates c hsplit x).2 := by
    rw [← canonicalExtensionCoordinates_norm_snd, hN]
    exact extensionCoordinates_extendPoints_snd D hsplit x
  obtain ⟨Ψ, hΨ1, hΨ2, hm⟩ := base_twistedMatchingVia D hsplit F B
    (isRegularSemisimple_baseCoordinates D hsplit hreg hx) hn hn₁ mF hmF
  let ψ := ContinuousMulEquiv.refl (LocalPoints σ (rationalPrimePlace p))
  have hψ : ∀ g, ψ (MonoidHom.id (LocalPoints σ (rationalPrimePlace p)) g) =
      MonoidHom.id (LocalPoints σ (rationalPrimePlace p)) (ψ g) := fun _ => rfl
  have hψ' : ∀ g, ψ' (D.twist g) = canonicalExtensionTwist D (ψ' g) :=
    canonicalExtensionCoordinates_twist D hsplit
  have h₀ : TwistedMatchingVia (MonoidHom.id (LocalPoints σ (rationalPrimePlace p)))
      (canonicalExtensionTwist D) (ψ x) (ψ' (h⁻¹ * δ * D.twist h)) Ψ (Measure.map ψ mF)
      (Measure.map ψ' mU) (complexHeckeFunction B.fj) (canonicalExtensionFunction D hsplit F) := by
    rw [map_canonicalExtensionCoordinates D hsplit F mU hmU,
      show Measure.map ψ mF = mF from Measure.map_id]
    exact hm
  have h₁ := (TwistedMatchingVia.of_equiv (hψ := hψ) (hψ' := hψ') h₀).congr (fun _ => rfl)
    (fun _ => rfl) (fun g => canonicalExtensionFunction_coordinates D hsplit F g)
  have h₂ : TwistedMatchingVia (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) D.twist x
      (twistedConj D.twist h δ) _ mF mU (complexHeckeFunction B.fj)
      (complexHeckeFunction D.phi) := h₁
  refine ⟨h, _, hN, fun t => ?_, TwistedMatchingVia.of_twistedConj_right h h₂⟩
  have hpb : ((pullbackTwistedCentralizerEquiv ψ ψ' _ _ _ _ hψ hψ' x _ Ψ t :
      twistedCentralizer D.twist (h⁻¹ * δ * D.twist h)) : D.ExtensionPoints) =
      D.extendPoints (t : LocalPoints σ (rationalPrimePlace p)) := by
    apply ψ'.injective
    have := pullbackTwistedCentralizerEquiv_apply ψ ψ' _ _ _ _ hψ hψ' x (h⁻¹ * δ * D.twist h) Ψ t
    refine this.trans (Prod.ext (funext fun w => ?_) ?_)
    · exact (hΨ1 _ w).trans (extensionCoordinates_extendPoints_fst D hsplit _ w).symm
    · exact (hΨ2 _).trans (extensionCoordinates_extendPoints_snd D hsplit _).symm
  exact congrArg (fun z => h * z * h⁻¹) hpb

include hsplit in
/-- **Part 5 at a split chart of positive rank.** At a regular semisimple `gamma`, the orbital
integral of `f_j` at an element stably conjugate to `gamma` equals the twisted orbital
integral of `φ_j` at an element whose norm is stably conjugate to `gamma`, for norm
associated centralizer measures. -/
theorem regularOrbitalIdentityAt_of_split (B : SphericalBaseChange hΦ D)
    {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hreg : IsRegularSemisimple D.geometric gamma) :
    RegularOrbitalIdentityAt B gamma := by
  intro x δ hx hδ mF mU hF hU _ _ hlF hlU mx _ _ md _ _ nx nd hcx hcd hassoc
  obtain ⟨h, Ψ, hN, hΨ, hm⟩ := regular_twistedMatchingVia D hsplit B hreg hx hδ mF hlF mU hlU
  have hxs : ∀ w, (chartEquiv c.charts (x.1.1 : BaseField p ⊗[ℚ] A) w).charpoly.Separable := by
    intro w
    rw [charpoly_chart_of_isStablyConjugate D.geometric hx w]
    exact separable_chart_of_isRegularSemisimple D.geometric hreg w
  exact hm mx md nx nd hcx hcd (eq_map_of_isNormAssociatedHaar D hxs hN Ψ hΨ hassoc).symm

include hsplit in
/-- At a split chart of positive rank, if the coordinates of `x` at the upper places and its
multiplier coordinate are norms, then every `gamma` stably conjugate to `x` is the norm of a
point of the extension group. -/
theorem exists_isNormOf_of_isNorm_baseCoordinates
    {gamma x : LocalPoints σ (rationalPrimePlace p)} (hx : IsStablyConjugate gamma x)
    (hw : ∀ w : UpperPlace E K p, IsNorm (factorFrobeniusOver D w.1) (localDegree p θ nfun * j)
      ((baseCoordinates c hsplit x).1 w))
    (h₁ : IsNorm D.extension.frobenius (localDegree p θ nfun * j)
      (baseCoordinates c hsplit x).2) :
    ∃ δ : D.ExtensionPoints, D.IsNormOf gamma δ := by
  classical
  choose δw gw hgw using hw
  obtain ⟨δ₁, g₁, hg₁⟩ := h₁
  have hcomm : ∀ a b : GeneralLinear 1 D.extension.field.Carrier, a * b = b * a := by
    intro a b
    apply Units.ext
    ext i k
    have hi : i = 0 := Subsingleton.elim i 0
    have hk : k = 0 := Subsingleton.elim k 0
    subst hi hk
    simp [Matrix.mul_apply, mul_comm]
  have hg₁' := hg₁
  rw [hcomm g₁⁻¹, inv_mul_cancel_right] at hg₁'
  have hδ' : extensionCoordinates D hsplit ((extensionCoordinates D hsplit).symm (δw, δ₁)) =
      (δw, δ₁) := ContinuousMulEquiv.apply_symm_apply _ _
  have hg' : extensionCoordinates D hsplit ((extensionCoordinates D hsplit).symm (gw, 1)) =
      (gw, 1) := ContinuousMulEquiv.apply_symm_apply _ _
  have key : ((extensionCoordinates D hsplit).symm (gw, 1))⁻¹ *
      D.norm ((extensionCoordinates D hsplit).symm (δw, δ₁)) *
      (extensionCoordinates D hsplit).symm (gw, 1) = D.extendPoints x := by
    apply (extensionCoordinates D hsplit).injective
    rw [map_mul, map_mul, map_inv, hg', extensionCoordinates_norm, hδ']
    refine Prod.ext (funext fun w => ?_) ?_
    · simp only [Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply]
      rw [extensionCoordinates_extendPoints_fst]
      exact hgw w
    · simp only [Prod.snd_mul, Prod.snd_inv, inv_one, one_mul, mul_one]
      rw [extensionCoordinates_extendPoints_snd]
      exact hg₁'
  obtain ⟨g, hg⟩ := hx
  refine ⟨(extensionCoordinates D hsplit).symm (δw, δ₁),
    D.extensionGeometricPoints ((extensionCoordinates D hsplit).symm (gw, 1)) * g, ?_⟩
  have hN : D.norm ((extensionCoordinates D hsplit).symm (δw, δ₁)) =
      (extensionCoordinates D hsplit).symm (gw, 1) * D.extendPoints x *
        ((extensionCoordinates D hsplit).symm (gw, 1))⁻¹ := by
    rw [← key]
    group
  rw [hN, map_mul, map_mul, map_inv, extensionGeometricPoints_extendPoints, ← hg]
  group

include hsplit in
/-- **Part 6 at a split chart of positive rank.** If a regular semisimple `gamma` is not the
norm of a point of the extension group, the orbital integrals of `f_j` at the elements stably
conjugate to `gamma` converge and vanish. -/
theorem regularOrbitalVanishingAt_of_split (B : SphericalBaseChange hΦ D)
    {gamma : LocalPoints σ (rationalPrimePlace p)}
    (hreg : IsRegularSemisimple D.geometric gamma) :
    RegularOrbitalVanishingAt B gamma := by
  intro hnone x hx mF hF _ hlF mx _ _ nx hcx
  classical
  have F : ∀ w : UpperPlace E K p,
      SplitFactorData D w.1 (placeLabelAlgHom D.geometric (Nat.succ_pos r) w.1) := fun w =>
    (nonempty_splitFactorData D w.1 _ D.cmUnramified
      (placeLabelAlgHom_mem_iff D.geometric (Nat.succ_pos r) w.1)).some
  obtain ⟨Ψ, hΨ, hm⟩ := base_twistedMatchingVia_zero D hsplit F B
    (isRegularSemisimple_baseCoordinates D hsplit hreg hx)
    (fun h => hnone (exists_isNormOf_of_isNorm_baseCoordinates D hsplit hx h.1 h.2)) mF hlF
  have hΨid : (Ψ : twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x →
      twistedCentralizer (MonoidHom.id (LocalPoints σ (rationalPrimePlace p))) x) = id :=
    funext fun t => Subtype.ext (hΨ t)
  have hmap : Measure.map Ψ mx = mx := by
    rw [hΨid, Measure.map_id]
  obtain ⟨h1, -, h3⟩ := hm mx mx nx nx hcx hcx hmap
  exact ⟨h1, h3.trans (twistedOrbitalIntegral_zero_function _ _ _)⟩

end ExtensionTransport

/-- **Part 5 at the split charts.** At every regular semisimple element of the base group of a
split chart, the orbital integral of `f_j` equals the twisted orbital integral of `φ_j` for norm
associated centralizer measures. -/
theorem splitChartRegularOrbitalIdentity :
    SplitChartRegularOrbitalIdentityStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B _ _ gamma hreg
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos D.rank_pos).symm⟩
  exact regularOrbitalIdentityAt_of_split D hsplit B hreg

/-- **Part 6 at the split charts.** At every regular semisimple element of the base group of a
split chart that is not a norm, the orbital integrals of `f_j` converge and vanish. -/
theorem splitChartRegularOrbitalVanishing :
    SplitChartRegularOrbitalVanishingStatement.{u, v, w, uU} := by
  intro E K A _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ σ n p _ hsplit c θ Φ hΦ nfun j D B _ _ gamma hreg
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, (Nat.succ_pred_eq_of_pos D.rank_pos).symm⟩
  exact regularOrbitalVanishingAt_of_split D hsplit B hreg

/-- **Kottwitz's matching at the regular semisimple elements of the split charts.** -/
theorem splitChartRegularStableOrbitalMatching :
    SplitChartRegularStableOrbitalMatchingStatement.{u, v, w, uU} :=
  splitChartRegularStableOrbitalMatching_of_parts
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsplit _ _ _ _ _ _ D _ _ _ gamma hreg =>
      stableClassIsConjugacyClassAt_of_split hsplit D.geometric gamma hreg)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsplit _ _ _ _ _ _ D _ _ _ gamma hreg =>
      normFibreIsTwistedClassAt_of_split hsplit D gamma hreg)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsplit _ _ _ _ _ _ D _ _ _ _ hreg =>
      centralizerSplitRanksAgreeAt_of_split hsplit D hreg)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsplit _ _ _ _ _ _ D _ _ _ _ hreg =>
      tangentHaarNormAssociatedAt_of_split hsplit D hreg)
    splitChartRegularOrbitalIdentity splitChartRegularOrbitalVanishing

/-- **Kottwitz's matching at the split charts, from the singular passage.** The regular case
proved here and the passage from regular semisimple to all elements give the stable orbital
matching identity at every chart above a prime at which every place of `E` splits in `K`. -/
theorem splitChartStableOrbitalMatching_of_passage
    (hpass : SplitChartSingularPassageStatement.{u, v, w, uU}) :
    SplitChartStableOrbitalMatchingStatement.{u, v, w, uU} :=
  splitChartStableOrbitalMatching_of_regular_of_passage splitChartRegularStableOrbitalMatching hpass

end Langlands.Shimura.KottwitzLocal
