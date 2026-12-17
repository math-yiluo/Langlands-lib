import Langlands.BaseChange.CyclicProductConvolution
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-!
# Simple descent of twisted matching for cyclic products

Let `θ` be an endomorphism of a group `G` and let `m : ℕ`. The cyclic product
`G^{m+1}` carries the twisted shift `cycleShift θ m`,
`(g₀, g₁, …, gₘ) ↦ (g₁, …, gₘ, θ g₀)`, and the ordered product
`(g₀, …, gₘ) ↦ g₀ g₁ ⋯ gₘ` (written `(List.ofFn g).prod`). Following
Kaletha–Mínguez–Shin–White, *Endoscopic classification of representations: inner
forms of unitary groups* (2014), §"Simple descent for twisted endoscopy"
(`sec:prelsimp`), the ordered product carries `cycleShift θ m`-twisted
conjugacy to `θ`-twisted conjugacy, induces bijections on rational and on
geometric twisted classes, and identifies norms and transfer factors
(`eq:prelsimptf`). This file states these facts together with the resulting
descent of matching for tensor tests and for their linear combinations.

Conventions. Twisted conjugation is the Library's
`TraceFormula.twistedConj θ x δ = x⁻¹ * δ * θ x`. KMSW write
`θ̃(g₁, …, gₙ) = (θ gₙ, g₁, …, g_{n-1})`, `Φ(g₁, …, gₙ) = gₙ ⋯ g₁` and
conjugate by `h g θ(h)⁻¹`; `kmswShift` and `kmswProduct` record these with `gₖ`
stored at index `k - 1`. Reversing the indices identifies the two orientations.

The transfer side is abstract: no construction of Kottwitz–Shelstad transfer
factors is used. A `TwistedTransferDatum` for `(G, θ)` over an index type `I` of
strongly regular stable classes of an endoscopic group lists, for each `γ : I`,
finitely many representatives of the rational twisted classes with norm `γ`,
a transfer factor, and centralizer and quotient measures. A test `f` on `G`
matches an endoscopic test `h` when the stable orbital integral of `h` at each
`γ` is the factor-weighted sum of twisted orbital integrals of `f`.
-/

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory _root_.Topology HarmonicAnalysis BaseChange TraceFormula QuotientIntegration

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v w t u'

section Algebra

variable {G : Type u} [Group G]

/-- The twisted cyclic shift `(g₀, g₁, …, gₘ) ↦ (g₁, …, gₘ, θ g₀)` of `G^{m+1}`. -/
def cycleShift (θ : G →* G) (m : ℕ) : (Fin (m + 1) → G) →* (Fin (m + 1) → G) where
  toFun g i := if i = Fin.last m then θ (g (finRotate (m + 1) i)) else g (finRotate (m + 1) i)
  map_one' := by
    funext i
    by_cases hi : i = Fin.last m <;> simp [hi]
  map_mul' g k := by
    funext i
    by_cases hi : i = Fin.last m <;> simp [hi]

theorem cycleShift_apply (θ : G →* G) (m : ℕ) (g : Fin (m + 1) → G) (i : Fin (m + 1)) :
    cycleShift θ m g i =
      if i = Fin.last m then θ (g (finRotate (m + 1) i)) else g (finRotate (m + 1) i) :=
  rfl

theorem cycleShift_castSucc (θ : G →* G) (m : ℕ) (g : Fin (m + 1) → G) (i : Fin m) :
    cycleShift θ m g i.castSucc = g i.succ := by
  have h : finRotate (m + 1) i.castSucc = i.succ := by
    ext
    rw [coe_finRotate_of_ne_last (Fin.castSucc_lt_last i).ne]
    simp
  simp [cycleShift_apply, (Fin.castSucc_lt_last i).ne, h]

theorem cycleShift_last (θ : G →* G) (m : ℕ) (g : Fin (m + 1) → G) :
    cycleShift θ m g (Fin.last m) = θ (g 0) := by
  simp [cycleShift_apply, finRotate_last]

/-- The shift of Kaletha–Mínguez–Shin–White, `(g₁, …, gₙ) ↦ (θ gₙ, g₁, …, g_{n-1})`
with `n = m + 1`, the entry `gₖ` stored at index `k - 1`. -/
def kmswShift (θ : G →* G) (m : ℕ) : (Fin (m + 1) → G) →* (Fin (m + 1) → G) where
  toFun g i := if i = 0 then θ (g ((finRotate (m + 1)).symm i))
    else g ((finRotate (m + 1)).symm i)
  map_one' := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]
  map_mul' g k := by
    funext i
    by_cases hi : i = 0 <;> simp [hi]

/-- The product `Φ(g₁, …, gₙ) = gₙ ⋯ g₁` of Kaletha–Mínguez–Shin–White, the entry
`gₖ` stored at index `k - 1`. -/
def kmswProduct {m : ℕ} (g : Fin (m + 1) → G) : G :=
  (List.ofFn fun i => g (Fin.rev i)).prod

/-- `rep` is a system of representatives for `N`: for every `γ`, the elements
satisfying `N γ` are exactly the `θ`-conjugates of the `rep γ r`, and distinct
indices `r` give distinct `θ`-classes. -/
def IsClassSystem {I : Type v} {R : I → Type w} (θ : G →* G) (N : I → G → Prop)
    (rep : ∀ γ, R γ → G) : Prop :=
  ∀ γ, (∀ δ, N γ δ ↔ ∃ r, IsTwistedConjugate ⊤ θ (rep γ r) δ) ∧
    ∀ r r', IsTwistedConjugate ⊤ θ (rep γ r) (rep γ r') → r = r'

end Algebra

section Centralizer

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The first coordinate identifies the `cycleShift θ m`-centralizer of `δ` with the
`θ`-centralizer of the ordered product of `δ`
(`BaseChange.cyclicProductCentralizerEquiv` for the identity chart). -/
def cycleCentralizerEquiv (θ : G →* G) (m : ℕ) (δ : Fin (m + 1) → G) :
    twistedCentralizer (cycleShift θ m) δ ≃ₜ* twistedCentralizer θ (List.ofFn δ).prod :=
  cyclicProductCentralizerEquiv (ContinuousMulEquiv.refl (Fin (m + 1) → G)) (cycleShift θ m) θ
    (fun x i => cycleShift_castSucc θ m x i) (fun x => cycleShift_last θ m x) δ

end Centralizer

section Transfer

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- Measure conventions at `δ`: `μZ` is a right-invariant Haar measure on the
`θ`-centralizer of `δ`, and `ν` is a quotient measure compatible with `μ` and
`μZ` (`QuotientIntegration.IsCompatible`). -/
def IsCentralizerNormalized (θ : G →* G) (δ : G) (μ : Measure G)
    (μZ : Measure (twistedCentralizer θ δ))
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) : Prop :=
  μZ.IsHaarMeasure ∧ ∃ _ : μZ.IsMulRightInvariant,
    IsCompatible (twistedCentralizer θ δ) μ μZ ν

variable (G) in
/-- Geometric data of a twisted endoscopic transfer for `(G, θ)` over an index type
`I` of strongly regular stable classes of an endoscopic group: for each `γ`, finitely
many representatives `rep γ r` of the rational `θ`-classes with norm `γ`, a transfer
factor `factor γ`, and at every element a centralizer measure and a quotient measure. -/
structure TwistedTransferDatum (θ : G →* G) (I : Type v) where
  /-- Indices of the rational `θ`-classes with norm `γ`. -/
  Rep : I → Type w
  /-- There are finitely many such classes. -/
  repFintype : ∀ γ, Fintype (Rep γ)
  /-- Representatives of the rational `θ`-classes with norm `γ`. -/
  rep : ∀ γ, Rep γ → G
  /-- The transfer factor `Δ(γ, δ)`. -/
  factor : I → G → ℂ
  /-- A measure on the `θ`-centralizer of each element. -/
  centralizerMeasure : ∀ δ : G, Measure (twistedCentralizer θ δ)
  /-- A measure on the left coset space of the `θ`-centralizer of each element. -/
  quotientMeasure : ∀ δ : G, Measure (LeftQuotient (twistedCentralizer θ δ))

attribute [instance] TwistedTransferDatum.repFintype

namespace TwistedTransferDatum

variable {θ : G →* G} {I : Type v}

/-- `f` matches `h`: for every `γ`, the stable orbital integral `SO γ h` is the sum over
the representatives `δ` with norm `γ` of `Δ(γ, δ)` times the `θ`-twisted orbital
integral of `f` at `δ`. -/
def Matches (D : TwistedTransferDatum.{u, v, w} G θ I) {T : Type t} [AddCommGroup T]
    [Module ℂ T] (SO : I → T →ₗ[ℂ] ℂ) (f : G → ℂ) (h : T) : Prop :=
  ∀ γ, SO γ h = ∑ r, D.factor γ (D.rep γ r) *
    twistedOrbitalIntegral θ (D.rep γ r) (D.quotientMeasure (D.rep γ r)) f

/-- The measures of `D` are normalized against `μ` at every representative. -/
def IsNormalized (D : TwistedTransferDatum.{u, v, w} G θ I) (μ : Measure G) : Prop :=
  ∀ γ r, IsCentralizerNormalized θ (D.rep γ r) μ (D.centralizerMeasure (D.rep γ r))
    (D.quotientMeasure (D.rep γ r))

end TwistedTransferDatum

end Transfer

/-- **Simple descent for twisted cyclic products.** The first part is algebraic and holds
for every group `G` and endomorphism `θ`:

* reversing the indices carries `cycleShift θ m` to the shift `kmswShift θ m` of KMSW and the
  ordered product to their product `gₙ ⋯ g₁`, which satisfies their identity
  `Φ(h g θ̃(h⁻¹)) = hₙ Φ(g) θ(hₙ⁻¹)` (`eq:prelsimpconj`);
* the ordered product carries twisted conjugation by `x` to `θ`-conjugation by `x 0`;
* every element is twisted conjugate to `(1, …, 1, g)` with `g` its ordered product;
* the ordered product induces a bijection of rational twisted classes and, through any
  homomorphism `ι` to a group with a compatible endomorphism, of the twisted classes over
  that group (geometric classes, taking `ι` the inclusion into the points over an
  algebraic closure);
* representatives of the classes with norm `γ` whose ordered products represent the
  single-factor classes with norm `γ` form a complete system for the norm relation
  `γ` is a norm of `Φ(δ)` of KMSW.

The second part is analytic, for a second countable locally compact Hausdorff group `G`
with Haar measure `μ` and continuous `θ`:

* the pushforward of a right-invariant Haar measure on the `θ`-centralizer of the ordered
  product is a right-invariant Haar measure on the cyclic centralizer, corresponding
  under `cycleCentralizerEquiv`;
* given a transfer datum `D` on `G` with closed `θ`-orbits at its representatives and a
  datum `D'` on the cyclic product over the same stable classes and stable orbital
  integrals, with corresponding representatives, Haar measure `μ^{m+1}`, corresponding
  centralizer measures, compatible quotient measures, and with the factor of `D'` the
  pullback by index reversal of a factor `ΔK` in KMSW coordinates satisfying `eq:prelsimptf`
  at the representatives: an endoscopic test matching the ordered convolution
  `ψ₀ * ⋯ * ψₘ` on `G` matches the pure tensor `ψ₀ ⊗ ⋯ ⊗ ψₘ` on the product; every pair
  `(f, z)` in the span of the pairs `(⊗ ψ, S h)` with `h` matching `ψ₀ * ⋯ * ψₘ` is
  realized as `(f, S h')` for a single `h'` matching `f`, for any linear stable
  evaluation `S`; and matching existence on `G` gives matching existence on the product. -/
def CycleDescentStatement : Prop :=
  (∀ {G : Type u} [Group G] (θ : G →* G) (m : ℕ),
    (∀ x : Fin (m + 1) → G,
      kmswShift θ m (fun i => x (Fin.rev i)) = fun i => cycleShift θ m x (Fin.rev i)) ∧
    (∀ x : Fin (m + 1) → G, kmswProduct (fun i => x (Fin.rev i)) = (List.ofFn x).prod) ∧
    (∀ h g : Fin (m + 1) → G, kmswProduct (h * g * kmswShift θ m h⁻¹) =
      h (Fin.last m) * kmswProduct g * θ (h (Fin.last m))⁻¹) ∧
    (∀ x δ : Fin (m + 1) → G, (List.ofFn (twistedConj (cycleShift θ m) x δ)).prod =
      twistedConj θ (x 0) (List.ofFn δ).prod) ∧
    (∀ g : G, (List.ofFn (Fin.snoc (1 : Fin m → G) g : Fin (m + 1) → G)).prod = g) ∧
    (∀ δ : Fin (m + 1) → G, IsTwistedConjugate ⊤ (cycleShift θ m) δ
      (Fin.snoc (1 : Fin m → G) (List.ofFn δ).prod : Fin (m + 1) → G)) ∧
    (∀ δ δ' : Fin (m + 1) → G, IsTwistedConjugate ⊤ (cycleShift θ m) δ δ' ↔
      IsTwistedConjugate ⊤ θ (List.ofFn δ).prod (List.ofFn δ').prod) ∧
    (∀ {Gbar : Type u'} [Group Gbar] (ι : G →* Gbar) (θbar : Gbar →* Gbar),
      (∀ g, θbar (ι g) = ι (θ g)) → ∀ δ δ' : Fin (m + 1) → G,
        (IsTwistedConjugate ⊤ (cycleShift θbar m) (fun i => ι (δ i)) (fun i => ι (δ' i)) ↔
          IsTwistedConjugate ⊤ θbar (ι (List.ofFn δ).prod) (ι (List.ofFn δ').prod))) ∧
    (∀ {I : Type v} {R R' : I → Type w} (N : I → G → Prop) (rep : ∀ γ, R γ → G)
      (rep' : ∀ γ, R' γ → Fin (m + 1) → G) (e : ∀ γ, R' γ ≃ R γ),
      (∀ γ r, (List.ofFn (rep' γ r)).prod = rep γ (e γ r)) →
      IsClassSystem θ N rep →
      IsClassSystem (cycleShift θ m) (fun γ δ => N γ (List.ofFn δ).prod) rep')) ∧
  (∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (θ : G →* G), Continuous θ → ∀ m : ℕ,
    (∀ (δ : Fin (m + 1) → G) (μZ : Measure (twistedCentralizer θ (List.ofFn δ).prod))
      [μZ.IsHaarMeasure] [μZ.IsMulRightInvariant],
      let μC := μZ.map (cycleCentralizerEquiv θ m δ).symm
      μC.IsHaarMeasure ∧ μC.IsMulRightInvariant ∧
        MeasurePreserving (cycleCentralizerEquiv θ m δ) μC μZ) ∧
    ∀ {I : Type v} {T : Type t} [AddCommGroup T] [Module ℂ T] (SO : I → T →ₗ[ℂ] ℂ)
      (D : TwistedTransferDatum.{u, v, w} G θ I)
      (D' : TwistedTransferDatum.{u, v, w} (Fin (m + 1) → G) (cycleShift θ m) I)
      (e : ∀ γ, D'.Rep γ ≃ D.Rep γ) (ΔK : I → (Fin (m + 1) → G) → ℂ),
      D.IsNormalized μ →
      (∀ γ r, IsClosedEmbedding (twistedOrbitFunction θ (D.rep γ r) id)) →
      D'.IsNormalized (Measure.pi fun _ : Fin (m + 1) => μ) →
      (∀ γ r, (List.ofFn (D'.rep γ r)).prod = D.rep γ (e γ r)) →
      (∀ γ r, MeasurePreserving (cycleCentralizerEquiv θ m (D'.rep γ r))
        (D'.centralizerMeasure (D'.rep γ r)) (D.centralizerMeasure (List.ofFn (D'.rep γ r)).prod)) →
      (∀ γ x, D'.factor γ x = ΔK γ (fun i => x (Fin.rev i))) →
      (∀ γ r, ΔK γ (fun i => D'.rep γ r (Fin.rev i)) =
        D.factor γ (kmswProduct fun i => D'.rep γ r (Fin.rev i))) →
      (∀ (ψ : Fin (m + 1) → SchwartzBruhat G) (h : T),
        D.Matches SO ⇑(convolutionProduct μ ψ) h →
        D'.Matches SO ⇑(SchwartzBruhat.piTensor ψ) h) ∧
      (∀ (S : T →ₗ[ℂ] ℂ) (f : SchwartzBruhat (Fin (m + 1) → G)) (z : ℂ),
        (f, z) ∈ Submodule.span ℂ {p : SchwartzBruhat (Fin (m + 1) → G) × ℂ |
          ∃ ψ : Fin (m + 1) → SchwartzBruhat G, p.1 = SchwartzBruhat.piTensor ψ ∧
            ∃ h, D.Matches SO ⇑(convolutionProduct μ ψ) h ∧ S h = p.2} →
        ∃ h, D'.Matches SO ⇑f h ∧ S h = z) ∧
      ((∀ φ : SchwartzBruhat G, ∃ h, D.Matches SO ⇑φ h) →
        ∀ f : SchwartzBruhat (Fin (m + 1) → G), ∃ h, D'.Matches SO ⇑f h))

end Langlands.Endoscopy.Tempered
