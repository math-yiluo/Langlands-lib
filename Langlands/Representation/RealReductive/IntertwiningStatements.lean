import Langlands.Representation.RealReductive.SmoothInduction
import Langlands.Analysis.Meromorphic.AnalyticSystems
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! # Convergence, meromorphic continuation and composition of real intertwining integrals

Statements, for a linear real reductive group `R`, a finite central covering `p : Gcov →* G`,
a parabolic pair `P`, a finite-dimensional continuous representation `σ` of `M̃` and
elements `w` of `p⁻¹(N_K(𝔞))`, about the standard intertwining integrals
`(A(w, σ, ν) F)(g) = ∫_{N̄̃ ∩ w⁻¹Ñw} F(g w n̄) dn̄` on the smooth vectors of the induced
representations (Knapp 1986, Ch. VII, printed pp. 174–185; Vogan–Wallach 1990):

1. convergence for `ν` in a translate of the positive cone, as a continuous operator on the
   compact picture holomorphic in `ν` (`ParabolicPair.IntertwiningConvergence`);
2. meromorphic continuation in `ν` with singularities on a locally finite family of affine
   root hyperplanes independent of the vector (`ParabolicPair.IntertwiningMeromorphicContinuation`);
3. the composition `A(w₁w₂, ν) = A(w₁, w₂ν) A(w₂, ν)` when the lengths add
   (`ParabolicPair.IntertwiningComposition`).
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Langlands.Analysis.Meromorphic
open scoped Manifold

universe u v u₁ u₂

section PerData

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {Gcov : Type u₁} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
  [MeasurableSpace Gcov] [BorelSpace Gcov] (p : Gcov →* G) (P : ParabolicPair R)
  {E : Type u₂} [NormedAddCommGroup E] [NormedSpace ℂ E]

namespace ParabolicPair

/-- The parameter `w ν` of the target of the intertwining operator attached to
`w ∈ p⁻¹(N_K(𝔞))`. -/
abbrev coverWeylParam (w : P.coverWeyl p) (ν : P.ComplexDual) : P.ComplexDual :=
  P.weylParam (P.toWeyl p w) ν

/-- `A` is **a continuation of the intertwining integral** attached to `σ`, `w` and the measure
`μ` on `N̄̃_w`, with singularities on `𝓗`: `𝓗` is a locally finite family of affine root
hyperplanes, `A ν` is a continuous operator from the compact picture of `σ` to that of `w σ`
for each `ν`, holomorphic in `ν` off `⋃ 𝓗`, and on a translate of the positive cone off
`⋃ 𝓗` the integral converges absolutely and `A ν f` is the restriction to `K̃` of the
intertwining integral of the induced-picture function `F` with parameter `ν` that restricts
to `f`. -/
def IsIntertwiningContinuation (σ : P.coverM p →* (E →L[ℂ] E)) (w : P.coverWeyl p)
    (μ : Measure (P.intertwiningDomain p w)) (𝓗 : Set (Set P.ComplexDual))
    (A : P.ComplexDual →
      (P.CompactPicture p σ →L[ℂ] P.CompactPicture p (P.weylRep p w σ))) : Prop :=
  P.IsLocallyFiniteRootHyperplaneFamily 𝓗 ∧
    IsHolomorphicOperatorFamilyOn 𝓘(ℂ, P.ComplexDual) A (⋃₀ 𝓗)ᶜ ∧
    ∃ c : ℝ, ∀ ν ∈ (⋃₀ 𝓗)ᶜ ∩ P.positiveConeTranslate c,
      ∀ (f : P.CompactPicture p σ) (F : Gcov → E), F ∈ P.inducedSmooth p σ ν →
        (∀ k : R.coverMaximalCompact p, F k = f k) →
        (∀ g : Gcov, Integrable (fun n : P.intertwiningDomain p w => F (g * w * n)) μ) ∧
          ∀ k : R.coverMaximalCompact p, A ν f k = P.intertwiningIntegral p w μ F k

/-- **Convergence of the standard intertwining integral** (Knapp 1986, Proposition 7.8,
printed p. 181, and Ch. VII, printed pp. 182–185). For every Haar measure `μ` on `N̄̃_w` there is
`c` such that, for `ν` in the translate `positiveConeTranslate c` of the positive cone and every
smooth `F` in the induced picture with parameter `ν`:

* `n ↦ F(g w n)` is integrable for every `g`, with an integrable majorant uniform for `g` in any
  compact set;
* the integral `g ↦ ∫ F(g w n) dμ(n)` is a smooth vector of the induced representation of
  `w σ` with parameter `w ν`;

and there is a family `A ν` of continuous operators between the compact pictures, holomorphic
on the cone, given there by the integral. -/
def IntertwiningConvergence (σ : P.coverM p →* (E →L[ℂ] E)) (w : P.coverWeyl p) : Prop :=
  ∀ μ : Measure (P.intertwiningDomain p w), μ.IsHaarMeasure →
    ∃ c : ℝ,
      (∀ ν ∈ P.positiveConeTranslate c, ∀ F ∈ P.inducedSmooth p σ ν,
        (∀ g : Gcov, Integrable (fun n : P.intertwiningDomain p w => F (g * w * n)) μ) ∧
        (∀ C : Set Gcov, IsCompact C → ∃ h : P.intertwiningDomain p w → ℝ, Integrable h μ ∧
          ∀ g ∈ C, ∀ n : P.intertwiningDomain p w, ‖F (g * w * n)‖ ≤ h n) ∧
        P.intertwiningIntegral p w μ F ∈
          P.inducedSmooth p (P.weylRep p w σ) (P.coverWeylParam p w ν)) ∧
      ∃ A : P.ComplexDual →
          (P.CompactPicture p σ →L[ℂ] P.CompactPicture p (P.weylRep p w σ)),
        IsHolomorphicOperatorFamilyOn 𝓘(ℂ, P.ComplexDual) A (P.positiveConeTranslate c) ∧
        ∀ ν ∈ P.positiveConeTranslate c, ∀ (f : P.CompactPicture p σ) (F : Gcov → E),
          F ∈ P.inducedSmooth p σ ν → (∀ k : R.coverMaximalCompact p, F k = f k) →
          ∀ k : R.coverMaximalCompact p, A ν f k = P.intertwiningIntegral p w μ F k

/-- **Meromorphic continuation of the standard intertwining integral on smooth vectors**
(Knapp 1986, Ch. VII, Theorem 7.12 and Corollary 7.13, printed pp. 184–185, for the minimal
parabolic; Vogan–Wallach 1990 in general). For every Haar measure `μ` on `N̄̃_w` there are a
locally finite family `𝓗` of affine root hyperplanes, depending on `σ` and `w` but not on the
vector, and a continuation `A` of the integral holomorphic off `⋃ 𝓗`
(`IsIntertwiningContinuation`), such that for every smooth vector `f` of the compact picture:

* `ν ↦ A ν f` is meromorphic, holomorphic off `⋃ 𝓗`;
* the induced-picture functions `Φ ν` with parameter `w ν` restricting to `A ν f` have values
  `ν ↦ Φ ν g` meromorphic and holomorphic off `⋃ 𝓗`, for every `g` in the group. -/
def IntertwiningMeromorphicContinuation (σ : P.coverM p →* (E →L[ℂ] E))
    (w : P.coverWeyl p) : Prop :=
  ∀ μ : Measure (P.intertwiningDomain p w), μ.IsHaarMeasure →
    ∃ (𝓗 : Set (Set P.ComplexDual))
      (A : P.ComplexDual →
        (P.CompactPicture p σ →L[ℂ] P.CompactPicture p (P.weylRep p w σ))),
      P.IsIntertwiningContinuation p σ w μ 𝓗 A ∧
      (∀ f : P.CompactPicture p σ,
        IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => A ν f) (⋃₀ 𝓗)ᶜ) ∧
      ∀ f : P.CompactPicture p σ, ∃ Φ : P.ComplexDual → Gcov → E,
        (∀ ν ∈ (⋃₀ 𝓗)ᶜ, Φ ν ∈ P.inducedSmooth p (P.weylRep p w σ) (P.coverWeylParam p w ν) ∧
          ∀ k : R.coverMaximalCompact p, Φ ν k = A ν f k) ∧
        ∀ g : Gcov, IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) (fun ν => Φ ν g) (⋃₀ 𝓗)ᶜ

/-- **Composition of standard intertwining operators** (Knapp 1986, Ch. VII, Proposition 7.10,
printed p. 182). If `l(w₁ w₂) = l(w₁) + l(w₂)` and the Haar measures on `N̄̃_{w₁}`, `N̄̃_{w₂}`
and `N̄̃_{w₁w₂}` are compatible, in that `μ₁₂` is the image of `μ₁ × μ₂` under
`(n₁, n₂) ↦ w₂⁻¹ n₁ w₂ n₂`, then there are continuations `A₁`, `A₂`, `A₁₂` of the three
integrals (for `w₂σ` and `w₁`, for `σ` and `w₂`, and for `σ` and `w₁ w₂`) with
`A₁₂ ν = A₁ (w₂ ν) ∘ A₂ ν` off their singular hyperplanes, as functions on `K̃`. -/
def IntertwiningComposition (σ : P.coverM p →* (E →L[ℂ] E))
    (w₁ w₂ : P.coverWeyl p) : Prop :=
  P.length (P.toWeyl p (w₁ * w₂)) = P.length (P.toWeyl p w₁) + P.length (P.toWeyl p w₂) →
  ∀ (μ₁ : Measure (P.intertwiningDomain p w₁)) (μ₂ : Measure (P.intertwiningDomain p w₂))
    (μ₁₂ : Measure (P.intertwiningDomain p (w₁ * w₂ : P.coverWeyl p))),
    μ₁.IsHaarMeasure → μ₂.IsHaarMeasure →
    μ₁₂.map Subtype.val = (μ₁.prod μ₂).map (fun x => (w₂ : Gcov)⁻¹ * x.1 * w₂ * x.2) →
    ∃ (𝓗₁ 𝓗₂ 𝓗₁₂ : Set (Set P.ComplexDual))
      (A₁ : P.ComplexDual → (P.CompactPicture p (P.weylRep p w₂ σ) →L[ℂ]
        P.CompactPicture p (P.weylRep p w₁ (P.weylRep p w₂ σ))))
      (A₂ : P.ComplexDual →
        (P.CompactPicture p σ →L[ℂ] P.CompactPicture p (P.weylRep p w₂ σ)))
      (A₁₂ : P.ComplexDual →
        (P.CompactPicture p σ →L[ℂ] P.CompactPicture p (P.weylRep p (w₁ * w₂) σ))),
      P.IsIntertwiningContinuation p (P.weylRep p w₂ σ) w₁ μ₁ 𝓗₁ A₁ ∧
      P.IsIntertwiningContinuation p σ w₂ μ₂ 𝓗₂ A₂ ∧
      P.IsIntertwiningContinuation p σ (w₁ * w₂) μ₁₂ 𝓗₁₂ A₁₂ ∧
      ∀ ν : P.ComplexDual, ν ∉ ⋃₀ 𝓗₂ → P.coverWeylParam p w₂ ν ∉ ⋃₀ 𝓗₁ → ν ∉ ⋃₀ 𝓗₁₂ →
        ∀ (f : P.CompactPicture p σ) (k : R.coverMaximalCompact p),
          A₁₂ ν f k = A₁ (P.coverWeylParam p w₂ ν) (A₂ ν f) k

end ParabolicPair

end PerData

/-! ### The statements for all real reductive groups and finite central coverings -/

/-- **Convergence of real standard intertwining integrals on smooth vectors**, for every linear
real reductive group `R`, finite central covering `p`, parabolic pair `P`, continuous
finite-dimensional representation `σ` of `M̃` and `w ∈ p⁻¹(N_K(𝔞))`, with the Borel structure
on the covering group. -/
def RealIntertwiningConvergenceStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G)
    {Gcov : Type u₁} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
    (p : Gcov →* G), IsFiniteCentralCover p →
    ∀ (P : ParabolicPair R) (E : Type u₂) [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] (σ : P.coverM p →* (E →L[ℂ] E)), Continuous σ →
    ∀ w : P.coverWeyl p,
      letI : MeasurableSpace Gcov := borel Gcov
      haveI : BorelSpace Gcov := ⟨rfl⟩
      P.IntertwiningConvergence p σ w

/-- **Meromorphic continuation of real standard intertwining integrals on smooth vectors**, for
every linear real reductive group, finite central covering, parabolic pair, continuous
finite-dimensional representation `σ` of `M̃` and `w ∈ p⁻¹(N_K(𝔞))`. -/
def RealIntertwiningMeromorphicContinuationStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G)
    {Gcov : Type u₁} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
    (p : Gcov →* G), IsFiniteCentralCover p →
    ∀ (P : ParabolicPair R) (E : Type u₂) [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] (σ : P.coverM p →* (E →L[ℂ] E)), Continuous σ →
    ∀ w : P.coverWeyl p,
      letI : MeasurableSpace Gcov := borel Gcov
      haveI : BorelSpace Gcov := ⟨rfl⟩
      P.IntertwiningMeromorphicContinuation p σ w

/-- **Composition of real standard intertwining operators when lengths add**, for every linear
real reductive group, finite central covering, parabolic pair, continuous finite-dimensional
representation `σ` of `M̃` and `w₁, w₂ ∈ p⁻¹(N_K(𝔞))`. -/
def RealIntertwiningCompositionStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G)
    {Gcov : Type u₁} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
    (p : Gcov →* G), IsFiniteCentralCover p →
    ∀ (P : ParabolicPair R) (E : Type u₂) [NormedAddCommGroup E] [NormedSpace ℂ E]
      [FiniteDimensional ℂ E] (σ : P.coverM p →* (E →L[ℂ] E)), Continuous σ →
    ∀ w₁ w₂ : P.coverWeyl p,
      letI : MeasurableSpace Gcov := borel Gcov
      haveI : BorelSpace Gcov := ⟨rfl⟩
      P.IntertwiningComposition p σ w₁ w₂

section Combined

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {Gcov : Type u₁} [Group Gcov] [TopologicalSpace Gcov] [IsTopologicalGroup Gcov]
  (p : Gcov →* G)

/-- **The three statements for one group and covering**: for every parabolic pair `P` of `R`,
every continuous representation `σ` of `M̃` on a finite-dimensional complex space in universe
`u₂` and all `w, w₁, w₂ ∈ p⁻¹(N_K(𝔞))`, the intertwining integrals converge
(`ParabolicPair.IntertwiningConvergence`), continue meromorphically
(`ParabolicPair.IntertwiningMeromorphicContinuation`) and compose when the lengths add
(`ParabolicPair.IntertwiningComposition`), with the Borel structure on `Gcov`. -/
def RealIntertwiningStatements
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) {Gcov : Type u₁} [Group Gcov] [TopologicalSpace Gcov]
    [IsTopologicalGroup Gcov] (p : Gcov →* G) : Prop :=
  letI : MeasurableSpace Gcov := borel Gcov
  haveI : BorelSpace Gcov := ⟨rfl⟩
  ∀ (P : ParabolicPair R) (E : Type u₂) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (σ : P.coverM p →* (E →L[ℂ] E)), Continuous σ →
    (∀ w : P.coverWeyl p, P.IntertwiningConvergence p σ w) ∧
    (∀ w : P.coverWeyl p, P.IntertwiningMeromorphicContinuation p σ w) ∧
    ∀ w₁ w₂ : P.coverWeyl p, P.IntertwiningComposition p σ w₁ w₂

/-- The three general statements give `RealIntertwiningStatements R p` for every finite central
covering `p`. -/
theorem realIntertwiningStatements_of
    (h₁ : RealIntertwiningConvergenceStatement.{u, v, u₁, u₂})
    (h₂ : RealIntertwiningMeromorphicContinuationStatement.{u, v, u₁, u₂})
    (h₃ : RealIntertwiningCompositionStatement.{u, v, u₁, u₂}) (hp : IsFiniteCentralCover p) :
    RealIntertwiningStatements.{u, v, u₁, u₂} R p :=
  fun P E _ _ _ σ hσ => ⟨fun w => h₁ R p hp P E σ hσ w, fun w => h₂ R p hp P E σ hσ w,
    fun w₁ w₂ => h₃ R p hp P E σ hσ w₁ w₂⟩

end Combined

end Langlands.RealReductive
