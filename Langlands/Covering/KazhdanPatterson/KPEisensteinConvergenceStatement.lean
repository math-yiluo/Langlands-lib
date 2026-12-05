import Langlands.Covering.KazhdanPatterson.KPEisensteinSeries

/-!
# Convergence of the Kazhdan–Patterson Eisenstein series

For a finite central extension of `GL_r(𝔸_K)` assembled from local central extensions, trivial on
the tame integral levels, with a lift `σ` of the rational points, this module states three
properties of the functions `f` in the space `𝓕₀(ω)` of `kpEisensteinSections`, for a
quasicharacter `ω` of `H̃_{n,𝔸} Z̃_𝔸` in the sense of `IsKPEisensteinCharacter` with real exponent
`λ`:

* `f(σ(γ) g) = f(g)` for every `γ` in the rational Borel subgroup `B(K)`, so that the terms of
  the Eisenstein series `∑_{γ ∈ B(K) \ GL_r(K)} f(σ(γ) g)` do not depend on the coset
  representatives;
* when `λ - ρ` lies in the open dominant Weyl chamber, the series converges absolutely and
  uniformly on compact sets: one summable function on `B(K) \ GL_r(K)` dominates the terms at
  every point of a given compact set;
* under the same condition, the Eisenstein series `kpEisensteinSeries` of `f` is a smooth
  metaplectic form for the character `ε` of the coefficients that `ω` extends.

The statements are not proved here.
-/

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

/-- Left invariance of `𝓕₀(ω)` under the lifted rational Borel subgroup: every `f` in
`kpEisensteinSections` satisfies `f(σ(γ) g) = f(g)` for every upper triangular `γ ∈ GL_r(K)`.
This is the hypothesis of `genuineEisensteinSeries_term_eq` and
`genuineEisensteinSeries_rational_mul` for the shape with blocks of size one. -/
def KPEisensteinSectionsBorelInvariance : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n] (r : ℕ) (A : Type w) [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ω : kpPowerCenterPreimage D c →* ℂˣ),
    ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ γ ∈ (BlockShape.singletons r).parabolic K, ∀ g, f (σ γ * g) = f g

/-- Absolute convergence, uniform on compact sets, of the Eisenstein series of Kazhdan and
Patterson (§II.1; Mœglin–Waldspurger II.1.5): for a finite coefficient group, a quasicharacter
`ω` of `H̃_{n,𝔸} Z̃_𝔸` with real exponent `λ` such that `λ - ρ` lies in the open dominant Weyl
chamber, and `f ∈ 𝓕₀(ω)`, every compact subset `C` of the cover, for its topology
`D.adelicTopology`, admits one summable function `b` on `B(K) \ GL_r(K)` with
`‖f(σ(γ) g)‖ ≤ b(γ)` for every coset, its representative `Quotient.out`, and every `g ∈ C`. -/
def KPEisensteinAbsoluteConvergence : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n] (r : ℕ) (A : Type w) [CommGroup A]
    [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      IsKPEisensteinDominant l →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ C : Set D.cocycle.Extension, @IsCompact _ D.adelicTopology C →
          ∃ b : RationalParabolicCosets K (BlockShape.singletons r) → ℝ, Summable b ∧
            ∀ (γ : RationalParabolicCosets K (BlockShape.singletons r)), ∀ g ∈ C,
              ‖f (σ (Quotient.out γ) * g)‖ ≤ b γ

/-- The Eisenstein series of Kazhdan and Patterson in the range of absolute convergence is a
smooth metaplectic form: for a finite coefficient group, a quasicharacter `ω` of
`H̃_{n,𝔸} Z̃_𝔸` extending `ε` with real exponent `λ` such that `λ - ρ` lies in the open dominant
Weyl chamber, and `f ∈ 𝓕₀(ω)`, the function `g ↦ ∑_{γ ∈ B(K) \ GL_r(K)} f(σ(γ) g)` satisfies
`IsKPSmoothMetaplecticForm` for `σ` and `ε`: it is continuous, genuine for `ε`, left invariant
under `σ(GL_r(K))`, of finite level, smooth in the archimedean directions, finite under the
centre of the enveloping algebra, and of uniform moderate growth. -/
def KPEisensteinSmoothAutomorphy : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n] (r : ℕ) (A : Type w) [CommGroup A]
    [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      IsKPEisensteinDominant l →
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        IsKPSmoothMetaplecticForm D σ ε (kpEisensteinSeries D σ f)

/-- The three properties of the Eisenstein series of Kazhdan and Patterson in the range of
absolute convergence: left invariance of `𝓕₀(ω)` under the lifted rational Borel subgroup,
absolute convergence uniform on compact sets, and automorphy of the sum. -/
def KPEisensteinConvergenceStatement : Prop :=
  KPEisensteinSectionsBorelInvariance.{u, w} ∧ KPEisensteinAbsoluteConvergence.{u, w} ∧
    KPEisensteinSmoothAutomorphy.{u, w}

end Langlands.KazhdanPatterson
