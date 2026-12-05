import Langlands.Covering.KazhdanPatterson.KPMetaplecticForms
import Langlands.Covering.KazhdanPatterson.KPTorusCenterDecomposition
import Langlands.Covering.GenuineEisensteinSeries
import Langlands.Global.IdeleAbsoluteValue

/-!
# The inducing data of the Eisenstein series on the number field Kazhdan–Patterson cover

Kazhdan and Patterson (§II.1) induce their Eisenstein series from the subgroup
`H*_k H̃_{n,𝔸} Z̃_𝔸` of the preimage of the adelic diagonal torus, where `H*_k` is the image of the
rational diagonal torus under the rational splitting. This module defines the image of
`H̃_{n,𝔸} Z̃_𝔸` in `GL_r(𝔸_K)`: the diagonal matrices that are products of `n`-th powers of
diagonal ideles and of scalar ideles `z` with `z^(r-1+2rc)` an `n`-th power, whose coordinates
form the subgroup `torusScalarPowerSubgroup` of
`Langlands.Covering.KazhdanPatterson.KPTorusCenterDecomposition` for the ideles. Its preimage
`kpPowerCenterPreimage` in the adelic cover is `H̃_{n,𝔸} Z̃_𝔸`. On this subgroup the module defines
the quasicharacters `ω` of the source, their real exponents, the dominance condition of the
convergence theorem, the space `𝓕₀(ω)` of functions induced from `ω`, and the Eisenstein series
`kpEisensteinSeries`, which is `genuineEisensteinSeries` of
`Langlands.Covering.GenuineEisensteinSeries` for the Borel subgroup. The last two sections
specialize these definitions to the two number field Kazhdan–Patterson covers and their rational
splittings.
-/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear
open NumberField
open NormalizedTwoCocycle.Extension (projection inl)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u

section Torus

variable (K : Type u) [Field K] [NumberField K] (r n : ℕ) (c : ℤ)

/-- The image in `GL_r(𝔸_K)` of the subgroup `H̃_{n,𝔸} Z̃_𝔸` of Kazhdan and Patterson: the
diagonal matrices whose coordinates lie in `torusScalarPowerSubgroup c n r` for the ideles, the
tuples `(δ vᵢⁿ)ᵢ` of a scalar idele `δ` with `δ ^ (r - 1 + 2rc)` an `n`-th power and `n`-th powers
of ideles `vᵢ`. -/
def kpPowerCenterImage : Subgroup (AdelicGL K r) :=
  (torusScalarPowerSubgroup (U := Ideles K) c n r).map
    (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K))

theorem kpPowerCenterImage_le_parabolic :
    kpPowerCenterImage K r n c ≤
      (BlockShape.singletons r).parabolic (AdeleRing (𝓞 K) K) := by
  rintro g ⟨t, -, rfl⟩
  rw [BlockShape.singletons_mem_parabolic_iff]
  intro i j hij
  simp only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  exact Matrix.diagonal_apply_ne _ (ne_of_gt hij)

end Torus

section General

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)

/-- The subgroup `H̃_{n,𝔸} Z̃_𝔸` of the adelic cover: the preimage of `kpPowerCenterImage`. -/
def kpPowerCenterPreimage : Subgroup D.cocycle.Extension :=
  (kpPowerCenterImage K r n c).comap (kpNumberFieldAdelicProjection D)

theorem kpPowerCenterPreimage_le_borelPreimage :
    kpPowerCenterPreimage D c ≤ borelPreimage (kpNumberFieldAdelicProjection D) :=
  fun _ hm => kpPowerCenterImage_le_parabolic K r n c hm

theorem inl_mem_kpPowerCenterPreimage (a : A) : inl D.cocycle a ∈ kpPowerCenterPreimage D c := by
  change kpNumberFieldAdelicProjection D (inl D.cocycle a) ∈ kpPowerCenterImage K r n c
  rw [(kpNumberFieldAdelicProjection_eq_one_iff D _).mpr (by simp)]
  exact Subgroup.one_mem _

variable (σ : RationalGL K r →* D.cocycle.Extension) (ε : A →* ℂˣ)

/-- The Eisenstein series `E(g, ω, f₀) = ∑_{γ ∈ B(K) \ GL_r(K)} f₀(σ(γ) g)` of Kazhdan and
Patterson, for the lift `σ` of the rational points: `genuineEisensteinSeries` for the shape with
blocks of size one, whose parabolic subgroup is the standard Borel subgroup `B`. -/
def kpEisensteinSeries (f : D.cocycle.Extension → ℂ) (g : D.cocycle.Extension) : ℂ :=
  genuineEisensteinSeries σ (BlockShape.singletons r) f g

/-- `λ` is the real exponent of `ω`: `|ω(m)| = ∏ᵢ ‖tᵢ‖^{λᵢ}` whenever `m` lies over the diagonal
matrix with idele entries `t`, where `‖·‖` is the idele norm. In the notation of Kazhdan and
Patterson, `λ = σ(ω) + τ (1, …, 1)`. -/
def IsKPEisensteinExponent (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ) : Prop :=
  ∀ (m : kpPowerCenterPreimage D c) (t : Fin r → Ideles K),
    kpNumberFieldAdelicProjection D m =
        GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K) t →
      ‖(ω m : ℂ)‖ = ∏ i, ((IdeleAbsoluteValue.full K (t i) : ℝ≥0) : ℝ) ^ l i

variable {D c}

/-- `λ - ρ` lies in the open dominant Weyl chamber, `ρ` the half sum of the positive roots of
`GL_r`: `λᵢ - λᵢ₊₁ > 1` for consecutive coordinates. -/
def IsKPEisensteinDominant (l : Fin r → ℝ) : Prop :=
  ∀ i j : Fin r, j.val = i.val + 1 → 1 < l i - l j

variable (D c)
variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)

/-- The quasicharacters `ω` of `H̃_{n,𝔸} Z̃_𝔸` used by Kazhdan and Patterson: continuous for the
topology of the adelic cover, equal to `ε` on the coefficients (`ω ∘ i = ε`), and trivial on the
intersection of `H̃_{n,𝔸} Z̃_𝔸` with the image `H*_k` of the rational diagonal torus under `σ`. -/
def IsKPEisensteinCharacter (ω : kpPowerCenterPreimage D c →* ℂˣ) : Prop :=
  letI := D.adelicTopology
  Continuous ω ∧
    (∀ a : A, ω ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D c a⟩ = ε a) ∧
    ∀ (t : Fin r → Kˣ) (m : kpPowerCenterPreimage D c),
      (m : D.cocycle.Extension) = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) →
        ω m = 1

/-- The space `𝓕₀(ω)` of Kazhdan and Patterson: the continuous functions on the adelic cover,
smooth in the archimedean directions and of finite level, with
`f(σ(t) m u g) = ω(m) δ_B^{1/2}(m) f(g)` for `t` in the rational diagonal torus,
`m ∈ H̃_{n,𝔸} Z̃_𝔸` and `u` in the lifts of the adelic unipotent radicals of the standard maximal
block parabolic subgroups, which generate the lift of the unipotent radical of the Borel
subgroup. -/
def kpEisensteinSections (ω : kpPowerCenterPreimage D c →* ℂˣ) :
    Submodule ℂ (D.cocycle.Extension → ℂ) :=
  letI := D.adelicTopology
  borelInducedFunctions (kpNumberFieldAdelicProjection D)
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpPowerCenterPreimage D c)
      (kpPowerCenterPreimage_le_borelPreimage D c) ω ⊓
    rationalTorusInvariantFunctions σ

end General

/-- Every element of the group of `n`-th roots of unity is killed by `n`. -/
private theorem rootsOfUnity_pow_eq_one' {K : Type*} [CommMonoid K] {n : ℕ}
    (a : rootsOfUnity n K) : a ^ n = 1 :=
  Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)

section ArithmeticSymbol

open KTheory GlobalClassFieldTheory.Reciprocity

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))
  (ε : rootsOfUnity n K →* ℂˣ)

/-- The Eisenstein series on the cover built from the arithmetic Hilbert symbol, summed over the
images of `B(K) \ GL_r(K)` under its rational splitting. -/
def kpNumberFieldEisensteinSeries
    (f : (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ)
    (g : (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension) : ℂ :=
  kpEisensteinSeries (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) f g

variable [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))

/-- The quasicharacters `ω` of `H̃_{n,𝔸} Z̃_𝔸` on the cover built from the arithmetic Hilbert
symbol, for the parameter `c` of the cover and its rational splitting. -/
def IsKPNumberFieldEisensteinCharacter
    (ω : kpPowerCenterPreimage (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c →* ℂˣ) :
    Prop :=
  IsKPEisensteinCharacter (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε ω

/-- The space `𝓕₀(ω)` on the cover built from the arithmetic Hilbert symbol, for the parameter
`c` of the cover and its rational splitting. -/
def kpNumberFieldEisensteinSections
    (ω : kpPowerCenterPreimage (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c →* ℂˣ) :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpEisensteinSections (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) hOpen hπ
    rootsOfUnity_pow_eq_one'
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor) ω

end ArithmeticSymbol

namespace WeilHilbertSymbol

open KTheory GlobalClassFieldTheory.Reciprocity

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

variable {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ v a b)⁻¹)
  (hTor : Function.Injective (typeATorusQuotientProjection r K))
  (ε : rootsOfUnity n K →* ℂˣ)

/-- The Eisenstein series on the cover built from the Hilbert symbol of Kazhdan and Patterson,
summed over the images of `B(K) \ GL_r(K)` under its rational splitting. -/
def kpNumberFieldEisensteinSeries
    (f : (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ)
    (g : (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension) : ℂ :=
  kpEisensteinSeries (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) f g

variable [∀ v, TopologicalSpace
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup
    ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite,
    IsOpen ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
      Set ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph
    (projection ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle v)))

/-- The quasicharacters `ω` of `H̃_{n,𝔸} Z̃_𝔸` on the cover built from the Hilbert symbol of Kazhdan
and Patterson, for the parameter `c` of the cover and its rational splitting. -/
def IsKPNumberFieldEisensteinCharacter
    (ω : kpPowerCenterPreimage (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c →* ℂˣ) :
    Prop :=
  IsKPEisensteinCharacter (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε ω

/-- The space `𝓕₀(ω)` on the cover built from the Hilbert symbol of Kazhdan and Patterson, for
the parameter `c` of the cover and its rational splitting. -/
def kpNumberFieldEisensteinSections
    (ω : kpPowerCenterPreimage (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c →* ℂˣ) :
    Submodule ℂ ((kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension → ℂ) :=
  kpEisensteinSections (kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c
    (kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) hOpen hπ
    rootsOfUnity_pow_eq_one'
    (kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor) ω

end WeilHilbertSymbol

end Langlands.KazhdanPatterson
