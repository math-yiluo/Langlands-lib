import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerPlaceFibreStatement
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalJacquetIntegral

/-!
# The Whittaker functionals of the exceptional representation on the spherical vector

Kazhdan and Patterson (*Metaplectic forms*, §I.4, Theorem I.4.2, p. 87) evaluate a Whittaker
functional of the local exceptional representation `V₀(ω')` on its normalized spherical vector.
`V₀(ω')` is the image of the long intertwining operator `I_{w₀}` on the principal series `V(ω')`.
For a function `c` on `H̃` with `c(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ c(η)` for `h ∈ H_*` and `η ∈ H̃`,
where `δ_B^{1/2}` is the Borel half modulus (the `μ` of p. 58), the functional
`λ(c) = ∑_{η ∈ H_* \ H̃} c(η) λ_η` on `V(ω')` is well defined. When `λ(c)` vanishes on the kernel of
`I_{w₀}` it descends to a Whittaker functional `Λ(c)` on `V₀(ω')` with `Λ(c)(I_{w₀} φ) = λ(c)(φ)`
(§I.3, p. 76, and §I.4, p. 85), and at `h = 1` the theorem gives `Λ(c)(v₀) = c(1)` for the
normalized spherical vector `v₀` of `V₀(ω')`. Since `I_{w₀}` maps the normalized spherical vector
`φ₀` of `V(ω')` to `T v₀`, with the Gindikin–Karpelevich factor `T` of Proposition I.2.4 (p. 63) at
the exceptional point, `λ(c)(φ₀) = Λ(c)(T v₀) = T c(1)`. This is the computation used in the
*Corrections to Metaplectic forms* (p. 419), where at an unramified place `v`
`T_v = (1 − q_v⁻²) ⋯ (1 − q_v^{-r}) / (1 − q_v⁻¹)^{r−1}`.

This module states that identity at the places of the number field cover of
`KPThetaWhittakerStatement`, in the notation of the local covers of that cover. It defines

* `kpLocalInducedFunctions`: the smooth functions `φ` on the local cover `G̃_v` with
  `φ(m u g) = χ(m) φ(g)` for `m` in a subgroup `H` of the torus preimage and `u` in the canonically
  lifted upper unipotent subgroup: the space `V(ω')` when `χ` is `ω'` times the half modulus;
* `kpLocalLongIntertwiningIntegral`: the long intertwining integral
  `I_v(φ)(g) = ∫ φ(w̃₀⁻¹ ñ_v(Y) g) dY`, with the lift `w̃₀` and the coordinates `Y` of the local
  Jacquet integral `kpLocalJacquetIntegral`;
* `IsKPLocalLongKernelCoefficient`: the functional
  `φ ↦ ∑_{u ∈ H \ H̃_v} c(u) J_v(φ)(u)` vanishes on every `φ ∈ V(ω')` with `I_v(φ) = 0`;
* `KPLocalExceptionalSphericalWhittakerProperties` and
  `KPLocalExceptionalSphericalWhittakerStatement`: outside a finite set of places, for every
  function `c` on `G̃_v` with `c(m u) = χ_v(m)⁻¹ c(u)` that has this property,
  `∑_{u ∈ H_v \ H̃_v} c(u) J_v(u) = T_v c(1)`, where `J_v(u)` is the local Jacquet integral of the
  normalized spherical vector and `T_v = kpWhittakerCorrection r {v}`.

The statement is not proved here.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection sectionMap)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u v w

section LocalFunctions

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "F" => KTheory.placeCompletion K

/-- The smooth functions on the local cover `G̃_v` induced from a character `χ` of a subgroup `H`:
the functions `φ` with `φ(m u g) = χ(m) φ(g)` for `m ∈ H`, `u` in the canonically lifted upper
unipotent subgroup `kpLocalLiftedUnipotent` and `g ∈ G̃_v`, that are right invariant under an open
subgroup of `G̃_v`. For `H` a maximal abelian subgroup of the torus preimage and `χ` the character
`ω'_v` times the Borel half modulus, it is the principal series `V(ω'_v)` of Kazhdan and Patterson
(§I.1). -/
def kpLocalInducedFunctions (v : NumberFieldPlace K)
    [TopologicalSpace (D.localCocycle v).Extension]
    (H : Subgroup (D.localCocycle v).Extension) (χ : H →* ℂˣ) :
    Set ((D.localCocycle v).Extension → ℂ) :=
  {φ | (∀ (m : H) (u g : (D.localCocycle v).Extension), u ∈ kpLocalLiftedUnipotent D hA v →
      φ ((m : (D.localCocycle v).Extension) * u * g) = (χ m : ℂ) * φ g) ∧
    ∃ W : Subgroup (D.localCocycle v).Extension, IsOpen (W : Set (D.localCocycle v).Extension) ∧
      ∀ g, ∀ k ∈ W, φ (g * k) = φ g}

/-- The long intertwining integral `I_v(φ)(g) = ∫ φ(w̃₀⁻¹ ñ_v(Y) g) dY` at the place `v`: `Y` runs
over the coordinates `permutationInversions r w₀⁻¹` of the upper unitriangular group `N(K_v)`,
`w₀ = Fin.revPerm`, with the product of copies of the measure `μv`; `ñ_v(Y)` is the canonical lift
`kpLocalUpperUnipotentLift` of `1 + Y` and `w̃₀ = sectionMap (P_{w₀})`, as in
`kpLocalJacquetIntegral`. It is Bochner's integral: the value where the integrand is integrable and
`0` otherwise. -/
def kpLocalLongIntertwiningIntegral (v : NumberFieldPlace K) (μv : @Measure (F v) (borel (F v)))
    (φ : (D.localCocycle v).Extension → ℂ) (g : (D.localCocycle v).Extension) : ℂ :=
  letI : MeasurableSpace (F v) := borel _
  ∫ Y : permutationInversions r (Fin.revPerm (n := r))⁻¹ → F v,
    φ ((sectionMap (D.localCocycle v)
          (GroupScheme.GeneralLinear.permGL (F v) (Fin.revPerm (n := r))))⁻¹ *
        kpLocalUpperUnipotentLift D hA v (weylInversionUnipotent Fin.revPerm Y) * g)
    ∂(Measure.pi fun _ => μv)

/-- The function `c` on the local cover `G̃_v` gives a functional on the image of the long
intertwining integral: the functional `φ ↦ ∑_{u ∈ H \ H̃_v} c(u) J_v(φ)(u)` on the induced functions
`kpLocalInducedFunctions D hA v H χ` vanishes on every `φ` with `I_v(φ) = 0`. Here `J_v` is the
local Jacquet integral `kpLocalJacquetIntegral` for the measure `μv` and the character `ψv`,
`I_v = kpLocalLongIntertwiningIntegral`, and the sum runs over the representatives `Quotient.out` of
the right cosets of `H` in the local torus preimage `H̃_v`. Together with the transformation law
`c(m u) = χ(m)⁻¹ c(u)` for `m ∈ H`, with `χ` the character `ω'_v` times the Borel half modulus,
these are the functions `c` of Kazhdan and Patterson (§I.3, p. 76, and §I.4, p. 85) whose
functionals `λ(c)` on `V(ω'_v)` descend to Whittaker functionals `Λ(c)` of the exceptional
representation `V₀(ω'_v)`, the image of `I_v`. -/
def IsKPLocalLongKernelCoefficient (v : NumberFieldPlace K)
    [TopologicalSpace (D.localCocycle v).Extension] (μv : @Measure (F v) (borel (F v)))
    (ψv : AddChar (F v) Circle) (H : Subgroup (D.localCocycle v).Extension) (χ : H →* ℂˣ)
    (c : (D.localCocycle v).Extension → ℂ) : Prop :=
  ∀ φ ∈ kpLocalInducedFunctions D hA v H χ,
    (∀ g, kpLocalLongIntertwiningIntegral D hA v μv φ g = 0) →
      ∑ᶠ x : Quotient (QuotientGroup.rightRel (H.subgroupOf (kpLocalTorusPreimage D v))),
        c (Quotient.out x).1 * kpLocalJacquetIntegral D hA v μv ψv φ (Quotient.out x).1 = 0

end LocalFunctions

section LocalIdentity

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (ε : A →* ℂˣ)

/-- Theorem I.4.2 of Kazhdan and Patterson at `h = 1` with Proposition I.2.4, at almost all places
of the cover given by `D`: for an exceptional quasicharacter `ω`, a maximal abelian family `H`, a
star character `ω'` and a nontrivial character `ψ` of `𝔸_K / K`, there is a finite set `S₀` of
places such that for every place `v ∉ S₀`, every Haar measure `μ_v` on `K_v` with `μ_v(𝒪_v) = 1`
and every function `c_v` on the local cover with `c_v(m u) = χ_v(m)⁻¹ c_v(u)` for `m ∈ H v` and
`u ∈ H̃_v` whose functional vanishes on the kernel of the long intertwining integral
(`IsKPLocalLongKernelCoefficient`),
`∑_{u ∈ H v \ H̃_v} c_v(u) J_v(u) = T_v c_v(1)`. Here
`χ_v = kpLocalSphericalCharacter D H hB ω' v`, `J_v` is the local Jacquet integral
`kpLocalJacquetIntegral` of the spherical vector `kpLocalSphericalVector D hA v (H v) χ_v` for the
character `ψ ∘ kpAdeleSingle v` and the measure `μ_v`, and `T_v = kpWhittakerCorrection r {v}`.
The topologies of the local covers enter through the smoothness of the induced functions; the
property is expected only with the hypotheses that `KPLocalExceptionalSphericalWhittakerStatement`
adds: the Hilbert-symbol cover, topologies for which the lifted levels are open at almost all places
and the projections are local homeomorphisms, and an injective `ε`. -/
def KPLocalExceptionalSphericalWhittakerProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ S₀ : Finset (KTheory.NumberFieldPlace K), ∀ v ∉ S₀,
      ∀ μv : @Measure (placeCompletion K v) (borel (placeCompletion K v)), IsKPPlaceHaar v μv →
      ∀ cv : (D.localCocycle v).Extension → ℂ,
        (∀ (m : H v) (u : (D.localCocycle v).Extension), u ∈ kpLocalTorusPreimage D v →
          cv ((m : (D.localCocycle v).Extension) * u) =
            ((kpLocalSphericalCharacter D H hB ω' v m : ℂˣ) : ℂ)⁻¹ * cv u) →
        IsKPLocalLongKernelCoefficient D hA v μv (ψ.compAddMonoidHom (kpAdeleSingle v)) (H v)
          (kpLocalSphericalCharacter D H hB ω' v) cv →
        ∑ᶠ x : Quotient (QuotientGroup.rightRel ((H v).subgroupOf (kpLocalTorusPreimage D v))),
          cv (Quotient.out x).1 *
            kpLocalJacquetIntegral D hA v μv (ψ.compAddMonoidHom (kpAdeleSingle v))
              (kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v))
              (Quotient.out x).1 =
          kpWhittakerCorrection r {v} * cv 1

end LocalIdentity

/-- The identity `KPLocalExceptionalSphericalWhittakerProperties` on the number field cover of
`KPThetaWhittakerStatement`, with the data and hypotheses of `KPThetaWhittakerPlaceFibreStatement`
that concern it: the Hilbert-symbol cover with its rational splitting, topologies on the local
covers for which the lifted levels are open at almost all places and the projections are local
homeomorphisms, and an injective character `ε` of the roots of unity. -/
def KPLocalExceptionalSphericalWhittakerStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension],
    (∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension)) →
    (∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))) →
    ∀ ε : rootsOfUnity n K →* ℂˣ, Function.Injective ε →
    KPLocalExceptionalSphericalWhittakerProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor) ε

end Langlands.KazhdanPatterson
