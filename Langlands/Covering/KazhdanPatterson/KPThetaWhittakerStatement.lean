import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.GenuineBorelConstantTerm

/-!
# The Whittaker coefficients of the exceptional forms of Kazhdan and Patterson

This module states the limit formula of Theorem II.2.2 of Kazhdan and Patterson (§II.2,
pp. 118–120), in the form given by their Corrections (1985), for the number field cover of
`GL_r(𝔸_K)` built from their Hilbert symbol, with its rational splitting: the Whittaker
coefficient `∫_{N(K) \ N(𝔸_K)} θ(n, f₀) ψ̄(n) dn` of a residue `θ(·, f₀)` of the Eisenstein series
at an exceptional quasicharacter, for `f₀` coming from a pure tensor, is the limit, over the finite
sets `S` of places, of finite sums of Jacquet integrals over `N(𝔸_S)` weighted by a function `c`
on the adelic torus cover that transforms under a maximal abelian subgroup `H̃_{*,𝔸}` by the
inverse of `ω_* δ^{1/2}`. This is a consequence of Theorem II.2.2: the theorem puts `c` in the
subspace `U⁰(ω)` cut out by the relations `(*)` of p. 119 between the local intertwining matrices
of §I.3, and those relations are not stated here.

It defines

* `borelWhittakerCoefficient U ψ φ`, the averages of `φ` twisted by `ψ̄` of the simple root
  entry along the lifted radicals of the block shapes `(r - 1, 1)`, …, `(1, r - 1)`, in this order;
* `kpAdelicLocalProduct D H`, the image in the adelic cover of the restricted families with
  components in given local subgroups; `kpPlaceSetCover D S`, the group `G̃_𝔸(S)` of the elements
  with integral components outside `S`; `kpLocalTorusPreimage` and `kpAdelicTorusPreimage`, the
  preimages of the diagonal tori;
* `kpWhittakerCorrection r S`, the factor `T(S)` of the Corrections;
* `kpPlaceSetWhittakerIntegral`, the Jacquet integral over the coordinates of `N(𝔸_K)` that lie in
  `G̃_𝔸(S)`;
* `KPThetaWhittakerProperties` and `KPThetaWhittakerStatement`, the limit formula.

The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold Topology

attribute [local instance] trivialCoefficientAction

universe u v w

section Whittaker

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- The entry in the last row and the first column of an `a × b` matrix, and `0` when the matrix
is empty. For the block radical of shape `(a, b)` of `GL_{a+b}` it is the entry `(a - 1, a)`, the
only entry of the radical on a simple root. -/
def blockSimpleRootEntry {R : Type*} [Zero R] {a b : ℕ} (X : Matrix (Fin a) (Fin b) R) : R :=
  if h : 0 < a ∧ 0 < b then X ⟨a - 1, by omega⟩ ⟨0, h.2⟩ else 0

variable [CompactSpace (AdeleQuotient K)]

/-- The average `e ↦ ∫ φ(u(X̃) e) ψ̄(X̃_{a-1,0}) dX` over the matrices `X` over `𝔸_K / K`, for
the Haar probability measure, where `X̃ = matrixLift X` is a set-theoretic choice of an adelic
representative of each entry and `ψ̄ = ψ⁻¹`. When `ψ` is trivial on `K` and `φ` is left invariant
under the image under `u` of the rational matrices, the integrand does not depend on the chosen
representatives. -/
def blockWhittakerAverage {a b : ℕ} (u : AdelicBlockUnipotent K a b →* E)
    (ψ : AddChar (Adeles K) Circle) (φ : E → ℂ) (e : E) : ℂ :=
  ∫ X, ((ψ (-blockSimpleRootEntry (matrixLift X)) : Circle) : ℂ) *
    constantTermIntegrand u φ e X ∂(matrixQuotientHaar K a b)

variable (U : UnipotentLiftFamily p s)

/-- The iterated twisted block averages along `U`: `blockWhittakerAverage` along the lifted
radicals `U.lift` of the block shapes `(r - k, k)`, applied to `φ` for `k = 0, 1, …, r - 1` in this
order, the radical of shape `(r - k, k)` being twisted by `ψ̄` of its entry `(r - k - 1, r - k)`.

It is the Whittaker coefficient `e ↦ ∫_{N(K) \ N(𝔸_K)} φ(ũ(n) e) ψ̄(∑ᵢ n_{i,i+1}) dn` for the Haar
probability measure under the hypotheses of `borelConstantTerm`, when `ψ` is trivial on `K`: after
the step for `(r - k, k)` the function transforms under `ũ` of the entries above the diagonal in the
last `k` columns by `ψ` of their simple root entries, so the next step integrates in effect over one
column, and Fubini's theorem along the normal subgroup of the last column, with induction on `r`,
gives the integral over `N(K) \ N(𝔸_K)`. -/
def borelWhittakerCoefficient (ψ : AddChar (Adeles K) Circle) (φ : E → ℂ) : E → ℂ :=
  (List.finRange r).foldl
    (fun Φ k => blockWhittakerAverage (U.lift (Nat.sub_add_cancel k.isLt.le)) ψ Φ) φ

end Whittaker

section Jacquet

variable {K : Type u} [Field K] [NumberField K] {r : ℕ} {E : Type v} [Group E]
  [TopologicalSpace E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

/-- The sum `∑ᵢ X_{i,i+1}` of the entries of a square matrix on the simple roots. -/
def simpleRootEntrySum {R : Type*} [AddCommMonoid R] (X : Matrix (Fin r) (Fin r) R) : R :=
  ∑ i : Fin r, ∑ j : Fin r, if (j : ℕ) = i + 1 then X i j else 0

variable (U : UnipotentLiftFamily p s)

/-- The Jacquet integral `∫ f(η s(P_{w₀})⁻¹ ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1}) dY` over the coordinates `Y` of
`N(𝔸_K)` (the positions `i < j`) whose lift `ñ(Y) = borelUnipotentLift U (weylInversionMatrix w₀ Y)`
lies in the subgroup `G`, for the product of copies of the measure `μ` on `𝔸_K`, `w₀ = Fin.revPerm`
the longest permutation. It is Bochner's integral: the value where the integrand is integrable on
this set and `0` otherwise. -/
def kpPlaceSetWhittakerIntegral (μ : @Measure (Adeles K) (borel (Adeles K)))
    (ψ : AddChar (Adeles K) Circle) (G : Set E) (f : E → ℂ) (η : E) : ℂ :=
  letI : MeasurableSpace (Adeles K) := borel _
  ∫ Y in {Y | borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y) ∈ G},
    f (η * (s (GroupScheme.GeneralLinear.permGL K Fin.revPerm))⁻¹ *
        borelUnipotentLift U (weylInversionMatrix Fin.revPerm Y)) *
      ((ψ (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ)
    ∂(Measure.pi fun _ => μ)

end Jacquet

section Subgroups

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

/-- The restricted families of local cover elements whose component at every place `v` lies in
`H v`. -/
def kpRestrictedLocalSubgroup (H : ∀ v, Subgroup (D.localCocycle v).Extension) :
    Subgroup D.RestrictedLocalCovers where
  carrier := {x | ∀ v, x v ∈ H v}
  one_mem' := fun v => (H v).one_mem
  mul_mem' := fun hx hy v => (H v).mul_mem (hx v) (hy v)
  inv_mem' := fun hx v => (H v).inv_mem (hx v)

/-- The subgroup of the adelic cover formed by the images of the restricted families with
components in `H v` at every place `v`: the restricted product of the local subgroups `H v`. -/
def kpAdelicLocalProduct (H : ∀ v, Subgroup (D.localCocycle v).Extension) :
    Subgroup D.cocycle.Extension :=
  (kpRestrictedLocalSubgroup D H).map D.coverMap

/-- The subgroup `G̃_𝔸(S)` of Kazhdan and Patterson (p. 119) for a finite set `S` of places: the
images of the restricted families whose component at every place outside `S` lies in the lifted
level, the lift of `GL_r(𝒪_v)` at the places `v` with `|n|_v = 1` and the trivial group at the
other places. When `S` contains the archimedean places and the places with `|n|_v < 1`, it is the
preimage of `∏_{v ∈ S} GL_r(K_v) × ∏_{v ∉ S} GL_r(𝒪_v)`. -/
def kpPlaceSetCover (S : Finset (KTheory.NumberFieldPlace K)) : Subgroup D.cocycle.Extension := by
  classical
  exact kpAdelicLocalProduct D fun v => if v ∈ S then ⊤ else D.liftedLevel v

/-- The preimage `H̃_v` in the local cover at `v` of the diagonal torus of `GL_r(K_v)`. -/
def kpLocalTorusPreimage (v : KTheory.NumberFieldPlace K) :
    Subgroup (D.localCocycle v).Extension :=
  (GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K v)).range.comap
    (projection (D.localCocycle v))

/-- The preimage `H̃_𝔸` in the adelic cover of the diagonal torus of `GL_r(𝔸_K)`. -/
def kpAdelicTorusPreimage : Subgroup D.cocycle.Extension :=
  (GroupScheme.GeneralLinear.diagonalMatrixUnits (AdeleRing (𝓞 K) K)).range.comap
    (kpNumberFieldAdelicProjection D)

/-- The local subgroups `H v` are those of Kazhdan and Patterson (§II.1) whose restricted product
is `H̃_{*,𝔸}`: every `H v` is a maximal commutative subgroup of the torus preimage `H̃_v`, and for
almost all places `v` it contains the lift of the integral diagonal torus (the elements of the
lifted level over diagonal matrices). -/
def IsKPLocalMaximalAbelianFamily (H : ∀ v, Subgroup (D.localCocycle v).Extension) : Prop :=
  (∀ v, H v ≤ kpLocalTorusPreimage D v) ∧
    (∀ v, ∀ x ∈ H v, ∀ y ∈ H v, x * y = y * x) ∧
    (∀ v (H' : Subgroup (D.localCocycle v).Extension), H v ≤ H' →
      H' ≤ kpLocalTorusPreimage D v → (∀ x ∈ H', ∀ y ∈ H', x * y = y * x) → H' ≤ H v) ∧
    ∀ᶠ v in cofinite, D.liftedLevel v ⊓ kpLocalTorusPreimage D v ≤ H v

/-- The factor `T(S) = ∏_{v ∈ S, v ∤ ∞} (1 + q_v⁻¹)(1 + q_v⁻¹ + q_v⁻²) ⋯ (1 + q_v⁻¹ + ⋯ + q_v^{-(r-1)})`
of the Corrections of Kazhdan and Patterson, `q_v` the absolute norm of the prime of `v`. -/
def kpWhittakerCorrection (r : ℕ) (S : Finset (KTheory.NumberFieldPlace K)) : ℂ :=
  ∏ v ∈ S, Sum.elim
    (fun P : IsDedekindDomain.HeightOneSpectrum (𝓞 K) =>
      ∏ k ∈ Finset.range r, ∑ j ∈ Finset.range (k + 1),
        ((Ideal.absNorm P.asIdeal : ℂ)⁻¹) ^ j)
    (fun _ => 1) v

variable (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension)

/-- The rational diagonal matrices whose image under `σ` lies in `H̃_{n,𝔸} Z̃_𝔸`: the subgroup
`H*_{n,k} Z*_k` of the rational torus `H*_k` of Kazhdan and Patterson (p. 109). -/
def kpRationalPowerCenterTorus : Subgroup (Fin r → Kˣ) :=
  (kpPowerCenterPreimage D c).comap (σ.comp (GroupScheme.GeneralLinear.diagonalMatrixUnits K))

end Subgroups

section Properties

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- `ω_*` is a quasicharacter of `H̃_{*,𝔸}` extending `ω₀` as in Kazhdan and Patterson (p. 109):
it is continuous, equal to `ω` on `H̃_{n,𝔸} Z̃_𝔸`, and trivial on the elements of `H̃_{*,𝔸}` that are
images under `σ` of rational diagonal matrices. -/
def IsKPStarCharacter (Hs : Subgroup D.cocycle.Extension) (hc : kpPowerCenterPreimage D c ≤ Hs)
    (ω : kpPowerCenterPreimage D c →* ℂˣ) (ω' : Hs →* ℂˣ) : Prop :=
  letI := D.adelicTopology
  Continuous ω' ∧
    (∀ m : kpPowerCenterPreimage D c, ω' ⟨m, hc m.2⟩ = ω m) ∧
    ∀ (t : Fin r → Kˣ) (h : Hs),
      (h : D.cocycle.Extension) = σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K t) →
        ω' h = 1

/-- The limit formula of Theorem II.2.2 of Kazhdan and Patterson, as corrected, on the cover given
by `D`, with the lift `σ` of the rational points and the measure `μ` on `𝔸_K`. It is a consequence
of the theorem, which in addition puts the coefficient function in the subspace `U⁰(ω)` of p. 119
cut out by the relations `(*)`; those relations are not asserted here. Let `ω` be an exceptional
quasicharacter of `kpPowerCenterPreimage D c` extending `ε`, with real exponent `λ`, root
characters `χ i j` and their completed L-functions `Λ i j`, let `Eis` and `U` satisfy the defining
properties of the continued Eisenstein series as in `KPExceptionalResidueProperties`, and let `θ` be
a residue of `Eis` at `0` on `𝓕₀(ω)`. Let `H` be a family of local maximal commutative subgroups
of the torus preimages as in `IsKPLocalMaximalAbelianFamily`, with restricted product
`H̃_{*,𝔸} = kpAdelicLocalProduct D H` containing `H̃_{n,𝔸} Z̃_𝔸`, let `ω'` be a quasicharacter of
`H̃_{*,𝔸}` as in `IsKPStarCharacter`, and let `ψ` be a nontrivial continuous character of `𝔸_K`
trivial on `K`. Then there is a function `C` on the cover with
`C(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ C(η)` for `h ∈ H̃_{*,𝔸}` and `η ∈ H̃_𝔸` such that, for every
`f₀ ∈ 𝓕₀(ω)` and every `f` in the space `𝓕_*(ω')` of functions induced from `ω'` with
`f₀(g) = ∑_{t ∈ H*_k / H*_{n,k} Z*_k} f(σ(t) g)` that is a pure tensor (there are functions `F v` on
the local covers, equal to `1` on the lifted levels for almost all `v`, with
`f(x) = ∏_v F v (x_v)` for the image `x` in the adelic cover of every restricted family), the
expression
`T(S)⁻¹ ∑_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} C(η) Λ_S(η, f)` tends to the Whittaker coefficient
`∫_{N(K) \ N(𝔸_K)} θ(n, f₀) ψ̄(n) dn` along the finite sets `S` of places ordered by inclusion,
where `H̃_𝔸(S) = H̃_𝔸 ∩ G̃_𝔸(S)`, `H̃_{*,𝔸}(S) = H̃_{*,𝔸} ∩ G̃_𝔸(S)`, `η` runs through representatives
of the right cosets, and `Λ_S(η, f)` is the Jacquet integral `kpPlaceSetWhittakerIntegral` over the
coordinates of `N(𝔸_K)` in `G̃_𝔸(S)`. -/
def KPThetaWhittakerProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : (Fin r → ℂ) → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set (Fin r → ℂ)),
      (∀ ν : Fin r → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => Eis ν f g) U) →
    ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
      IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ →
    ∀ H : ∀ v, Subgroup (D.localCocycle v).Extension, IsKPLocalMaximalAbelianFamily D H →
    ∀ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hB : kpAdelicLocalProduct D H ≤ borelPreimage (kpNumberFieldAdelicProjection D))
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω ω' →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
    ∃ C : D.cocycle.Extension → ℂ,
      (∀ (h : kpAdelicLocalProduct D H) (η : D.cocycle.Extension),
        η ∈ kpAdelicTorusPreimage D →
        C (h * η) =
          ((ω' h : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D) ⟨h, hB h.2⟩ : ℂ))⁻¹ *
            C η) ∧
      ∀ f₀ ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
      ∀ f ∈ (letI := D.adelicTopology
          borelInducedFunctions (kpNumberFieldAdelicProjection D)
            (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpAdelicLocalProduct D H) hB ω'),
        (∀ g : D.cocycle.Extension,
          f₀ g = ∑' t : (Fin r → Kˣ) ⧸ kpRationalPowerCenterTorus D c σ,
            f (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g)) →
        (∃ F : ∀ v, (D.localCocycle v).Extension → ℂ,
          (∀ᶠ v in cofinite, ∀ k ∈ D.liftedLevel v, F v k = 1) ∧
          ∀ x : D.RestrictedLocalCovers, f (D.coverMap x) = ∏ᶠ v, F v (x v)) →
        Tendsto
          (fun S : Finset (KTheory.NumberFieldPlace K) =>
            (kpWhittakerCorrection r S)⁻¹ *
              ∑ᶠ q : Quotient (QuotientGroup.rightRel
                  ((kpAdelicLocalProduct D H ⊓ kpPlaceSetCover D S).subgroupOf
                    (kpAdelicTorusPreimage D ⊓ kpPlaceSetCover D S))),
                C (Quotient.out q).1 *
                  (letI := D.adelicTopology
                   kpPlaceSetWhittakerIntegral
                    (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ ψ
                    (kpPlaceSetCover D S : Set D.cocycle.Extension) f
                    (Quotient.out q).1))
          atTop
          (𝓝 (letI := D.adelicTopology
            borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
              (θ f₀) 1))

end Properties

/-- The limit formula of Theorem II.2.2 of Kazhdan and Patterson (§II.2, pp. 118–120), as
corrected in their Corrections (1985), without the relations `(*)` on the coefficient function,
for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of
Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`,
and its rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every
injective character `ε : μ_n(K) →* ℂˣ` (the embedding of the coefficients fixed by Kazhdan and
Patterson, §II.1) and every additive Haar measure `μ` on `𝔸_K` with `meas(𝔸_K / K) = 1`, the
cover satisfies `KPThetaWhittakerProperties`. -/
def KPThetaWhittakerStatement : Prop :=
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
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar μ →
    KPThetaWhittakerProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson
