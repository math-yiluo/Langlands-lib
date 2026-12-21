import Langlands.Stabilization.Geometric.UnramifiedProduct
import Langlands.Stabilization.Geometric.CoefficientFamilies

/-!
# Elliptic coefficients on a large set of places

Let `V ⊆ S` be finite sets of places and `P : UnramifiedProduct DV DS` the products of basis
elements for `V` with bounded classes `k ∈ K(G^V_S)`. Following J. Arthur, *A stable trace
formula I. General expansions* (2002), §8, pp. 108–109, the term with `M = G` of the geometric
coefficients (2.8) is

`a^G_ell(γ, S) = Σ_{k ∈ K^V_ell(G,S)} a^G_ell(γk) r^G(k)`                       (8.4)

with `r^G(k)` the orbital integral of the unit `u^V_S` over `k`, and its endoscopic and stable
analogues are

`a^{G,E}_ell(γ, S) = Σ_{k ∈ K^{V,E}_ell(G,S)} a^{G,E}_ell(γk) r^G(k)`,          (8.6)
`b^G_ell(δ, S) = Σ_{ℓ ∈ L^{V,E}_ell(G,S)} b^G_ell(δℓ) r^G(ℓ)`.                  (8.7)

In these formulas Arthur treats each product `γk`, `δℓ` as a single element of the basis for `S`.
`UnramifiedProduct.Indexed` records this convention, the bounded elements `ℓ ∈ L^E(G^V_S)`, their
distributions `σ^V_S(ℓ)` and the expansion `σ^V_S(ℓ) = Σ_k Δ(ℓ,k) σ^V_S(k)` (STF I, p. 104).
The coefficients are `Indexed.aEllS`, `Indexed.aEndEllS` and `Indexed.bEllS`, and the linear
form (8.5) is `Indexed.ellipticForm`.
-/

noncomputable section

open Langlands.Global

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}

namespace GlobalCentralTorus.UnramifiedProduct

variable {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}

/-- Arthur's single-index convention for products, with stable bounded classes.

* `product`, `pair_eq`, `product_injective`: every product `e × k` is a single element
  `product e k` of the basis for `S`, and distinct pairs give distinct elements.
* `Stable`, `stableClasses`: an index set for Arthur's set `L^E(G^V_S)` of bounded elements of
  the extended endoscopic basis of `G^V_S`, and its subset `L(G^V_S)` of stable bounded elements.
* `stableOrbital`, `transferRow`, `transfer_law`: the distribution `σ^V_S(ℓ)` on the tests of
  `G^V_S` and the finitely many coefficients `Δ(ℓ,k)` (the normalized transfer factors
  `Δ_{K^V_S}(ℓ,k)`) with `σ^V_S(ℓ) = Σ_k Δ(ℓ,k) σ^V_S(k)`.
* `productE`, `productE_apply`, `productE_injective`: the product `δℓ` of an element of the
  extended endoscopic basis for `V` with `ℓ`, a single element of the extended endoscopic basis
  for `S`, characterized on product tests by `(f ⊗ g)^E(δℓ) = f^E(δ) σ^V_S(ℓ)(g)`. -/
structure Indexed (P : UnramifiedProduct DV DS) where
  product : DV.Γ → Z.unramifiedClasses V S → DS.Γ
  pair_eq : ∀ (e : DV.Γ) (k : Z.unramifiedClasses V S),
    P.pair e k = Finsupp.single (product e k) 1
  product_injective : Function.Injective fun x : DV.Γ × Z.unramifiedClasses V S =>
    product x.1 x.2
  Stable : Type u
  stableClasses : Set Stable
  stableOrbital : Stable → P.tests →ₗ[ℂ] ℂ
  transferRow : Stable → (Z.unramifiedClasses V S →₀ ℂ)
  transfer_law : ∀ (l : Stable) (g : P.tests),
    stableOrbital l g = (transferRow l).sum fun k a => a * P.orbital k g
  productE : DV.ΔE → Stable → DS.ΔE
  productE_apply : ∀ (d : DV.ΔE) (l : Stable) (f : TV.space) (g : P.tests),
    DS.endoscopic (productE d l) (P.tensor f g) = DV.endoscopic d f * stableOrbital l g
  productE_injective : Function.Injective fun x : DV.ΔE × Stable => productE x.1 x.2

/-- The unramified orbital integral `r^G(k) = σ^V_S(k)(u)` of a test `u` on `G^V_S`. For `u` the
unit `u^V_S` of the unramified Hecke algebra this is Arthur's `r^G(k) = J_G(σ^V_S(k), u^V_S)`
(STF I, §2, p. 31, with `M = G`). -/
def unramifiedOrbital (P : UnramifiedProduct DV DS) (u : P.tests)
    (k : Z.unramifiedClasses V S) : ℂ :=
  P.orbital k u

namespace Indexed

variable {P : UnramifiedProduct DV DS} (I : P.Indexed)

/-- The function `r^G(ℓ) = σ^V_S(ℓ)(u) = Σ_k Δ(ℓ,k) r^G(k)` on `L^E(G^V_S)`, Arthur's (8.1)
with `M = G` (STF I, p. 105). -/
def stableUnramifiedOrbital (u : P.tests) (l : I.Stable) : ℂ :=
  I.stableOrbital l u

variable (C : CoefficientFamilies.{u,v,w,r} DS)

/-- Arthur's set `K^{V,E}_ell(G,S)`: the bounded classes `k` such that `γk` lies in the extended
elliptic set `Γ^E_ell(G,S,ζ)` for some `γ`. -/
def endoscopicEllipticClasses : Set (Z.unramifiedClasses V S) :=
  {k | ∃ e : DV.Γ, I.product e k ∈ C.ΓEell}

/-- Arthur's set `L^{V,E}_ell(G,S)`: the classes `ℓ` such that `δℓ` lies in the extended
elliptic set `Δ^E_ell(G,S,ζ)` for some `δ`. -/
def endoscopicStableClasses : Set I.Stable :=
  {l | ∃ d : DV.ΔE, I.productE d l ∈ C.ΔEell}

/-- Arthur's set `L^V_ell(G,S)`: the intersection of `L^{V,E}_ell(G,S)` with `L(G^V_S)`. -/
def stableEllipticClasses : Set I.Stable :=
  I.endoscopicStableClasses C ∩ I.stableClasses

/-- The coefficient (8.4): `a^G_ell(γ, S) = Σ_{k ∈ K^V_ell(G,S)} a^G_ell(γk) r^G(k)`. -/
def aEllS (u : P.tests) (e : DV.Γ) : ℂ :=
  ∑ᶠ k ∈ P.ellipticClasses, C.aEll (I.product e k) * P.unramifiedOrbital u k

/-- The linear form (8.5): `I_ell(f, S) = Σ_{γ ∈ Γ_ell(G,V,ζ)} a^G_ell(γ, S) f_G(γ)`. -/
def ellipticForm (u : P.tests) (f : TV.space) : ℂ :=
  ∑ᶠ e ∈ DV.Γell, I.aEllS C u e * DV.invariant e f

/-- The coefficient (8.6): `a^{G,E}_ell(γ, S) = Σ_{k ∈ K^{V,E}_ell(G,S)} a^{G,E}_ell(γk) r^G(k)`. -/
def aEndEllS (u : P.tests) (e : DV.Γ) : ℂ :=
  ∑ᶠ k ∈ I.endoscopicEllipticClasses C, C.aEndEll (I.product e k) * P.unramifiedOrbital u k

/-- The coefficient (8.7), for quasisplit `G`:
`b^G_ell(δ, S) = Σ_{ℓ ∈ L^{V,E}_ell(G,S)} b^G_ell(δℓ) r^G(ℓ)`. -/
def bEllS (h : G.toMultipleGroup.IsQuasiSplit) (u : P.tests) (d : DV.ΔE) : ℂ :=
  ∑ᶠ l ∈ I.endoscopicStableClasses C, C.bEll h (I.productE d l) * I.stableUnramifiedOrbital u l

end Indexed

end GlobalCentralTorus.UnramifiedProduct

end Langlands.Stabilization.Geometric
