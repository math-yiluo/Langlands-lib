import Langlands.Stabilization.Geometric.UnramifiedEllipticCoefficients

/-!
# The elliptic expansions on a large set of places

J. Arthur, *A stable trace formula I. General expansions* (2002), §8, pp. 109–110, derives

`I^E_ell(f, S) = Σ_{γ ∈ Γ^E_ell(G,V,ζ)} a^{G,E}_ell(γ, S) f_G(γ)`,                  (8.8)
`S^G_ell(f, S) = Σ_{δ ∈ Δ^E_ell(G,V,ζ)} b^G_ell(δ, S) f^E_G(δ)`                     (8.9)

from `I^E_ell(f, S) = I^E_ell(ḟ_S)` and `S^G_ell(f, S) = S^G_ell(ḟ_S)`, where `ḟ_S = f u^V_S`,
and from the expansions of `I^E_ell(ḟ_S)` and `S^G_ell(ḟ_S)` over `Γ^E_ell(G,S,ζ)` and
`Δ^E_ell(G,S,ζ)`. `EndoscopicEllipticRegroupingStatement` and `StableEllipticRegroupingStatement`
state the second step: at `ḟ_S = P.tensor f u` the expansions over the basis for `S` regroup into
the right sides of (8.8) and (8.9). The sums on the right may run over any set containing the
basis elements `γ` (resp. `δ`) with `γk ∈ Γ^E_ell(G,S,ζ)` (resp. `δℓ ∈ Δ^E_ell(G,S,ζ)`) for some
`k` (resp. `ℓ`).
-/

noncomputable section

open Langlands.Global

universe u v w r

namespace Langlands.Stabilization.Geometric

namespace GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F}
    {Z : GlobalCentralTorus G} {ζ : Z.Character} [DecidableEq (Place F)]
    {V S : Finset (Place F)} {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : UnramifiedProduct DV DS} (I : P.Indexed) (C : CoefficientFamilies.{u,v,w,r} DS)

/-- The elements `γ` of the basis for `V` such that `γk` lies in `Γ^E_ell(G,S,ζ)` for some
bounded class `k`. -/
def ellipticPreimage : Set DV.Γ :=
  {e | ∃ k, I.product e k ∈ C.ΓEell}

/-- The elements `δ` of the extended endoscopic basis for `V` such that `δℓ` lies in
`Δ^E_ell(G,S,ζ)` for some `ℓ ∈ L^E(G^V_S)`. -/
def stablePreimage : Set DV.ΔE :=
  {d | ∃ l, I.productE d l ∈ C.ΔEell}

end GlobalCentralTorus.UnramifiedProduct.Indexed

/-- Regrouping of the endoscopic elliptic expansion at `ḟ_S = f ⊗ u` (STF I, (8.8)).

Suppose that `a^{G,E}_ell` vanishes off `Γ^E_ell(G,S,ζ)`. Then `a^{G,E}_ell(γ, S)` vanishes
unless `γk ∈ Γ^E_ell(G,S,ζ)` for some `k`. Suppose further:
* every orbital class in `Γ^E_ell(G,S,ζ)` that meets the support of `ḟ_S` is a product class
  `c × k`;
* every nonorbital element of `Γ^E_ell(G,S,ζ)` that is not a product vanishes at `ḟ_S`;
* the expansion `Σ_{γ' ∈ Γ^E_ell(G,S,ζ)} a^{G,E}_ell(γ') ḟ_{S,G}(γ')` has finitely many nonzero
  terms.
Then this expansion equals `Σ_{γ ∈ E} a^{G,E}_ell(γ, S) f_G(γ)` for every set `E` that contains
`ellipticPreimage`. -/
def EndoscopicEllipticRegroupingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : GlobalCentralTorus.UnramifiedProduct DV DS} (I : P.Indexed)
    (C : CoefficientFamilies.{u,v,w,r} DS),
    (∀ e, C.aEndEll e ≠ 0 → e ∈ C.ΓEell) →
    (∀ (u : P.tests) (e : DV.Γ), I.aEndEllS C u e ≠ 0 → e ∈ I.ellipticPreimage C) ∧
    ∀ (u : P.tests) (f : TV.space),
      (∀ c' : ζ.OrbitalClass S, DS.orbital c' ∈ C.ΓEell →
        ¬ Disjoint (TS.support (P.tensor f u)) c'.val → ∃ c k, c' = P.productClass c k) →
      (∀ e' ∈ C.ΓEell, e' ∉ Set.range DS.orbital → (∀ e k, I.product e k ≠ e') →
        DS.invariant e' (P.tensor f u) = 0) →
      {e' | e' ∈ C.ΓEell ∧ C.aEndEll e' * DS.invariant e' (P.tensor f u) ≠ 0}.Finite →
      ∀ E : Set DV.Γ, I.ellipticPreimage C ⊆ E →
        ∑ᶠ e' ∈ C.ΓEell, C.aEndEll e' * DS.invariant e' (P.tensor f u) =
          ∑ᶠ e ∈ E, I.aEndEllS C u e * DV.invariant e f

/-- Regrouping of the stable elliptic expansion at `ḟ_S = f ⊗ u`, for quasisplit `G`
(STF I, (8.9)).

Suppose that `b^G_ell` vanishes off `Δ^E_ell(G,S,ζ)`. Then `b^G_ell(δ, S)` vanishes unless
`δℓ ∈ Δ^E_ell(G,S,ζ)` for some `ℓ`. Suppose further that every element of `Δ^E_ell(G,S,ζ)`
that is not a product `δℓ` vanishes at `ḟ_S`, and that the expansion
`Σ_{δ' ∈ Δ^E_ell(G,S,ζ)} b^G_ell(δ') ḟ^E_{S,G}(δ')` has finitely many nonzero terms. Then this
expansion equals `Σ_{δ ∈ D} b^G_ell(δ, S) f^E_G(δ)` for every set `D` that contains
`stablePreimage`. -/
def StableEllipticRegroupingStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {ζ : Z.Character} [DecidableEq (Place F)] {V S : Finset (Place F)}
    {TV : GeometricTests ζ V} {DV : DistributionBasis ζ V TV}
    {TS : GeometricTests ζ S} {DS : DistributionBasis ζ S TS}
    {P : GlobalCentralTorus.UnramifiedProduct DV DS} (I : P.Indexed)
    (C : CoefficientFamilies.{u,v,w,r} DS) (h : G.toMultipleGroup.IsQuasiSplit),
    (∀ d, C.bEll h d ≠ 0 → d ∈ C.ΔEell) →
    (∀ (u : P.tests) (d : DV.ΔE), I.bEllS C h u d ≠ 0 → d ∈ I.stablePreimage C) ∧
    ∀ (u : P.tests) (f : TV.space),
      (∀ d' ∈ C.ΔEell, (∀ d l, I.productE d l ≠ d') → DS.endoscopic d' (P.tensor f u) = 0) →
      {d' | d' ∈ C.ΔEell ∧ C.bEll h d' * DS.endoscopic d' (P.tensor f u) ≠ 0}.Finite →
      ∀ D : Set DV.ΔE, I.stablePreimage C ⊆ D →
        ∑ᶠ d' ∈ C.ΔEell, C.bEll h d' * DS.endoscopic d' (P.tensor f u) =
          ∑ᶠ d ∈ D, I.bEllS C h u d * DV.endoscopic d f

/-- Both regroupings, (8.8) and (8.9). -/
def EllipticExpansionRegroupingStatement : Prop :=
  EndoscopicEllipticRegroupingStatement.{u,v,w,r} ∧ StableEllipticRegroupingStatement.{u,v,w,r}

end Langlands.Stabilization.Geometric
