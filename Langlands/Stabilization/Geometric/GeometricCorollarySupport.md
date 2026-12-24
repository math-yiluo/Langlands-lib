# Global Theorem 1 implies Global Theorem 1′, with the support of products

Source: J. Arthur, *A stable trace formula I. General expansions* (2002), §2,
the products `γ × k` and (2.8) (pp. 31–32); §8, (8.4)–(8.7) (pp. 108–109);
§10, Proposition 10.3 and Corollary 10.4 (pp. 137–141).

## Relation to `GeometricCorollaryStatement`

`GeometricCorollaryStatement` (module `GeometricCorollary`) is Arthur's
Corollary 10.4 together with the corresponding assertions on forms and their
parts. Its inputs `OrbitalLevis.OrdinaryData.ComparisonInputs` contain two
largeness fields. `largeΓ` asks that for each `γ` in `Γ^E(G,V,ζ)` and all
sufficiently large `S`, every product `γ × k` in `Γ^E_ell(G,S,ζ)` is
admissible, and likewise every product `μ × k` in `Γ^E_ell(M,S,ζ)` for each
proper Levi subgroup `M` and each `μ` occurring in the restriction `γ_M`.
`largeΔ` asks that for each `δ` in `Δ^E(G,V,ζ)` and all sufficiently large `S`,
every product `δ × ℓ` in `Δ^E_ell(G,S,ζ)` is admissible.

In Arthur's text this admissibility comes from the choice of `S`: it must be
large relative to the semisimple part of the element on `V` (STF I, p. 28 and
Lemma 2.1). `γ × k` has semisimple part `γ_s × k_s`, whose components at the
places of `V` are those of `γ`. `ProductAdmissibilityStatement` (module
`ProductAdmissibility`) states that the conclusions of `largeΓ` and `largeΔ`
follow from this description, which is
`CoefficientCase.Enlargement.ProductSupport` at all large `S`, together with
the finiteness hypothesis `DistributionBasis.WeylFinite` and the restriction
laws. The present module states the corollary with that
restriction property in place of the two largeness fields.

## Definitions

* `OrbitalLevis.OrdinaryData.SupportInputs O Vram Vfund` has the fields `sM`,
  `quasi`, `variation`, `discrete`, `level` and `global` of
  `OrdinaryData.ComparisonInputs O Vram Vfund`, with the same types. In place of
  `largeΓ` and `largeΔ` it has one field `support`: for all sufficiently large
  `S ⊇ V`, `ProductSupport` holds for the enlargement `(O.X S h).full` of the
  group and for the enlargement `(O.X S h).sub j` of every proper Levi subgroup
  in the family. `ProductSupport` says that every point of the semisimple class
  of `γ × k` restricts on `V` to a point of the semisimple class of `γ`, and every
  point of a semisimple class in the transfer row of `δ × ℓ` restricts on `V` to
  a point of a semisimple class in the transfer row of `δ`.
* `OrdinaryData.SupportInputs.FormulasOnParts H` is the proposition
  `OrdinaryData.FormulasOnParts` with the same body, for these inputs. For each
  semisimple part `p` of `V` and all sufficiently large `S`, the endoscopic
  coefficient formula holds at every index `⟨p, j⟩` of `L.ΓE`. In the
  quasi-split case the stable coefficient formula also holds at every index
  `⟨p, d⟩` of `L.ΔE`, with the smaller stable coefficients `H.sM`. The inputs
  enter only through `sM` and `quasi`.

## Statement

`GeometricCorollarySupportStatement` has the hypotheses and conclusions of
`GeometricCorollaryStatement`, with `SupportInputs` in place of
`ComparisonInputs`. Assume `EndoscopicLevelFormsStatement`. Let `C` be a
coefficient system over a number field `F` with the support hypotheses
`CoefficientSystem.Inputs`, and let `b` be a solution of its recursion. Let `L`
and `O` be the Levi families and ordinary data at each setting, with the
induction-transfer compatibility `OrbitalLevis.InductionTransfer` between each
setting and its proper auxiliary settings. Fix a setting `i` and finite sets
`Vram`, `Vfund` with `Vram ∪ Vfund ⊆ V`. Then for every
`H : (O i).SupportInputs Vram Vfund`:

* `H.FormulasOnParts` holds;
* `OrbitalLevis.OrbitalComparison` holds for `L i`;
* the invariant and endoscopic orbital forms agree (`FormsAgree .orbital`);
* in the quasi-split case the residual orbital form is stable
  (`ResidualStable .orbital`);
* `OrbitalLevis.PartComparison` holds on every semisimple part.

## Hypotheses that remain

The two hypotheses of `ProductAdmissibilityStatement` beyond the restriction
laws behave differently.

* `DistributionBasis.WeylFinite` holds for every distribution basis, so it is
  not a hypothesis here. Each semisimple class of a basis is a member of
  `GlobalCentralTorus.Character.semisimpleClasses`. It is therefore an orbit
  `GlobalCentralTorus.orbit` of conjugates of central translates of one
  element. On such an orbit the Weyl tuple is constant
  (`GlobalCentralTorus.weylTuple_image_orbit`, module
  `Descent.OrbitAdmissibility`).
* `ProductSupport` is kept as the field `support`. The structure
  `GlobalCentralTorus.UnramifiedProduct.Indexed` determines the product
  `γ × k` only through its values on product tests `f ⊗ g`, by
  `(γ × k)(f ⊗ g) = γ(f) σ^V_S(k)(g)`. It does not relate the semisimple class
  that the basis on `S` attaches to `γ × k` to the semisimple class of `γ`, and
  the same holds for `δ × ℓ`. The field records Arthur's description of the
  support of the products on p. 31.

This file states the theorem and does not prove it.
