# The terms of a proper Levi subgroup in (10.10) and (10.11)

Source: J. Arthur, *A stable trace formula I. General expansions* (2002), §10,
Proposition 10.3 and its proof, pp. 137–141; §2, pp. 31–32 for the
conventions on `γ_M k`; §8, p. 105 for (8.1).

## Setting

Proposition 10.3 expands the differences `a^{G,E}(γ) - a^{G,E}_ell(γ,S)` and
`b^G(δ) - b^G_ell(δ,S)` as sums over the proper Levi subgroups `M ∈ 𝓛⁰` with
the weights `|W^M_0| |W^G_0|⁻¹`, for a large finite set `S ⊇ V`. The module
describes the summand of one proper Levi subgroup `M` and proves nothing.

The data of `M` are taken from the existing modules:

* `DV : DistributionBasis ζ V TV` and `DS : DistributionBasis ζ S TS` are bases
  for `M` on `V` and on `S`, and `C : CoefficientFamilies DS` holds the
  coefficients of `M` on `S`. Thus `C.aEndEll` is the coefficient
  `a^{M,E}_ell` of (7.3) on `S`, the pairs of `C.proper` with the coefficients
  `C.lower .elliptic` are the terms `ι(M,M') b^{M̃'}_ell(δ'_S)` of the data
  `M' ≠ M`, and `C.bEll h` is `b^M_ell` for quasisplit `M`.
* `J : P.Indexed` for `P : UnramifiedProduct DV DS` (module
  `UnramifiedEllipticCoefficients`) treats every product `γk` and `δℓ` as one
  element of the bases for `S`, and gives the factors `Δ(ℓ,k)`.
* A function `rM` on the bounded classes `K(M^V_S)` stands for
  `r^G_M(k) = J_M(σ^V_S(k), u^V_S)`, and a function `sM` on `J.Stable` stands for
  the function `s^G_M(ℓ)` of Proposition 8.1.

## Definitions

In the namespace `GlobalCentralTorus.UnramifiedProduct.Indexed`:

* `leviTransferred rM ℓ = Σ_k Δ(ℓ,k) rM(k)`, the function `r^G_M(ℓ)` of (8.1).
* `leviEndoscopicCoefficient C rM γ = Σ_{k ∈ K^{V,E}_ell(M,S)} a^{M,E}_ell(γk) r^G_M(k)`,
  with `K^{V,E}_ell(M,S) = J.endoscopicEllipticClasses C`.
* `leviStableCoefficient C h sM δ = Σ_{ℓ ∈ L^V_ell(M,S)} b^M_ell(δℓ) s^G_M(ℓ)`,
  with `L^V_ell(M,S) = J.stableEllipticClasses C`.
* `leviEndoscopicValue rM g δ_S` is `r^G_M(ℓ) g^E(δ)` if `δ_S = δℓ` and `0` if
  `δ_S` is not a product. For `g = f_M` this is Arthur's `r^G_M(δ'_S, f)` at
  the image of `δ'_S` (p. 140).
* `leviDatumSum C unram rM g` is the sum over `M' ∈ 𝓔_ell(M,V)` in (10.13):
  the sum of `ι(M,M') b^{M̃'}_ell(δ'_S) r^G_M(δ'_S, f)` over the pairs
  `(M', δ'_S)` of `C.proper` with `unram M'`, plus, for quasisplit `M`, the sum
  of `b^M_ell(δ_S) r^G_M(δ_S, f)` over the stable basis `DS.Δ` (the datum
  `M' = M`, with `ι(M,M) = 1`). The predicate `unram` marks the data `M'` of
  `C.proper` that lie in `𝓔_ell(M,V)`.

The finite sums are `finsum`s; a `finsum` whose summand has infinite support
is `0`.

For the ambient case `A` of `G` on `V`:

* `LeviInduction.endoscopicTerm I J C rM γ = Σ_μ I.resΓ γ μ ·
  leviEndoscopicCoefficient C rM μ`. This is the term
  `Σ_k a^{M,E}_ell(γ_M k) r^G_M(k)` of `M = I.M` in (10.10): by §2, p. 32,
  `γ_M k` is a finite linear combination of products `μk`, with the coordinates
  `I.resΓ γ μ` of the adjoint restriction (module `OrbitalDomains`).
* `OrbitalLevis.stableTerm L i J C h sM δ` is `Σ_ν (L.levi i).resΔ δ ν ·
  leviStableCoefficient C h sM ν` if `δ ∈ L.Δ` and `0` otherwise. This is the
  term of `M` in (10.11). The set `L.Δ` is `Δ(G,V,ζ)`; (10.11) asserts that
  `b^G(δ) - b^G_ell(δ,S)` vanishes off this set.

Neither term contains the weight `|W^M_0| |W^G_0|⁻¹`.

## The statement

`LeviEndoscopicRegroupingStatement` is the last step of the calculation of
(10.13) on pp. 140–141, for one Levi subgroup `M`, with `G` in the statement
standing for `M` and `g` for `f_M`:

`leviDatumSum C unram rM g = Σ_γ leviEndoscopicCoefficient C rM γ · g_M(γ)`,

that is, `Σ_{M' ∈ 𝓔_ell(M,V)} ι(M,M') Σ_{δ'_S} b^{M̃'}_ell(δ'_S) r^G_M(δ'_S, f)
= Σ_{γ, k} a^{M,E}_ell(γk) r^G_M(k) f_M(γ)`.

Arthur's argument and the hypotheses that carry it:

1. The sum over `M'` may be taken over `𝓔_ell(M,S)`, since by Proposition 8.1
   `r^G_M(ℓ)` vanishes for `M'` in the complement of `𝓔_ell(M,V)`. The
   hypothesis is this vanishing at every image `δℓ` of an element of an
   auxiliary group of a datum with `¬ unram`. When `leviTransferred rM` is the
   function `transferred` of an `UnramifiedLeviSystem`, items 4 and 5 of
   `UnramifiedLeviTransferStatement` give this vanishing for a datum that
   ramifies at a place of `S ∖ V` and has a local model.
2. `r^G_M(δ'_S, f) = Σ_{γ_S} Δ_M(δ'_S, γ_S) r^G_M(γ_S, f)` follows from (8.1)
   and the definitions. The hypotheses are the product form of the transfer
   coefficients, `Δ(δℓ, γk) = Δ(δ,γ) Δ(ℓ,k)` (`DistributionBasis.transfer`
   on `S` and on `V`, `J.transferRow`), and the vanishing of the transfer
   coefficients at products of an element that is not a product.
3. The definition (7.3) of `a^{M,E}_ell` is `C.aEndEll`. For quasisplit `M`
   its term `M' = M` runs over the whole extended basis; Global Theorem 1(b)
   for `M` on `S` reduces it to the stable basis. The hypotheses are Global
   Theorem 1(b) on the admissible elements of `Δ^E_ell(M,S,ζ) = C.ΔEell`, in
   the form of the second part of `CoefficientFamilies.EllipticComparison`,
   the support conditions `C.EllipticInputs`, and the largeness of `S`: an
   element `δℓ` of `C.ΔEell` with `r^G_M(ℓ) g^E(δ) ≠ 0` is admissible.
4. The sum over `k ∈ K^{V,E}_ell(M,S)` agrees with the sum over all bounded
   classes because `a^{M,E}_ell` vanishes off `Γ^E_ell(M,S,ζ) = C.ΓEell`. This
   follows from `C.EllipticInputs` and the definition (7.3).
5. The three expansions, over the products `γk`, over the pairs of
   `C.proper` and over the extended basis for `S`, are assumed to have
   finitely many nonzero terms. Arthur obtains this from the bounded support
   of `f` and the discreteness of the elliptic sets.

Arthur then concludes that (10.13) equals `I^{E,0}_orb(f,S)`, whose term for
`M` is the right side above with `g = f_M`.
