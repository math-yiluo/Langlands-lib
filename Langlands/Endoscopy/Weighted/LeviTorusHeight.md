# Height data built on a Levi torus

This file builds a `TwistedHeightData` from a Levi torus
`V : LeviTorus Rr m δ θ` (module
`Langlands.Endoscopy.Weighted.CentralizerRealization`), a reductive model
\(\mathcal G\) of \(G\) and a reductive model \(\mathcal M\) of the Levi
subgroup \(M\) with \(\mathcal M(\mathcal O)=M(F)\cap\mathcal G(\mathcal O)\).
It is the construction that Waldspurger, *À propos du lemme fondamental
pondéré tordu*, Math. Ann. 343 (2009), §4.3, pp. 142–144, uses without comment
when he takes the Iwasawa height \(H_{\tilde M}\) of a twisted Levi subgroup
with respect to a hyperspecial maximal compact subgroup: the space of the
height is the real cocharacter space of the torus \(A_{\tilde M}\), the
pairing and projection are those of `Langlands.Endoscopy.Weighted.LeviTorusPairing`,
and the unipotent subgroups are the unipotent radicals `chamberUnipotent` of
the parabolic subgroups with Levi component \(M\)
(`Langlands.Endoscopy.Weighted.LeviTorusUnipotent`). The only deep input is the
Iwasawa decomposition with its integrality, taken as the hypothesis
`GroupScheme.LeviCocharacterIwasawaStatement` (module
`Langlands.GroupScheme.IntegralModel.LeviCocharacterIwasawa`); this file does
not prove that statement.

## Lattice duality

- `eq_zero_of_latticePairing_eq_zero`: a character of a split torus that pairs
  to zero with every cocharacter is zero. This is the injectivity half of the
  perfect pairing `IsSplitTorus.isPerfPair_latticePairing`.

## Connectedness from a reductive model

- `connectedSpace_of_isReductive_model`: a group \(H\) over the local field
  \(F\) with an integral model whose group scheme over \(\mathcal O\) is
  reductive is connected. The generic fibre of the model is a connected
  reductive group by `IsReductive.isConnectedReductive_baseChange` (module
  `Langlands.GroupScheme.Reductive.BaseChange`), and the isomorphism
  `genericIso` of the model identifies it with \(H\), so the underlying spaces
  are homeomorphic (`Scheme.Hom.homeomorph`).

## Regular cocharacters of a Levi torus

In namespace `LeviTorus`, for `V : LeviTorus Rr m δ θ`:

- `isGenericCocharacter_of_isRegular`: if `ν` is a cocharacter of `V.torus`
  whose vector `Rr.vector (ν ≫ V.f)` is regular in the subtorus space
  `Rr.subtorusSpace V.f` (it lies on no wall of a restricted root), then `ν`
  pairs nontrivially with every relative root of `V.torus` in \(G\)
  (`IsGenericCocharacter`). Proof: a relative root \(\alpha\) has a nonzero
  weight space, which by `weightSpace_comp_eq_iSup` is the sum of the weight
  spaces of the characters \(\chi\) of \(A_0\) restricting to \(\alpha\); one
  of them is nonzero, so \(\chi\) is a relative root of \(A_0\) and is
  realized by a root \(\beta\in R\) (`RootRealization.exists_root_vector_of_mem_relativeRoots`),
  with \(\langle\alpha,\zeta\rangle=\langle\chi,\zeta\circ f\rangle=
  (\beta,\text{vector}(\zeta\circ f))\) for every cocharacter \(\zeta\) of
  the torus. If \(\langle\alpha,\nu\rangle=0\), regularity forces the
  orthogonal projection of \(\beta\) onto the subtorus space to vanish, so
  \(\beta\) is orthogonal to every vector \(\text{vector}(\zeta\circ f)\),
  \(\alpha\) pairs to zero with every cocharacter, and \(\alpha=0\) by
  `eq_zero_of_latticePairing_eq_zero`, which contradicts \(\alpha\) being a
  root.
- `dynamicCentralizer_isRepresentedBy`: for such a regular `ν`, and \(G\)
  smooth, locally of finite type and connected, the dynamic centralizer of
  the cocharacter \(\nu\circ f\) of \(G\) is represented by `m`, that is,
  \(Z_G(\nu)=M\). Proof: by `IsSplitTorus.dynamicCentralizer_eq_torusCentralizer`
  (module `Langlands.GroupScheme.Rational.SplitTorusCentralizerReduction`)
  the dynamic centralizer of a generic cocharacter equals the centralizer of
  the whole torus, which is represented by `m` by the field
  `LeviTorus.centralizer`.
- `groupHom_comp_fM_comp`: the cocharacter \(\nu\circ f_M\) of \(M\) followed
  by `m` is the cocharacter \(\nu\circ f\) of \(G\) followed by `i`, from the
  field `LeviTorus.inLevi`.

## The Iwasawa decomposition at each chamber

`LeviTorus.factor_and_integral` takes `LeviCocharacterIwasawaStatement`, the
models \(\mathcal G\), \(\mathcal M\) with reductive group schemes, a
homomorphism of models over `m` and
\(\mathcal G(\mathcal O)\cap M(F)=\mathcal M(\mathcal O)\), and a parabolic
`S ∈ parabolics R (Rr.subtorusSpace V.f)`. It proves:

1. every \(g\in G(F)\) is \(u\,m(x)\,k\) with \(x\in M(F)\),
   \(u\in\) `Rr.chamberUnipotent V.f S` and \(k\in\mathcal G(\mathcal O)\);
2. if \(u\in\) `Rr.chamberUnipotent V.f S`, \(x\in M(F)\) and
   \(u\,m(x)\in\mathcal G(\mathcal O)\), then \(x\in\mathcal M(\mathcal O)\).

Proof: `RootRealization.exists_chamberUnipotent_eq` gives a cocharacter \(\nu\)
of the torus, regular in the subtorus space, with
`Rr.chamberUnipotent V.f S` equal to the rational points of the dynamic
unipotent subgroup of \(\nu\circ f\). By `dynamicCentralizer_isRepresentedBy`
the centralizer of the cocharacter \(\nu\circ f_M\) of \(M\), pushed to \(G\)
by `m`, is represented by `m`, so `LeviCocharacterIwasawaStatement` applies to
it; `groupHom_comp_fM_comp` identifies its unipotent subgroup with
`chamberUnipotent`.

## The height data

`LeviTorus.heightData`, for \(G\) and \(M\) affine and \(G\) smooth, locally
of finite type and connected, takes moreover a twisted space `B` with unit `U`
such that `U.K` is \(\mathcal G(\mathcal O)\) and
\(m(\theta x)=\mathrm{ad}(\text{origin})(m(x))\). Its fields are:

| field | value |
|---|---|
| `ambient`, `levi`, `redG`, `redM` | \(\mathcal G\), \(\mathcal M\) and their reductivity |
| `level`, `levelM` | the hypotheses on `U.K` and on \(\mathcal M(\mathcal O)\) |
| `embedM`, `injective` | `rationalPoints.map m`, injective since `m` is a monomorphism (first part of `LeviTorus.centralizer`) |
| `θ`, `twist` | the automorphism `θ` and the twist hypothesis |
| `project`, `pair`, `separates`, `evaluate` | `V.project`, `V.pair`, `V.pair_separates`, `V.pair_project` |
| `N`, `normalizes` | `Rr.chamberUnipotent V.f` and `V.conj_mem_chamberUnipotent` |
| `factor`, `integral` | the two parts of `factor_and_integral` |

The construction serves both groups of the descent of weights: the twisted
group \(\tilde G\) with its Levi subgroup \(\tilde M\), and the connected
centralizer with the identity automorphism.
