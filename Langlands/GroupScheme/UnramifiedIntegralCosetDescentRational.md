# Unramified integral coset descent on rational points of the base change

This module restates the Library's unramified integral coset descent
(`unramifiedIntegralCosetDescent`, module
`Langlands.GroupScheme.UnramifiedIntegralCosetDescent`) on the carriers on which
Moy–Prasad groups over the maximal unramified extension are defined, and names
the property it gives as a predicate on subgroups. It adds no new mathematics:
it is a change of carrier.

## Definition

For fields \(k\subseteq L\) (`[Algebra k L]`), a group scheme \(G\) over
`Spec k` and a subgroup \(H\) of the rational points
\(G(L)\) = `rationalPoints (baseChanged k L G)` of the base change \(G_L\),
`HasRationalCosetRepresentatives k L G H` is the proposition: for every
\(g\in G(L)\) such that \(g^{-1}\sigma(g)\in H\) for every
\(\sigma\in\operatorname{Aut}(L/k)\), where \(\sigma(g)\) is
`rationalConjugate k L G σ g`, there is \(h\in H\) such that \(gh\) lies in
the range of `rationalExtend k L G : G(k) → G(L)`.

When \(H\) is stable under \(\operatorname{Aut}(L/k)\), the condition
\(g^{-1}\sigma(g)\in H\) says that \(\sigma\) fixes the coset \(gH\), so the
predicate says that every \(\operatorname{Aut}(L/k)\)-fixed coset of \(H\)
contains a point of \(G(k)\): the map \(G(k)\to (G(L)/H)^{\operatorname{Aut}(L/k)}\)
is surjective. The predicate itself asks nothing of \(H\) beyond being a
subgroup.

## Statements

Let \(F\) be a nonarchimedean local field, \(K\) = `inertiaFixedField F` its
maximal unramified extension, and \(G\) a group scheme over \(F\) whose structure
morphism is affine and locally of finite type. Let \(M\) : `IntegralModel 𝒪[F] F G`
be smooth over \(\mathcal O_F\) (`M.IsSmooth`) with connected special fibre: the
base change of `M.group` along `Spec.algebraMap 𝒪[F] 𝓀[F]` has a connected
underlying space. Write \(M(\mathcal O_K)\) for
`M.baseChangeUnramified.integralPoints`, a subgroup of
\(G(K)\) = `rationalPoints (baseChanged F (inertiaFixedField F) G)`.

- `IntegralModel.exists_mem_baseChangeUnramified_integralPoints_mul_mem_range`
  states: if \(g\in G(K)\) satisfies \(g^{-1}\sigma(g)\in M(\mathcal O_K)\) for
  every \(\sigma\in\operatorname{Aut}(K/F)\) (action `rationalConjugate`), then
  there is \(h\in M(\mathcal O_K)\) such that \(gh\) lies in the range of
  `rationalExtend F (inertiaFixedField F) G : G(F) → G(K)`.
- `IntegralModel.hasRationalCosetRepresentatives_baseChangeUnramified` states
  the same in terms of the predicate:
  `HasRationalCosetRepresentatives F (inertiaFixedField F) G M.baseChangeUnramified.integralPoints`.

In cohomological terms, the integral cocycle \(\sigma\mapsto g^{-1}\sigma(g)\) is
the coboundary \(\sigma\mapsto h\,\sigma(h)^{-1}\) of an integral point, so the
coset \(g\,M(\mathcal O_K)\), which is stable under \(\operatorname{Aut}(K/F)\),
contains a point of \(G(F)\).

Only the special fibre of \(M\) is assumed connected; the generic fibre \(G\)
may be disconnected.

## Proof

The Library's `unramifiedIntegralCosetDescent` proves the same fact for points
of \(G\) with coefficients in \(K\) (`G.affinePoints`), the coefficient
conjugation `GaloisPoint.conjugate`, the predicate
`IntegralModel.HasIntegralCoordinates` and the coefficient extension from
\(F\) to \(K\). The proof of
`exists_mem_baseChangeUnramified_integralPoints_mul_mem_range` transports along
the group isomorphism `baseChangeCoeffEquiv F K G` between \(G_K(K)\) and the
\(K\)-points of \(G\):

- `IntegralModel.mem_baseChangeUnramified_integralPoints_iff` (module
  `Langlands.GroupScheme.LocalUnramifiedTwistDescent`) identifies
  \(M(\mathcal O_K)\) with the points having integral coordinates;
- `baseChangeCoeffEquiv_rationalConjugate` and
  `baseChangeCoeffEquiv_rationalExtend` (module
  `Langlands.GroupScheme.GaloisPointRational`) identify `rationalConjugate`
  with `GaloisPoint.conjugate` and `rationalExtend` with the coefficient
  extension.

The hypothesis is transported to the \(K\)-points, the Library theorem gives
\(g_0\in G(F)\) and an integral \(h\) with \((g_0)_K = gh\) there, and the
correction is pulled back through the inverse isomorphism. The instance
`IsAffine G.X.left`, which the Library theorem assumes, follows from the
affineness of the structure morphism by `isAffine_of_isAffineHom`.

`hasRationalCosetRepresentatives_baseChangeUnramified` applies the theorem to
each \(g\), unfolding the definition.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma 8.1.4
(printed p. 285, PDF p. 316): for a smooth affine group scheme \(\mathcal G\)
over \(\mathfrak o\) with connected fibres, the map
\(H^1(\Gamma,\mathcal G(O))\to H^1(\Gamma,\mathcal G(\overline{\mathfrak f}))\),
with \(\overline{\mathfrak f}\) an algebraic closure of the residue field
\(\mathfrak f\), is injective, and \(H^1(\Gamma,\mathcal G(O))\) is trivial when
\(\dim(\mathfrak f)\le 1\). The authors' corrections (version of 1 November 2024,
p. 37) replace \(\overline{\mathfrak f}\) by the separable closure
\(\mathfrak f_s\) everywhere in the statement and proof of Lemma 8.1.4; the
condition \(\dim(\mathfrak f)\le 1\) on the residue field \(\mathfrak f\) and
the triviality of \(H^1(\Gamma,\mathcal G(O))\) are unchanged. For a
nonarchimedean local field the residue field is finite, hence perfect, so
\(\overline{\mathfrak f}=\mathfrak f_s\) in the case formalized here. The
form proved here, over the maximal unramified extension and with a coset
correction, is the one used at the end of the proof of Theorem 13.5.1 (printed
p. 476, PDF p. 507): every \(\operatorname{Gal}(K/k)\)-fixed class of
\(G(K)_{x,r}/G(K)_{x,s}\) contains a rational point. The corrections do not
change Theorem 13.5.1. Registered sources:
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`) and
`kaletha-prasad-2024-corrections` (SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`).
