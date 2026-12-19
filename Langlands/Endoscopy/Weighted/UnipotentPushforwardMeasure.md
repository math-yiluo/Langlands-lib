# Pushforward of a Haar measure through a triangular coordinate chart

The module `Langlands.Endoscopy.Weighted.UnipotentPushforwardMeasure` proves
an abstract form of the change of variables \(u \mapsto N =
\mathrm{Ad}(u^{-1})Z - Z\) used in J.-L. Waldspurger, *À propos du lemme
fondamental pondéré tordu*, Math. Ann. 343 (2009), §4.4, p. 146. There a Haar
measure \(du\) on the unipotent radical \(U(F)\) is compared with a Haar
measure \(dN\) on its Lie algebra \(\mathfrak u\), with factor
\(|\det(\mathrm{ad}Z|\mathfrak u)|^{-1}\). The theorem works with an
arbitrary group \(U\), a coordinate chart of \(U\) by a vector space and an
arbitrary map \(N\colon U \to L\). The group-scheme setting of
[`UnipotentPushforwardStatement`](UnipotentPushforward.md) appears in the
module `Langlands.Endoscopy.Weighted.UnipotentPushforwardChart`.

## Statement

`UnipotentPushforward.lintegral_comp_eq_of_chart` takes as its first
argument `hbij : UnipotentBijectionStatement` (see
[`UnipotentBijection`](UnipotentBijection.md)), the change of variables for
maps that are triangular along a filtration. This file does not import a
proof of that statement. The published proof `unipotentBijection` in
`Langlands.Endoscopy.Weighted.UnipotentBijectionProof` discharges the
argument.

Let \(F\) be a nonarchimedean local field and \(V\) a finite-dimensional
\(F\)-vector space with its module topology and Borel \(\sigma\)-algebra
(locally compact and second countable). Let
\(V = W_0 \supseteq W_1 \supseteq \cdots \supseteq W_r = 0\) be a decreasing
family of subspaces indexed by \(\mathbb N\) (`W`, `hW0`, `hWr`, `hW`). Let
\(U\) be a topological group and \(L\) a topological additive group that is
an \(F\)-module, both with their Borel \(\sigma\)-algebras. The data are:

- a homeomorphism \(E\colon V \to U\) in which every left translation is
  triangular with identity linear part (`htrans`):
  \[
  E^{-1}(g\,E(y+w)) - E^{-1}(g\,E(y)) - w \in W_{i+1}
  \qquad (g \in U,\ y \in V,\ w \in W_i);
  \]
- a continuous linear isomorphism \(\ell\colon V \to L\), a measurable map
  \(N\colon U \to L\) and a linear map \(A\colon L \to L\) with
  \(\det A \neq 0\), such that \(\ell^{-1}A\ell\) preserves every \(W_i\)
  (`hA`) and \(N\) is triangular in the coordinates \(E\) and \(\ell\) with
  linear part \(A\) (`hNtri`):
  \[
  \ell^{-1}N(E(y+w)) - \ell^{-1}N(E(y)) - \ell^{-1}A\,\ell(w) \in W_{i+1}
  \qquad (y \in V,\ w \in W_i);
  \]
- subsets \(K_U \subseteq U\) and \(K_L \subseteq L\) with
  \(E^{-1}(K_U) = \ell^{-1}(K_L)\) (`hK`);
- a left Haar measure \(du\) on \(U\) with \(du(K_U) = 1\) and an additive
  Haar measure \(dN\) on \(L\) with \(dN(K_L) = 1\).

Then for every measurable \(\varphi\colon L \to [0,\infty]\),
\[
\int_U \varphi(N(t))\,du(t) = |\det A|_F^{-1} \int_L \varphi\,dN ,
\]
where \(|\cdot|_F\) is `LocalField.residueNormalizedAbsoluteValue F` and the
factor is `ENNReal.ofReal` of the real number \(|\det A|_F^{-1}\). The sets
\(K_U\) and \(K_L\) need not be measurable or compact. The two measure
identities used below are equalities of measures, so they can be evaluated on
any set.

## Proof

Let \(\mu\) be the additive Haar measure `Measure.addHaar` on \(V\). Through
the homeomorphism \(E\), \(U\) is locally compact and second countable.

1. *\(E_*\mu\) is a Haar measure on \(U\).* For \(g \in U\) the map
   \(v \mapsto E^{-1}(g\,E(v))\) is continuous, hence measurable, and by
   `htrans` it is triangular with linear part the identity. Applied with
   \(A = \mathrm{id}\), `hbij` shows that this map preserves \(\mu\), because
   \(\det \mathrm{id} = 1\). Since \(g \circ E = E \circ (v \mapsto
   E^{-1}(gE(v)))\), the measure \(E_*\mu\) is left invariant. It is finite
   on compact sets (`Measure.IsFiniteMeasureOnCompacts.map`). The uniqueness
   of Haar measure (`Measure.isMulLeftInvariant_eq_smul`) gives
   \(E_*\mu = c\,du\) with \(c\) = `Measure.haarScalarFactor (μ.map E) du`.
2. *The additive side.* \(\ell^{-1}_* dN\) is an additive Haar measure on
   \(V\) (`ContinuousLinearEquiv.isAddHaarMeasure_map`), so
   `Measure.isAddLeftInvariant_eq_smul` gives \(\ell^{-1}_* dN = c'\mu\).
3. *The normalizations give \(c'c = 1\).* On the set
   \(E^{-1}(K_U) = \ell^{-1}(K_L)\):
   \(\mu(\ell^{-1}K_L) = (E_*\mu)(K_U) = c\,du(K_U) = c\) and
   \(1 = dN(K_L) = (\ell^{-1}_*dN)(\ell^{-1}K_L) = c'\mu(\ell^{-1}K_L) =
   c'c\).
4. *\(N\) in coordinates.* Put \(\Phi = \ell^{-1}\circ N \circ E\colon V \to V\)
   (measurable) and \(A_V = \ell^{-1}A\ell\). Then
   \(\det A_V = \det A\) (`LinearMap.det_conj`), so \(A_V\) is injective,
   and \(A_V\) preserves each \(W_i\) by `hA`. By `hNtri`, \(\Phi\) is
   triangular with linear part \(A_V\), and `hbij` gives
   \(\Phi_*\mu = |\det A|_F^{-1}\mu\).
5. *Integrals.* With \(a = |\det A|_F^{-1}\):
   \[
   c\int_U \varphi\circ N\,du = \int_V \varphi(N(E v))\,d\mu
   = \int_V \varphi(\ell(\Phi v))\,d\mu = a\int_V \varphi\circ\ell\,d\mu ,
   \]
   and, writing \(dN = \ell_*(\ell^{-1}_*dN)\),
   \(\int_L \varphi\,dN = c'\int_V \varphi\circ\ell\,d\mu\). Hence
   \[
   \int_U \varphi\circ N\,du = c'c\int_U \varphi\circ N\,du
   = c'a\int_V\varphi\circ\ell\,d\mu = a\int_L\varphi\,dN .
   \]
