# Proof of Kaletha's Corollary 3.8

`Langlands.Endoscopy.Rigid.derivedCentreRigidification :
DerivedCentreRigidificationStatement.{u}` proves the Library statement
[`DerivedCentreRigidificationStatement`](CorollaryStatement.md) (module
`Langlands.Endoscopy.Rigid.CorollaryStatement`) as stated there. This is
Corollary 3.8 of T. Kaletha, *Rigid inner forms of real and $p$-adic groups*,
Ann. of Math. 2016, §3.2: for $G$ connected reductive over a local field
$F$ of characteristic $0$, $Z = Z(G_{\mathrm{der}})$ and $\bar G = G/Z$, both
maps
$$H^1(u\to W, Z\to G)\to H^1(\Gamma,\bar G)\to H^1(\Gamma,G_{\mathrm{ad}})$$
are surjective; for $F$ $p$-adic and $G$ with a split maximal torus both are
bijective; for $F\cong\mathbb R$ and $G$ with a split maximal torus the second
is bijective and the first has trivial kernel.

## Proof

From the hypotheses of the statement the proof derives that $F$ and $K$ have
characteristic $0$ (`IsLocalInvariant.charZero`), that $K$ is algebraically
closed (separably closed and perfect, `IsSepClosed.isAlgClosed_of_perfectField`)
and Galois over $F$, and that $Z_d\to D\to G$ is a finite central monomorphism
(`IsConnectedReductive.isCentral_derivedCentre`, `mono_derivedCentre`,
`IsConnectedReductive.isFinite_derivedCentre`). Then:

- **First map surjective**: Kaletha's Proposition 3.6, the first component of
  the Library theorem `quotientMapStatement` applied to $Z_d\to G$ and $q$.
- **Second map surjective**: `derivedCentre_second_surjective`
  ([`DerivedCentreStructure`](DerivedCentreStructure.md)), from an equivariant
  section of $\bar G(K)\to G_{\mathrm{ad}}(K)$ with central kernel.
- **$p$-adic case**: the first map is injective by
  `derivedCentre_first_injective`
  ([`DerivedCentreFirstInjective`](DerivedCentreFirstInjective.md)), which uses
  Kneser's theorem for an inner twist of the simply connected cover of
  $G_{\mathrm{der}}$; the second map is injective by
  `derivedCentre_second_injective`, which uses the vanishing of the Galois
  cohomology of the split cocentre torus.
- **Real case**: the second map is injective by
  `derivedCentre_second_injective`, and the first map has trivial kernel by
  `derivedCentre_first_kernel` ([`DerivedCentreFirstMap`](DerivedCentreFirstMap.md)),
  which reduces to Kaletha's Proposition 3.5 for the split maximal torus
  (`splitTorusVanishing`).

The real-case parts use only that $G$ has a split maximal torus, not that $F$ is
real: `derivedCentre_second_injective` and `derivedCentre_first_kernel` hold over
every local field of characteristic $0$. Kaletha's proof of the kernel statement
over $\mathbb R$ goes through the surjectivity of the connecting map
$G_{\mathrm{ad}}(F)\to H^1(\Gamma,Z(G_{\mathrm{sc}}))$; the Lean proof uses the
split maximal torus directly instead.
