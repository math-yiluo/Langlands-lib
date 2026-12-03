# Gluing a fixed apartment chart into a fixed-point map

This module defines the properties of one apartment chart that the proof
of Kaletha–Prasad Theorem 12.7.1(1) establishes before gluing. It also
states that such a chart yields a map with the properties of
`MaximalUnramified.IsFixedPointEmbedding`. The module contains a
definition and a statement and proves nothing; the module
`FixedPointApartmentGluing` proves the statement.

## Setting

\(F\) is a nonarchimedean local field, \(K = F^{\mathrm{ur}}\)
(`inertiaFixedField F`), and \(G\), \(H\) are group schemes over \(K\)
with building data `BG`, `BH` (`MaximalUnramified.BuildingData`). These
have maximal split tori \(S \subset G\) and \(S_H \subset H\), apartments
\(A(S)\) and \(A(S_H)\), and reduced buildings \(B(G)\) and \(B(H)\).
`BH.translatedApartmentMap h` is the map \(z \mapsto h \cdot z\) from
\(A(S_H)\) to \(B(H)\). \(\varphi : G \to H\) is a homomorphism and
\(\rho\) an action of a group \(\Theta\) on \(B(H)\) by permutations.

## The definition

`MaximalUnramified.IsFixedApartmentChart BG BH φ ρ h f a`, for
\(h \in H(K)\), a homomorphism \(f : S \to S_H\) and an affine map
\(a : A(S) \to A(S_H)\), consists of the following properties of the
chart \(x \mapsto h \cdot a(x)\).

- `torus_comp`: \(h f(s) h^{-1} = \varphi(s)\) on \(S\), as morphisms of
  group schemes.
- `linear_comp`: the linear part of \(a\) is the map on real cocharacters
  induced by \(f\), on the quotients by the annihilators of the relative
  roots.
- `injective`: \(a\) is injective.
- `normalizer_smul`: \(h \cdot a(n \cdot x) = \varphi(n) \cdot (h \cdot a(x))\)
  for every \(K\)-point \(n\) of the normalizer of \(S\) and every
  \(x \in A(S)\).
- `vertex_fixed`: for every vertex \(x\) of the affine root system of
  \(A(S)\), each element \(g\) of the one-stabilizer
  \(G(K)^1 \cap G(K)_x\) (`oneStabilizer`) satisfies
  \(\varphi(g) \cdot (h \cdot a(x)) = h \cdot a(x)\).
- `mem_fixed`: every point \(h \cdot a(x)\) is fixed by every
  \(\rho(t)\).
- `fixed_covered`: every point of \(B(H)\) fixed by every \(\rho(t)\) has
  the form \(\varphi(g) \cdot (h \cdot a(x))\) with \(g \in G(K)\) and
  \(x \in A(S)\).

The first two properties are those of the chart \(g = 1\) in
`HasFixedPointApartmentComparison`.

## The statement

`FixedApartmentChartGluingStatement.{u}`: let \(\Theta\) act on \(H\) by
\(\theta\) and on \(B(H)\) by \(\rho\) with
`IsThetaBuildingAction F θ BH ρ`. Let \(c : C \to H\) satisfy
`IsFixedPointRepresentation θ c` and let \(j : G \to C\) be a
homomorphism. Then for all building data `BG`, `BH` and every
\((h, f, a)\) with `IsFixedApartmentChart BG BH (j ≫ c) ρ h f a`, there
is a map \(\iota : B(G) \to B(H)\) with
`IsFixedPointEmbedding BG BH (j ≫ c) ρ ι`. That is, \(\iota\) is
injective, equivariant along \(j \gg c\), has image the \(\Theta\)-fixed
points, and satisfies the apartment clause. The building data `BG` and
`BH` already carry connected reductivity of \(G\) and \(H\), and the
proof uses that of \(H\) through `BH`. The statement allows an
arbitrary group \(\Theta\) and assumes neither finiteness of
\(\Theta\) nor tameness. These enter only in constructing a chart with
the listed properties.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), proof of
Theorem 12.7.1, printed pp. 458–459 (PDF pp. 489–490), read with the
authors' *Corrections and additions* (1 November 2024), Chapter 12,
PDF pp. 47–48, which replace the first paragraph on printed p. 459. The
proof constructs an \(N_G(S)(K)\)-equivariant affine isomorphism from
\(A(S)\) onto \(\tilde B(Z_{H'}(S))^\Theta\), the fixed locus in the
enlarged building of the centralizer \(Z_{H'}(S)\) of \(S\) in the
derived group \(H'\) of \(H\) (Propositions 12.4.6 and 4.4.3). By
corrected Proposition 12.4.1, this fixed locus is the fixed locus
\(A^\Theta\) of every apartment \(A\) of the reduced building of \(H\)
that belongs to a maximal split torus containing \(S\) and meets the
fixed points. The chart \(x \mapsto h \cdot a(x)\) takes values in such
an apartment. The proof then shows that vertices correspond to
vertices with matching maximal parahoric subgroups, and that the
\(G(K)\)-translates of the fixed apartment cover the fixed points
(Proposition 12.4.4). It then glues through the presentation of \(B(G)\)
in Proposition 4.4.4 (printed pp. 182–183, PDF pp. 213–214). The
definition isolates these properties for a single chart. Here the
vertex property is phrased with the one-stabilizer, and the image of the
chart is not required to be a whole fixed apartment. The statement is
the gluing step, derived from this proof.
