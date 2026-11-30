# Siegel coverings for every standard parabolic and characteristic truncation data

The module works in the setting of `AdelicCharacteristicRegionCovering`. Let \(F\) be a
number field and \(G\) a group scheme over \(F\) whose structure morphism is affine and
locally of finite type, with connected reductivity `hG`. Let `i : T → G` be a maximal split
torus (`hi`) whose underlying scheme morphism is a monomorphism, `ν` a cocharacter of `T`,
`D` relative root reflection data for `i`, `K` a subgroup of \(G(\mathbb A)\) with
\(P_0(\mathbb A)K = G(\mathbb A)\) for the standard minimal parabolic \(P_0\) of `ν`
(`hK : IsIwasawaCompact …`), and `hρ` the bijectivity of restriction of rational characters
from \(P_0\) to `T`. Compact factors `C` consist of a compact set \(\Omega_N\subseteq
N_0(\mathbb A)\), a compact set \(\Omega_M\subseteq M_0(\mathbb A)^1\) and a compact subgroup
of \(G(\mathbb A)\).

`IsSiegelCovering hG hi hK hρ C T₁` is the Library predicate that for every standard
parabolic \(P_1\), with simple roots \(\Delta_0^{P_1}\), one has
\(G(\mathbb A) = P_1(F)\,S^{P_1}(T_1,\omega)\), where the Siegel set \(S^{P_1}(T_1,\omega)\)
is \(\Omega_N\Omega_M\{a\in A_0(\mathbb R)^0 : \beta(H_0(a)-T_1)>0,\ \beta\in\Delta_0^{P_1}\}\)
times the compact subgroup of `C`.

## Results

- `siegelSet_mono_factors`: if \(\Omega_N\subseteq\Omega_N'\), \(\Omega_M\subseteq\Omega_M'\)
  and the compact subgroups of `C` and `C'` are equal, then every Siegel set of `C` is
  contained in the Siegel set of `C'` with the same simple roots and lower parameter. The
  proof compares the factor decompositions given by `mem_siegelSet_iff`.
- `IsSiegelCovering.mono`: under the same three conditions, `IsSiegelCovering … C T₁`
  implies `IsSiegelCovering … C' T₁`, because \(P_1(F)\,S\subseteq P_1(F)\,S'\).
- `characteristicRegion_covering_of_siegelCovering`: assume that `ν` is generic, that the
  compact subgroup of `C` is `K`, and `IsSiegelCovering … C T₀`. Then every point of the
  norm-one rational quotient \(G(F)\backslash G(\mathbb A)^1\) lies in the characteristic
  region `characteristicRegion hG hi D hK hρ C T₀ Tp` for some upper parameter `Tp`. Only the
  covering for \(P_1 = G\) is used. A norm-one point \(x\) is written as \(r\,y\) with
  \(r\in G(F)\) and \(y = n\,m\,a\,k\) in the Siegel set of \(G\). The middle factor
  \(z = m\,a\) has norm one, its minimal height equals that of \(a\), and this height lies
  in the relative coroot span and satisfies \(\alpha(H_0(z)-T_0)>0\) for every simple root.
  So \(y\) lies in the characteristic product with upper parameter \(H_0(z)\), and the class
  of \(x\) lies in the corresponding region. The argument is the one in the proof of the
  Library theorem `characteristicRegion_covering`, applied to the given factors.
- `exists_siegelCovering_rationalCovering`: if `ν` is generic, there are compact factors `C`
  with compact subgroup `K`, satisfying the rational coverings
  \(N_0(\mathbb A) = N_0(F)\,\Omega_N\) and \(M_0(\mathbb A)^1 = M_0(F)\,\Omega_M\)
  (`IsRationalCovering`, Delorme (7.1)), and a lower parameter `T₀` with
  `IsSiegelCovering … C T₀`. The Library theorem `iwasawaSiegelCovering` gives factors and
  `T₀` with the Siegel covering. Adjoining the compact rational fundamental sets of
  \(N_0\) and \(M_0\) gives the rational coverings, and `IsSiegelCovering.mono` keeps the
  Siegel covering.

## Relation to the sources

Arthur fixes Siegel data with \(G(\mathbb A) = P_1(F)\,S^{P_1}(T_1,\omega)\) for every
standard parabolic \(P_1\) (J. Arthur, *An introduction to the trace formula*, Clay Math.
Proc. 4 (2005), §8, Theorem 8.1 and the paragraph before Lemma 8.2). Delorme defines a
Siegel domain \(s_P\) for every standard parabolic \(P\) with
\(G(\mathbb A) = M_P(F)N_P(\mathbb A)s_P\) (P. Delorme, *On the spectral theorem of
Langlands*, Advances in Mathematics 426 (2023), 109107, journal p. 7, (2.3)), and in §7
fixes compact sets \(\Omega_N\), \(\Omega_{M_0}\) with the rational coverings (7.1) (journal
p. 22). The last result provides Siegel data with both properties for every compact
Iwasawa subgroup. [Delorme 2023](https://doi.org/10.1016/j.aim.2023.109107)
