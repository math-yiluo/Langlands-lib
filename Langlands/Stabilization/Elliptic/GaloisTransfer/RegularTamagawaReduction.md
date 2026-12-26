# The Tamagawa form of regular stabilization from its three inputs

`GaloisTransfer.RegularTamagawaReductionStatement` is the implication

$$
\texttt{RegularOrbitalDataStatement}\to
\texttt{RegularCoefficientStatement}\to
\texttt{RegularStabilizationStatement}\to
\texttt{RegularTamagawaStatement}.
$$

The first hypothesis is [RegularOrbitalDataStatement](../RegularOrbitalData.md) of the
namespace `Langlands.Stabilization.Elliptic`. The other two hypotheses,
[RegularCoefficientStatement](RegularCoefficient.md) and
[RegularStabilizationStatement](RegularStabilization.md), and the conclusion
[RegularTamagawaStatement](RegularTamagawa.md) are the statements of
`Langlands.Stabilization.Elliptic.GaloisTransfer`, for `GaloisEllipticTriple` and the
section `TripleSection`. The conclusion keeps all of its own hypotheses: the two duality
statements `GlobalTorusTateNakayamaStatement` and `TorusShaDualityStatement`, Ono's
evaluation `RegularOrbitalData.Ono` for the measures on $G$ and on every endoscopic
representative, and, in its last part, the two ambient volume equalities
`TripleSection.GroupVolumes`. The implication asserts nothing else. In particular it
contains no Tamagawa number theorem and no evaluation of canonical measures.

## Origin

Kottwitz, *Stable trace formula: elliptic singular terms*, Math. Ann. 275 (1986), §9,
writes the elliptic terms with canonical measures and Tamagawa numbers. These are the
term $T_e(f)$ of §9.1, pp. 391–392, the stable term of §9.2, p. 392, the matching
identity (9.3.1) and the coefficient
$\iota(G,H)=\tau_1(G)\tau_1(H)^{-1}\lambda^{-1}$ of §§9.3–9.4, p. 393, and the
identity of Theorem 9.6, p. 393. The regular stabilization statement of the Library
uses arbitrary centralizer measures with the normalized integrals
$O^1_a=v_TO_a/\tau_1(T)$ and the two factors of the centre coordinates of each triple.
The present statement isolates the passage from that form to the conventions of §9.
Each hypothesis supplies one part of it.

- `RegularOrbitalDataStatement` identifies, for given orbital data and a continuous
  compactly supported test function, the value at a rational representative with
  $v_T$ times the ordinary orbital integral at its localization. Under
  `RegularOrbitalData.Ono` it identifies $O^1_a$ with $O_a$. `OnoVolume` is the
  equality $v_T=\tau_1(T)$, which holds for Tamagawa measures by Ono, *On the
  Tamagawa number of algebraic tori*, Ann. of Math. 78 (1963), Main Theorem, p. 68.
  With it the regular term becomes `RegularSetting.torusTerm`, and
  `TripleSection.Matches` becomes `TripleSection.OrdinaryMatches`, the identity
  (9.3.1) with ordinary orbital integrals on both sides.
- `RegularCoefficientStatement` identifies the two factors of the coordinates with
  `groupTau` of $G$ and of $H$, and the coefficient with
  $\tau_1(G)\tau_1(H)^{-1}|\mathrm{Out}|^{-1}$. `KottwitzVolume` is the equality
  $v_J=\tau_1(J)$ for the ambient measure on a group $J$. For Tamagawa measures this
  is the formula for $\tau(J)$ in Kottwitz, *Tamagawa numbers*, Ann. of Math. 127
  (1988), introduction, p. 629, which is stated there for groups whose simply
  connected cover has no factors of type $E_8$. Under `GroupVolumes` the coefficient
  and the stable term are written with the covolumes of $G$ and of $H_i$.
- `RegularStabilizationStatement` is the unstarred regular identity of §9.6. Its
  hypothesis `TripleSection.Matches` follows from ordinary matching by the first item.
