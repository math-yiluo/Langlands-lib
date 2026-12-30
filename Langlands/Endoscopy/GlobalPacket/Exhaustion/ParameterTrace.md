# Parameter traces at a common level

`ParameterTraceStatement` assumes a spectral expansion $Y$ with
`AtParameters` for a comparison $A_0$, spectra $Q$ at the simple
sites and `Assembled` for each site's family of occurrence models $M_j$.
It gives `HeckeParameterSlice.Result Y` and the following comparison.

Every ambient Hecke test $f$ has a matching family of symmetric
representatives. For **each** such family $V$, all sufficiently large
finite sets $L$ of finite places contain the base set and admit $f$ at
level $L$. At every such level the two trace formulas below hold for
**all** linear parameters $\psi$.

Write $d_\psi$ for `HeckeParameterSlice.coeff` and $T_\psi$ for the
ambient spectral trace with this coefficient vector at $A_0.e(f)$.
The sum of the traces of its parts indexed by the entire shell at
$\Phi.t(\psi)$ and the characters at $L$ has sum $T_\psi$.
There is a unique $z$ satisfying `LevelCorrections.Value` at $V,L,\psi$.
For any $z$, that relation is equivalent to

$$
 \sum_{(j,i)} \iota_j\,\operatorname{tr}(\pi_{j,\psi,i}(V_j))=T_\psi-z
$$

in the sense of `HasSum`. The index $i$ retains the selected occurrences
and their prescribed copies as in `FamilyTrace.term`. The correction
uses stable forms away from the simple sites and the ordinary proper Levi
and proper endoscopic terms at the simple sites. Its uniqueness is for
the given family, allowing all witnesses in `LevelCorrections.Value`.

This internal comparison combines `HeckeParameterSlice`, `FamilyTrace`
and `LevelCorrections` for the exhaustion argument in Arthur, *The
Endoscopic Classification of Representations*, §1.5, Theorem 1.5.2,
and Mok, *Endoscopic Classification of Representations of Quasi-Split
Unitary Groups*, arXiv:1206.0882v5, §2.5, pp. 34–35, Theorem 2.5.2
and (2.5.1)–(2.5.8). It neither
constructs the site assemblies nor establishes that the correction vanishes.
