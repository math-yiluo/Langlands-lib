# Removing the unipotent factor of a rational diagram

`DiagramFrame` and `DiagramFrame.Joins` describe the tori, transporters
and point equations of Waldspurger, *A propos du lemme fondamental pondéré
tordu*, §2.6, p. 125. The ambient group in this notation is \(M\) and
the endoscopic group is \(M'\). The endoscopic point throughout is the
image under \(\psi_{z'}\). Rationality is tested by the two cocycle
equations in `DiagramCentralCocycle` using the chart of the geometric
origin for the twisted point.

| Field | Object in §2.6 |
| --- | --- |
| `U`, `S₀`, `S`, `W` | \(T^\flat,T_0,T^\diamond,T^\natural\) |
| `h`, `g₀`, `g₁` | \(h,m_0,m_1\) in the respective simply connected covers |
| `f`, `c`, `d` | Conjugation by \(m_1,m_0,h\) on the indicated tori |
| `β` | Restriction of \(\theta\) transported from \(T_0\) by `f` |
| `π` | The map \(d^{-1}\xi c f\) from `S` to `U` |

The maps `f` and `π` are defined over the local field, hence so is
`π` composed with the inverse of `f`. The quotient condition records the
kernel and surjectivity on geometric points. The torus `W` is the neutral
fixed torus in `S` and its ambient centralizer is `S`. This encodes its
maximality in the connected twisted centralizer. Indeed any larger torus
centralizing the twisted element would lie in `S` and be fixed by `β`.
Likewise the endoscopic maximal torus contains the endoscopic point and
is maximal in its connected centralizer. Both points are given in torus
coordinates, with the twisted element conjugate to a torus translate of
the reference origin. The convention `B.conj g` is conjugation by
\(g^{-1}\), so the common coordinate \(a\) in `S` gives
\[
 \delta=\operatorname{Int}(m_1^{-1})(s_0(f(a))\dot\theta),
 \qquad \gamma=b(\pi(a)).
\]

`DiagramOrigin.diagramLocus` consists of the twisted points admitting
such a diagram. `DiagramRemovalStatement` first asserts that each such
pair satisfies the geometric matching equation. This direction uses that
\(m_0\) maps into the connected fixed group. The converse for strongly
regular rational pairs in §2.6 is outside this statement.

Now suppose \(\gamma=u\epsilon\) is compact with commutative geometric
centralizer, \(u\) is Galois fixed and topologically unipotent, and
\(\epsilon\) has order prime to the residue characteristic. Assume the
two factors commute. For **each** diagram joining \(\gamma\) to \(\delta\)
there is a Galois-fixed \(x\in W\) mapping to \(u\) such that the same
frame joins \(\epsilon\) to
\(\eta=s(w(x))^{-1}\delta\). The semidirect coordinate of \(\eta\) has
order prime to the residue characteristic. In particular, if the diagram
locus at \(\epsilon\) is empty then so is the diagram locus at \(\gamma\).

This is the step in §5.4, p. 152, invoking *L’endoscopie tordue n’est pas
si tordue* (15 May 2006), §3.2, p. 26. The group version uses that \(u\)
centralizes \(\gamma\) and hence all of `U`, so lies in `U`. Its powers
lie in finitely many translates of the compact cyclic closure of
\(\gamma\). A prime-to-residue-characteristic period of \(\theta\) is
also one for `β`. Apply `DiagramPowerLiftStatement` and replace \(a\)
by \(w(x)^{-1}a\). Rationality persists since the removed factors are
Galois fixed and the discrepancies central. The order assertion then
follows from the torsion comparison in `DiagramCompactnessStatement`.
