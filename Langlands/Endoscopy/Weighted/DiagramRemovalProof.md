# Removing the unipotent factor of a rational diagram: proof

The theorem `Langlands.Endoscopy.Weighted.diagramRemoval` proves
`DiagramRemovalStatement` (module
`Langlands.Endoscopy.Weighted.DiagramRemoval`). It is the specialization
of `DiagramRemovalProof.diagramRemoval_of`, which derives the statement
from `DiagramPowerLiftStatement`, to the theorem
`Langlands.Endoscopy.Weighted.diagramPowerLift` (module
`Langlands.Endoscopy.Weighted.DiagramPowerLiftProof`). The torsion
comparison comes from `Langlands.Endoscopy.Weighted.diagramCompactness`,
which proves `DiagramCompactnessStatement`.

The argument follows the step in Waldspurger, *A propos du lemme
fondamental pondéré tordu*, §5.4, p. 152, as described in the Markdown of
the statement. Throughout, \(\bar F\) is the separable closure of \(F\),
all groups are groups of \(\bar F\)-points, and \(s,s_0,t,u,b,w,\pi,\xi\)
denote the maps the corresponding homomorphisms induce on \(\bar F\)-points.
Conjugation in the twisted space is `B.conj x p` \(=x^{-1}px\). For a
frame `P` write \(g_1\), \(g_0\), \(h\) for the images of `P.g₁`, `P.g₀`,
`P.h` in \(G\), \(G\) and \(H\), and \(f\), \(c\), \(d\) for the maps
induced on points by the transports `P.f`, `P.c`, `P.d`.

## Two abstract facts

- `isCompactElement_of_mul`: in a Hausdorff topological group, if
  \(\gamma=u\varepsilon\) with \(u\) and \(\varepsilon\) commuting,
  \(\varepsilon^n=1\) for some \(n>0\), and the closure of the cyclic
  group of \(\gamma\) is compact, then the same holds for \(u\). Indeed
  \(u^k=\gamma^k\varepsilon^{-k}\), so the cyclic group of \(u\) lies in
  \(K\cdot E\), where \(K\) is the closure of the cyclic group of \(\gamma\)
  and \(E\) the finite cyclic group of \(\varepsilon\). The set \(K\cdot E\)
  is compact, hence closed, and contains the closure of the cyclic group of
  \(u\).
- `pow_eq_one_of_restrict`: let \(k=s_0\circ f\) for an isomorphism of
  commutative group schemes \(f\) and a closed subgroup \(s_0\), and suppose
  \(k\circ\beta=\theta\circ k\) as in the field `restrict` of a frame. By
  induction \(k\circ\beta^m=\theta^m\circ k\) for all \(m\). If
  \(\theta^n=1\), then \(k\circ\beta^n=k\). Since \(s_0\) is a
  monomorphism and \(f\) is invertible, \(\beta^n=1\) in `Aut`.

## The frame on points

- `right_origin`: at the geometric origin, \(\delta_O g=\theta(g)\delta_O\)
  (from `DiagramOrigin.action`).
- `theta_cover`: \(\theta\) fixes the image of the simply connected cover of
  the fixed group, since `D.incl ≫ θ = D.incl` (`IsConnectedFixed.comp_eq`).
- `first_points`: the base change of `P.f` acts on points as \(f\)
  (`DiagramTorsionCoordinate.ext_baseChange`).
- `pi_points`: the field `compare` gives
  \(\pi(a)=d^{-1}(\xi(c(f(a))))\) on points.

## The geometric equation

`geometricPair_of_joins`: if `P.Joins O γ δ` holds, with
\(\delta=\operatorname{Int}(g_1^{-1})(s_0(f(a))\delta_O)\) and
\(\gamma=b(\pi(a))\), then `O.GeometricPair γ δ` holds with the torus
point \(a'=c(f(a))\) of `D.T`, the element \(g_0g_1\) of \(G\) and the
element \(h^{-1}\) of \(H\). The field `second` gives
\(t(a')=g_0\,s_0(f(a))\,g_0^{-1}\)
(`DiagramTorsionCoordinate.conjugatesTori_apply`), and since \(\theta\)
fixes \(g_0\),
\[
 \operatorname{Int}(g_0^{-1})\bigl(t(a')\delta_O\bigr)
 =g_0^{-1}t(a')\theta(g_0)\,\delta_O=s_0(f(a))\,\delta_O .
\]
Composing with \(\operatorname{Int}(g_1^{-1})\) (`TwistedSpace.conj_mul`)
gives the twisted equation. The field `endoscopic` gives
\(u(\xi(a'))=u(d(\pi(a)))=h\,b(\pi(a))\,h^{-1}=h\gamma h^{-1}\) by
`pi_points` and `DiagramTorsionCoordinate.ext_hom_inv`, which is the
endoscopic equation.

## Removing the factor

`diagramRemoval_of` proves the first conjunct by
`geometricPair_of_joins`. For the second, let \(\gamma=u_0\varepsilon\) be
as in the statement. The topologies on \(\bar F\) and on the points of
\(H\) are those of the statement, and \(H(\bar F)\) is a Hausdorff
topological group (`affinePointsT2Space`,
`affinePointsIsTopologicalGroup`). By `isCompactElement_of_mul`, \(u_0\) has
compact cyclic closure. Now fix a frame `P` joining \(\gamma\) to
\(\delta\) through a coordinate \(a\).

1. **\(u_0\) lies in the torus `P.b`.** Both \(u_0\) and every \(b(z)\)
   centralize \(\gamma=b(\pi(a))\): the first because it commutes with
   \(\varepsilon\), the second because points of a commutative group
   scheme commute (`DiagramGeometricClassProof.points_mul_comm`). The
   centralizer of \(\gamma\) is commutative, so \(u_0\) commutes with the
   whole image of \(b\). A maximal torus of a connected reductive group is
   self-centralizing on \(\bar F\)-points
   (`DiagramGeometricClassProof.mem_range_of_commute`; \(\bar F\) is
   infinite in characteristic zero), so \(u_0\) lies in the image of \(b\).
2. **A period of \(\beta\).** `DiagramOrigin.tame` gives \(\theta^n=1\)
   with \(n>0\) prime to the residue characteristic, and
   `pow_eq_one_of_restrict` applied to `P.restrict` gives \(\beta^n=1\).
3. **The lift.** `DiagramPowerLiftStatement`, applied to `D.redH`,
   `P.b`, \(\beta\), `P.w`, `P.π`, the maximality of `P.b`, the torus `P.S`,
   the torus `P.W`, `P.fixed`, `P.quotient`, the period \(n\) and \(u_0\),
   gives a Galois-fixed \(x\) in `P.W` with \(b(\pi(w(x)))=u_0\).
4. **The same frame joins \(\varepsilon\) to \(\eta\).** Put
   \(v=s(w(x))\) and \(\eta=v^{-1}\delta\). The new coordinate is
   \(w(x)^{-1}a\):
   - \(b(\pi(w(x)^{-1}a))=u_0^{-1}\gamma=\varepsilon\);
   - the field `first` gives \(s_0(f(w(x)))=g_1vg_1^{-1}\), so by
     `DiagramGeometricClassProof.left_conj`,
     \(v^{-1}\operatorname{Int}(g_1^{-1})(s_0(f(a))\delta_O)
     =\operatorname{Int}(g_1^{-1})(s_0(f(w(x)^{-1}a))\delta_O)\).

   For rationality, \(\varepsilon=u_0^{-1}\gamma\) with \(u_0\) Galois
   fixed, and the chart coordinate of \(\eta\) at \(\delta_O\) is \(v^{-1}\)
   times that of \(\delta\), where \(v\) is Galois fixed because
   homomorphisms over \(F\) are Galois equivariant on points
   (`UnramifiedTwistAlignment.equivariant`). The cocycle values are central
   (`DiagramCentralCocycle.center`, `DiagramCentralCocycle.centerH`), so
   both rationality equations persist.
5. **Torsion.** By `geometricPair_of_joins`, \(\varepsilon\) and \(\eta\)
   satisfy the geometric equation, and the torsion equivalence of
   `diagramCompactness` turns the prime-to-\(p\) order of \(\varepsilon\)
   into that of the semidirect coordinate of \(\eta\).

Finally, if \(\delta\) lies in the diagram locus at \(\gamma\) through a
frame `P`, then \(\eta\) lies in the diagram locus at \(\varepsilon\)
through the same frame. Hence an empty locus at \(\varepsilon\) forces an
empty locus at \(\gamma\).
