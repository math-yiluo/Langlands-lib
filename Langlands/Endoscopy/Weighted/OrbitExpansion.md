# The common central shift and the ambient character

In *À propos du lemme fondamental pondéré tordu*, §5.4, p. 152,
Waldspurger uses a common central shift in the exponential defining
$\varphi(y,X)$. The formula on p. 154, (5), involves the ambient
character at a representative $a$ in the refinement of the rational
orbit. This module proves the comparison on one stable class from a
geometric expansion and compatible duality data.

## The geometric expansion

`OrbitExpansion` uses rational group elements $e_0,e_k$ and geometric
Lie points $z_k$. Write the maps of the simply connected groups as
inclusions and the covering map as $\pi$. The assumed expansion on
geometric points has the form

$$
e_0=\pi(b)c,\qquad e_k=\pi(g_k b g_k^{-1})c,\qquad z_k=g_k\cdot x.
$$

Here $b$ is fixed by Galois and lies in the stabilizer of the base Lie
point $x$. In exponential coordinates it represents the simply connected
exponential at $x$ and $c$ accounts for the common shift. The expansion
specifies only these group identities. Its construction from a Lie
exponential requires the exponential to commute with conjugation and to
split the sum with the central component.

The cocycle $g_k^{-1}\sigma(g_k)$ belongs to the stabilizer of $x$ since
$z_k$ is rational. This stabilizer is isomorphic to a commutative torus,
so the cocycle commutes with $b$. Consequently $g_k b g_k^{-1}$ is fixed
by Galois. `multiplier` cancels $c$ and exhibits a fixed simply connected
lift of $e_k e_0^{-1}$. `pinning` also proves compatibility with the
geometric adjoint point of the transported pinning if it holds at the
base point and the simply connected group centralizes the shifted origin.

## Duality and the right conjugation weight

`CharacterDiagram` records three adjointness identities. These apply to
the map from the descended to the ambient abelianization, the map from
the descended abelianization to the twisted complex, and the inclusion
of the stabilizer in the kernel of its differential. The latter pairing
uses a specified evaluation $\beta$ on the locally constant first
cohomology of the stabilizer. The arithmetic specialization of this
evaluation is `descendedTate`.

The adjoint projection of the endoscopic point is fixed because the
projection kills the twisted differential. `restriction` uses the third
adjointness and the description of the Lie character by $\beta$ there.
`weight` uses the two other adjointness identities and the torus relation
of *L’endoscopie tordue n’est pas si tordue*, p. 32 following (6), for
the parameter of §1.3 (4)(a). It gives the restriction of the ambient
character $\omega$ as the weight for right conjugation.

## Comparison

For the extended character on the twisted group side, `refinement` uses
its abelianization formula on the fixed lift of $e_k e_0^{-1}$. This
eliminates its variation. Applying `coefficient_refinement` now gives

$$
\Delta(\delta,e_k\eta)\,\omega(j(a))=
\frac{\Delta(\delta,e_0\eta)}{d.\mathrm{base}}\,
\Delta_{\rm Lie}(a^{-1}X_{k,\rm sc}a).
$$

Here $j$ includes the rational descended group, the group coefficient
uses the absolute product of Mœglin–Waldspurger I.6.3 at the transported
pinning, and `scOrbitPoint` supplies the Lie point. The ratio is independent
of $k$ and $a$. Evaluating it across distinct stable classes requires an
additional normalization argument.
