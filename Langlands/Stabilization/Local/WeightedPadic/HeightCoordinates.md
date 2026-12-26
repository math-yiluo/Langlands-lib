# Changing coordinates on the Levi height torsor

The realized height group can be presented as the image of a logarithm
in a space of functions on rational characters. For Fourier analysis one
can instead use its coordinates in a finite lattice basis. A choice of
origin may also translate the height. The passage between these descriptions
must preserve the orbital quotient in which the invariant test takes values.

This is a consequence of the definitions `HeightChart.ac` in `AlmostCompact`
and `OrbitalChart.almost` in `OrbitalExtension`. It concerns the single-height
cutoffs used for $I_{ac}$ in Mœglin–Waldspurger, volume 1, II.1.6, pp. 197–198.
The coordinate change is derived here for general additive groups.

## Two height charts

Let $D$ be a height chart on $M$ with height group $B$ and let $O$ be an
orbital chart over $D$. Given an additive equivalence $e:B\to L$ and
$a\in L$, put $u(y)=a+e(y)$. The height of `heightCoordinates D e a` is
$u\circ H_D$. Its linear part is $e$ composed with the original linear
part, and its origin is $u$ applied to the original origin.
For $P=$ `orbitalCoordinates e O a` the height of the orbital form $j$
is $u(h_j)$, where $h_j$ was its height in $O$. The Haar frame and
the compact orbital forms stay fixed. In particular the compact quotients
are definitionally the same.

For a compact test, a multiplier $b$ in the new coordinates acts by
$b\circ u$ in the old ones. This gives the `atHeight` field of $P$.
On arbitrary functions, cutting at $u(y)$ in the new chart agrees with
cutting at $y$ in the old one. Thus `restoreTest e D a` sends an almost
compact test back to the same function in the old chart. It retains
the given common compact open level. Evaluating a compact orbital form
on its slice uses the same compact test on both sides, so `restoreTest`
sends the common orbital kernel into the original kernel. The resulting
linear map on quotients is $R=$ `restoreClass e O a`.

## Statement and restriction to compact inputs

`HeightCoordinatesStatement` asserts that `restoreTest` and $R$ are
bijective. It asserts the following identities for almost compact classes
$q$ in the new chart, compact classes $c$, orbital indices $j$ and $y\in B$.

$$
\begin{aligned}
 O_j(Rq)&=P_j(q),\\
 O.\mathrm{component}_y(Rq)&=P.\mathrm{component}_{u(y)}(q),\\
 R(P.\mathrm{ofCompact}(c))&=O.\mathrm{ofCompact}(c).
\end{aligned}
$$

Here $M$ and the ambient group $G$ are Hausdorff, locally compact and
totally disconnected. For an ambient chart $C$ on $G$ and any complex
linear map $\Phi:C.ac\to P.almost.Q$, `onCompact e O a C Φ` is
$T=R\circ\Phi\circ C.\mathrm{includeTest}$. The last two assertions give
the component formula
$$
 O.\mathrm{component}_y(Tf)=
 P.\mathrm{component}_{u(y)}(\Phi(C.\mathrm{includeTest}(f)))
$$
and preservation of the level bound. If at input level $K$ every almost
compact input has an image under $\Phi$ represented at level $U$, then
at that same input level every compact input has an image under $T$
represented at the same $U$.

In the application to a spectral map with Levi lattice $L$, an ambient
height projection $p$ originally defined on $B$ is read on $L$ as
$X\mapsto p(e^{-1}(X-a))$. The component formula then reads the
coefficient at $u(y)$ against the ambient height $p(y)$. The statement
assumes the coordinate equivalence and the map $\Phi$. The existence
of a lattice basis and the spectral characterization of $\Phi$ are
separate mathematical inputs. The file gives the definitions and the
statement, with the cutoff identities needed to define the maps.
