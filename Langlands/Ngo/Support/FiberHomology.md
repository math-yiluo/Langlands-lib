# Compact homology over a point

In Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
**111** (2010), p. 117, §7.4.1, a smooth group $g:P\to S$ of relative
dimension $d$ has homology complex $\Lambda_P=g_!\overline{\mathbf Q}_\ell(d)[2d]$.
`Langlands.Ngo.Support.FiberHomologyStatement` concerns the complex over a
point. Its shift calculation applies to every separated finite type scheme
$g:X\to\operatorname{Spec}K$ over a separably closed field of positive
characteristic different from $\ell$, for arbitrary $d\ge 0$.

`fiberHomologyComplex` is the compact direct image of the indicated Tate
source. For $i\in\mathbf Z$, `fiberHomology` is its degree $-i$ group,
represented by maps from the unit shifted by $i$ on the point. The statement
asserts that the Tate twist $(d)$ can be trivialized with any shift and that
each trivialization $t$ with shift $2d$ determines a unique linear equivalence

$$H_c^{2d-i}(X,\overline{\mathbf Q}_\ell)\simeq H^{-i}(\Lambda_X).$$

`IsFiberHomologyEquiv` specifies this equivalence on maps. Shift the compact
class by $2d$, identify its source shift $-(2d-i)+2d$ with $i$, and compose
with the inverse of `fiberHomologyIso`. The latter applies $g_!$ to $t$ and
commutes the shift past the direct image and the inclusion in the ambient
derived category. The homology groups are finite dimensional and vanish
outside a finite set of degrees.

For $i=1$ this gives the compact group used in the trace pairing. The
trivialization is a choice over a separably closed field. The statement does
not assert descent of that choice, a relative base change theorem, or a
comparison with an inverse limit of torsion points.
