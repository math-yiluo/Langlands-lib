# Smooth cutoffs on central height domains

In the setting of Arthur, *A stable trace formula III. Proof of the main
theorems*, §3, pp. 39–41, (3.10)–(3.12′), regular orbital integrals of
Levi tests are evaluated with specified central character. The following
localization result constructs compactly supported weights for use before
averaging over the centre and selecting finite compact types.

For a point $p$ in the central height domain and a neighbourhood $U$ of
$p$, `SmoothCutoff.nonempty` produces a nonnegative real function equal
to one at $p$, with compact topological support contained in $U$. Its
complexification satisfies `SmoothOnDomain`. The assertion holds for any
finite set of places. It imposes neither a central character nor a compact
type on the weight.

Choose a compact neighbourhood $A$ inside the pullback of $U$ to the
component of $p$. A product of local neighbourhoods cuts out a subset of
$A$ on the height subgroup, by the subspace and product topologies.

* At a finite place take the indicator of a clopen neighbourhood inside
  the prescribed one. The local component is locally compact, Hausdorff
  and totally disconnected, so these neighbourhoods form a basis.
* At an infinite place a closed algebraic embedding into a general linear
  group induces a topological embedding on points. Passing to matrix
  entries and applying the isometric embedding of the completion into
  $\mathbb C$ preserves this property. A smooth real bump in the resulting
  finite-dimensional complex coordinate space pulls back to a function
  with the required local support. Its entries are `ArchEntry` coordinates
  with translation by the identity.

Multiply the lifted weights and the indicator of the chosen component.
Each factor satisfies the local smoothness condition and this condition
is preserved under products. Nonzero values are confined to the image
of $A$, which is compact and closed, so it also contains the topological
support. Each factor takes the value one at $p$.
