# Extension on the generically regular base

`regularPicardExtension` proves
[`RegularPicardExtensionStatement`](RegularPicardExtension.md) using
[`regularPicardSheaves`](RegularPicardSheavesProof.md) and
[`pointedPicardExtension`](PointedPicardExtensionProof.md).
It descends the pointed comparison of cocharacter quotients to the
morphism of Picard component sheaves in Ngô §5.5. The argument works for
any realizations \(F', F\) on the regular base.

## The action on geometric values

At each geometric point \(p\), specialize \(i\colon J'\to J\) to the
curve over \(p\) and apply `picardComponentsMap`. Both groups are affine
on that curve by the data of the realizations, and smoothness follows by
base change. `Along.exists_extension` supplies an extension of every
torsor there. By `picardComponentsMap_class`, every equivariant map along
the specialized inclusion computes the same image class. Every source
class has a torsor representative, so this action \(h_p\) is forced by
`IsPicardExtensionMap`. Thus `extension_iff` characterizes a sheaf
extension by the formula
\[
  (g_U(s))_{p,t}=h_p(s_{p,t})
\]
for every section on every étale test \(U\) and every geometric lift \(t\).

On a pointed chart, the pullback of the regular parameter is the pointed
parameter. In `test_heq` the chart test and its composite with the map
to the regular base give the same specialized parameter after identifying
the structure maps to the ground scheme. `onCurve_heq` transports the
component map along these equalities. Since `IsPicardChartEquiv` preserves
classes under this identification, `commutes` shows that the chart
identifications intertwine the two geometric actions.

## The comparison on each chart

Use the two restriction isomorphisms \(j',j\) given by the regular
component sheaf result. By the pointed extension result, the geometric
map takes each neutral label to the corresponding full label, and
there is an epimorphism \(l\) between the quotient sheaves with
\(l\circ q'=q\) for the projections from the lattice sheaf.

`quotient_values` computes the effect of \(l\) using the stalk
identifications belonging to \(j',j\). Surjectivity in the neutral dual
image hypothesis gives a cocharacter representing the value of any
source germ. Injectivity of the stalk identification then identifies the
germ itself with the projected cocharacter. Naturality of germs and the
projection identity give the desired image under \(l\).

Consequently \(j^{-1}\circ l\circ j'\) is an epimorphism on the
restrictions with the prescribed action on values. This checks all lifts
on each composite test, since a lift into the test determines its own
geometric point on the chart (`chart_injective`).

## Descent of the morphism

`pointedAnisotropic` gives an étale cover by varying the rational mark.
Given a section of \(F'\), apply \(h_p\) to each of its values. At any
geometric lift, choose a chart whose image contains the base point. The
geometric point lifts to that chart over the same algebraically closed
field. Pulling the test back to the chart gives a neighbourhood on which
the prescribed values come from the chart epimorphism. The resulting
section of \(F\) is itself locally represented by torsor families. Compose
the two neighbourhoods to see that the prescribed assignment belongs to
`locally` on the original test.

The section condition of \(F\) now gives a unique section with these
values. Injectivity of evaluation proves additivity, naturality and
uniqueness of the resulting sheaf map. It also identifies each restriction
with its chart epimorphism, giving the claimed projection identity. To
cancel the global map, restrict an equality of composites to every chart
and cancel there. The restrictions detect equality by separatedness on
the covering family obtained by pulling the charts back to any test.
