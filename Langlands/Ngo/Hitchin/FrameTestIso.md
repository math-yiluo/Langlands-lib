# Framed torsors on isomorphic families of marked tests

This is a change of coordinates used in studying the rigidified Picard
functor of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6
and Proposition 4.5.7, pp. 62–63. The comparison below is a formal
consequence of restriction of torsors. In particular it applies when two
orders of forming a fibre product give isomorphic families of curves.

For a group scheme over $S$, `FramedTorsor.restrictCompIso` compares two
successive restrictions to restriction along a specified composite, both
on the test over $S$ and on the domain of its mark. After substituting the
composites, naturality follows from naturality for ordinary torsors since
maps of framed objects are determined by the torsor maps. The same argument
gives `restrictIdIso`. For a test isomorphism preserving the mark with
identity map on its domain, `restrict_isEquivalence` uses restriction along
the inverse and these two comparisons to give an equivalence.

Given `D : MarkedTests B S` and $e : D.L \cong L$, `D.transportTests e`
postcomposes each mark with the corresponding component of $e$.
`D.transportComparison e` restricts framed objects from the transported
family to the original one. For a map of parameter tests, both orders of
restriction compare to a single restriction by naturality of $e$. This
supplies the objectwise isomorphisms required by `MarkedTests.Comparison`.
