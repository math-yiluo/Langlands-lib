# A factor outside type A from a parabolic orbit intersection

`GaloisParabolicOrbitNonTypeAFactorStatement` concerns a semisimple
anisotropic group \(G\) over a characteristic-zero field \(k\). Over a
finite Galois extension \(K/k\), assume \(G_K\) has a split pinning of torus
dimension \(r\le 8\) and a proper dynamic parabolic \(P\) of Lie codimension
at most \(c\). If
\[
 r^2+[K:k]c < \dim \operatorname{Lie}(G_K),
\]
then a finite separable extension of \(k\) carries a simply connected
absolutely almost-simple anisotropic group of absolute rank less than \(r\)
whose actual Cartan matrix has no type A numbering. The conclusion
`ExistsAnisotropicNonTypeAGroupBelowRank` records these properties of the
group obtained from the derived subgroup.

The theorem `galoisParabolicOrbitNonTypeAFactor` uses the connected reductive
subgroup \(H\) from the descended Galois orbit intersection. Over the
separable closure of \(k\), the chosen parabolic contains the image of \(H\).
The maximal torus of \(H\) has dimension at most \(r\), and
`properParabolicSimpleRank` gives simple rank less than \(r\) for its
derived subgroup. The zero-cocharacter case of the derived Levi pinning
identifies the roots of \(H\) with those of its derived subgroup. The
type A root count would then give Lie dimension at most \(r^2\) if every
derived component had type A. This contradicts the lower bound from the
orbit, since Lie dimension is unchanged by the extension.

The chosen component outside type A gives a simply connected absolutely
almost-simple factor over a finite separable extension by
`semisimpleTitsComponentFactor`. Anisotropy passes to the derived subgroup
through its closed embedding in \(G\) and then to the realized factor.
Its absolute simple rank and Cartan entries are those of the component.

This is the dimension argument for \(E_7\) and \(E_8\) in Platonov and
Rapinchuk, *Algebraic Groups and Number Theory* (1994), §6.8, Lemma 6.32,
printed pp. 380–381, with the descent to a single factor made explicit.
