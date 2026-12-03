# Pullback of a relative class

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes appearing in the squares and their
pastings are separated and of finite type over \(\operatorname{Spec} k\).
The constructions use bounded constructible derived categories with
\(\overline{\mathbf Q}_{\ell}\) coefficients, represented in Lean by
`Profinite.padicAlgClRingObj ℓ`.

For a cartesian square with horizontal maps \(g':X'\to X\) and
\(g:Y'\to Y\) and vertical maps \(f'\) and \(f\), a class
\(\gamma:\mathbf 1_X\to Rf^!C\) pulls back to
\(\mathbf 1_{X'}\to Rf'^!Lg^*C\). The map `pullbackRelativeClass` uses
the unit isomorphism of ordinary pullback to pull back \(\gamma\),
then applies exceptional base change.

`pullbackRelativeClass_naturality` follows from naturality of the
exceptional base-change transformation in \(C\).
For horizontal pasting, the composite of the two monoidal unit
isomorphisms agrees with the unit isomorphism for the composite
pullback. `pullbackRelativeClass_paste_horiz` applies that identity
together with naturality of the ordinary pullback comparison and the
horizontal pasting law for exceptional base change. For vertical
pasting, `pullbackRelativeClass_paste_vert` applies the corresponding
exceptional pasting law and cancels the comparison for the composite
exceptional pullback with its inverse.

The map `relativeSupportedClass` starts with a class on a fixed support
\(W\to A\) with coefficients \(C\) and pulls it back along \(F:X\to A\).
If \(i:Z\to X\) is the pulled-back support and \(p:X\to T\), the supplied
morphism \(\theta:LF^*C\to Rp^!K\) changes the coefficients. Composition of
exceptional pullbacks gives a class \(\mathbf 1_Z\to R(p\circ i)^!K\).
In `pullback_relativeSupportedClass`, the vertical pasting law transports
that composition and the horizontal pasting law compares the iterated
pullback of the fixed support with the pullback along the composite.
Naturality gives the transport of the coefficient comparison.
