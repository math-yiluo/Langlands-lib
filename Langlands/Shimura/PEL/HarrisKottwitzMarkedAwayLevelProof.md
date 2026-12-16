# Constructing the level of a marked Harris tuple

`KottwitzPointCount.markedAwayLevel` proves `MarkedAwayLevelStatement`.
Write \(R\) for the finite adeles away from \(p\) and \(V=R\otimes_{\mathbb Q}A\).

First `comparisonFrame` upgrades the given \(R\)-linear comparison \(\eta\)
to a frame linear over \(A\otimes_{\mathbb Q}R\). On \(V\), \(a\otimes t\)
acts by left multiplication by \(t\otimes a\). The comparison intertwines
left multiplication by \(1\otimes a\) with the rational action of \(a\),
and its scalar linearity handles \(t\). Tensor induction gives the full
linearity. The inverse of the given twist trivialization converts the
source form to the Weil pairing on \(Z\).

Next `exists_marked_frame` precomposes with the Harris similitude
corresponding to \(\operatorname{op}(x^{-1})\). The marking induces a
linear equivalence \(F=T^p(e)\) for the tensor algebra by
`Tate.primeToFiniteAdeleAlgebraIso`. The rational pullback identity and
`rationalWeilAlongHom0BilinearMap_similitude` give
\[
 \langle Fv,Fw\rangle_Z=q\langle v,w\rangle_X.
\]
The diagonal image of \(q\) acts by this same scalar on the away Tate
twist. Applying the inverse of `FormIso.transport` with this twist map
therefore gives a compatible frame \(\xi\) on \(X\) with
\(F\xi(u)=\eta(u x^{-1})\).

`AwayLevel.ofFieldFrame` takes the orbit of \(\xi\) at the source level
and transports it to every geometric point. Paths out of the identity
point are unique over the algebraically closed field, so these orbits
satisfy the transport law. `AwayLevel.ofFieldFrame_orbit_identity`
recovers the original orbit, and postcomposition by \(F\) gives the
required marked orbit.

Finally let \(k=g^{-1}(x^{-1}\gamma x)\). The fixed condition gives
\(k\in H\), where \(H\) is
`U.inverseOpposite.subgroup`. Thus \(\operatorname{op}(k^{-1})\in U\),
and inversion gives \(\operatorname{op}(k)\in U\). This is the element
used in `RightOrbit.mk_eq_mk`. Indeed, functoriality of the rational
Tate map and the Frobenius comparison yield
\[
 F T^p(\pi)\xi(u g^{-1})
 =\eta(u g^{-1} x^{-1}\gamma)
 =\eta(u k x^{-1})=F\xi(u k).
\]
Injectivity of \(F\) gives equality of the two representatives up to
this right action and hence the translated orbit identity.
