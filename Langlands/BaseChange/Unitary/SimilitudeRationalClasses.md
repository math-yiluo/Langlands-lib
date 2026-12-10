# Rational classes above adelic similitude norms

`SimilitudeAdelicNormFibreCount` uses the ordinary adelic stable fibre and the
adelic twisted norm fibre of a regular rational parameter on the compact
inner form. Each is a quotient by conjugation on the actual norm-one
adelic group, with the generator acting on the upper group. Rational
lifts of an adelic class are quotiented by the corresponding rational
subgroup. For an upper rational point with regular elliptic norm at the
cutoff, `SimilitudeRationalNormDescent` gives an ordinary rational stable
parameter with the prescribed local norm class at every place.

The field \(P\) of the regular ordinary centralizer lies in the division
algebra over the CM field \(M\). Its involution-fixed field \(K\) has degree
\(n\) over \(k\), and \(P=K\otimes_k M\). In the twisted case the ordered norm
generates a field over \(ML\). The action of the twisted generator descends
this field with its norm element and involution. At split places the cyclic
product describes the local embeddings. At the other places the group is
quasi-split and the local norm criterion supplies the embeddings. The
rational embedding uses Prasad and Rapinchuk, *Local-global principles for
embedding of fields with involution into simple algebras with involution*,
Theorem 4.1, preprint p. 13. The local input is Labesse, *Cohomologie,
stabilisation et changement de base*, Astérisque **257** (1999),
Theorem 2.4.2, p. 56. For the class description and centralizer transports
see Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math.
J. **49** (1982), §3, pp. 788–789 and Proposition 5.7 and Lemma 5.8,
pp. 804–806.

The centralizer torus has equation \(N_{P/K}x=\lambda\) for \(x\) in the
restriction of scalars from \(P\) and \(\lambda\) in the base scalar group.
The exact sequence of tori given by \((x,\lambda)\mapsto N_{P/K}x/\lambda\)
identifies rational \(H^1\) with \(K^\times/(N_{P/K}P^\times\cdot k^\times)\).
The adelic version replaces the field unit groups by idèles. Localization
comes from the principal-idèle embedding. Dividing also by principal idèles
gives the obstruction on the class modules. Its quadratic Artin sign is
computed by the idèle norm to \(k\) in even rank. The image is trivial in odd
rank. The upper cocentre map restricts this sign to the cyclic extension,
so it raises it to the \(l\)-th power. The upper kernel has order
\(e=\gcd(2,n,l)\). This norm calculation uses
`quadraticIdeleNormObstruction_eq_one_iff` and `cyclicHasseNorm`. The
cohomological orbit and obstruction descriptions come from Clozel,
*The fundamental lemma for stable base change*, Duke Math. J. **61**
(1990), (6.6)–(6.19), pp. 285–290.

An ordinary adelic class has \(m=|\ker(\mathrm{loc})|\) rational lifts.
An upper adelic class has \(m\) when the obstruction is trivial and zero
otherwise. In the case \(e=2\), changing the local class at the inert
stabilizing place translates the obstruction by either sign.
`IsSimilitudeStabilizerInvariant` identifies the boundary of the local
determinant norm coordinate of the supported idèle with the relative
cocycle of a geometric twisted conjugator \(h\) between the two local
classes. Over the local algebraic closure, a norm preimage \(b\) gives
the cocycle values \(b\rho(b)^{-1}\). The embedding of the regular
centralizer and the norm conjugator carry these to \(h\rho(h)^{-1}\).
The obstruction of the second adelic class is the obstruction of the
first multiplied by the Artin sign of this idèle. This relative formula
applies even when the initial class has no rational lift. The variation
is a bijection of adelic classes preserving their local classes elsewhere.
Its arithmetic input is the quadratic norm equation on the local factors
of \(K\). Ellipticity supplies a nonsplit factor and the diagonal scalars
contribute an even total sign.

`SimilitudeStableBaseChangeGeometricComparison` uses the coefficients in
the two simple geometric expansions on a fixed stable fibre. The
compatible centralizer measures come by transport from a common Haar
measure, and for rational terms the transport identifies the rational
subgroups. The common rational quotient volume \(V\) is taken from the
ordinary parameter with that Haar measure. The unrestricted adelic sums
use one representative for each class with nonzero orbital integral.
Constancy at the stabilizing place makes the sum invariant under the sign
translation. The weights on these sums are \(mV\) downstairs and \(mV/e\)
upstairs. Clozel's indicator averages are in (6.14) and (6.17),
pp. 288–289, and (6.22), p. 291. See also Haines, *The base change
fundamental lemma for central elements in parahoric Hecke algebras*,
arXiv:0808.3426v3, Lemma 8.4.1, p. 48.

On a nonempty upper fibre, `SimilitudePrescribedOrbitalFactorization`
uses the local quotient measures to form the ordinary and twisted stable
sums \(O_v\) and \(U_v\) at each finite place. Their measures agree with
those of the finite match on the enlarged retained set \(R\). Beyond \(R\)
the matching unit sums are normalized to one by rescaling the compatible
centralizer measures at good places. The real quotient measures use
centralizer Haar transported by the cyclic norm conjugator. The ordinary
averaged real orbital integral \(A\) uses the average of the real test
along the diagonal positive scalars with \(dr/r\). The twisted real
average uses the same Haar.

`SimilitudeDiagonalHaarComparison` gives the conversion of each trace
formula's positive measure to \(dr/r\). The full orbital quotient measures
absorb the scalars converting the norm-one averages. The power map
\(r\mapsto r^l\) on the diagonal sends \(dr/r\) to \((1/l)dr/r\) as a
pushforward, so cyclic-product matching gives the upper real orbital
average \(A/l\). The product measures and the restricted product of
regular fibres give the outside factor
\[
C=A\prod_{v\in R\setminus\{v_0\}}O_v.
\]
The two adelic stable sums are \(C O_{v_0}\) and \((C/l) U_{v_0}\).
Cancellation requires a nonzero \(A\) and nonzero retained finite sums
away from \(v_0\). For extraction, one chooses the outside tests with
these nonzero values on the selected norm fibre. Fully matched tests give
zero on both sides when the adelic upper fibre is empty. The product
expansion and use of nonzero local factors follow Clozel 1990,
(6.18)–(6.19), pp. 289–290, and §6.3, pp. 293–295.
