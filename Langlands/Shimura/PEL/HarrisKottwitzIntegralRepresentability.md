# Integral representability of the prime-to-\(p\) Harris moduli problem

The datum `Dat : HarrisKottwitzPrimeLocalDatum D C p` specializes Kottwitz's PEL
data to \(B=V=A\), with left multiplication by \(B\). It supplies the order, the
self-dual lattice \(\Lambda_0\) at \(p\), and the integral determinant polynomial.
The determinant condition is taken over
\(\mathcal O_K\otimes_{\mathbb Z}\mathbb Z_{(p)}\) via the Harris embedding of the
reflex field into \(K\). The CM center places these data in Kottwitz's Case A.
`PrimeLocalHyperspecialLevel` records the stabilizer of \(\Lambda_0\) for forming
full levels. The integral functors below use `Dat` and the tame level, as in the
PEL moduli problem in §5, printed pp. 389–391 (PDF pp. 17–19).
[Kottwitz 1992, *Points on some Shimura varieties over finite fields*][Kottwitz]

## Smallness

`TameLevelSufficientlySmall D p U` applies
`AlgebraInvolution.PrimeToLevelSufficientlySmall` to the rational involution of
`D`. It asks for a prime \(\ell\ne p\) at which every finite-order element in the
local image of \(U\) is the identity. This is the Harris–Taylor local condition
with the witness place chosen away from \(p\). The lemma
`TameLevelSufficientlySmall.mono` shows that the same place witnesses smallness
of a subgroup level. [Harris–Taylor 2001, §III.1, printed p. 90 (PDF p. 98)][HT]

Suppose \(U\) lies in the principal congruence level modulo \(N\) on a
prime-to-\(p\) lattice of \(V\), where \(N\ge 3\) and \(\gcd(N,p)=1\). If an odd
prime \(\ell\) divides \(N\), the local image of \(U\) acts by matrices congruent
to the identity modulo \(\ell\). Otherwise \(4\mid N\), and the local image at
\(\ell=2\) is congruent to the identity modulo \(4\). These matrix congruence
subgroups are torsion-free since the \(\ell\)-adic logarithm is injective there
and sends powers to integer multiples. The local action on \(V\) is faithful,
so either place witnesses `TameLevelSufficientlySmall`.

The local condition gives the rigidity used for Kottwitz's small levels. An
automorphism of a leveled tuple acts on the rational Tate modules through the
compact level. Its rational polarization multiplier is positive, is a unit
at \(p\) by the prime-to-\(p\) isomorphism condition, and is a unit away from
\(p\) by compactness, so it equals \(1\). On a geometric fibre the powers of
the automorphism are bounded in the rational endomorphism algebra at the
finite places by the level and the integrality at \(p\), and at the real
place by Rosati positivity. The powers thus belong to a bounded subset of a
fixed lattice in the rational endomorphism algebra. There are finitely many
such powers, so the automorphism has finite order.
The torsion-free local image and faithfulness on the rational Tate module at
the witness prime force the automorphism to be the identity. Rigidity of
abelian-scheme homomorphisms gives the same conclusion over a connected base.

## Functors of points and level maps

`integralLevelFunctor Dat P hAway compatibility U` is the \(U\)-evaluation of
`WithAwayLevel.classTowerPresheaf`. On a locally Noetherian scheme \(Y\) over
\(\operatorname{Spec}(\mathcal O_K\otimes_{\mathbb Z}\mathbb Z_{(p)})\), its value
is the type of componentwise classes of the Harris PEL quadruples with tame
level \(U\).

`IntegralRepresentation` packages a scheme in `PrimeLocalBases K p` and an
isomorphism `represents` from its functor of points, lifted to `Type 1`, to
`integralLevelFunctor`. Its map to the base is `structureMap`. The definition
`universalClass` evaluates `represents` at the identity of the representing
scheme. The abelian scheme of a representative of this class gives the
universal abelian scheme in the prime-to-\(p\) isogeny category. The lemma
`represents_hom_app` identifies the class of any point with the pullback of
`universalClass` along that point.

`IntegralRepresentabilityStatement` asserts existence at every sufficiently
small \(U\). It requires the structure map of each representing scheme to be
smooth, separated and of finite type, with finite type expressed by
`LocallyOfFiniteType` and `QuasiCompact`. In §5, p. 391, Kottwitz uses
representability relative to Mumford's moduli space and Grothendieck–Messing
deformation theory. The finite type conclusion is on p. 392. The passage to
the Harris base uses base change. To work at a level satisfying the local
smallness condition, one can take an open normal subgroup inside a principal
congruence level and descend the finer moduli scheme along the free finite
quotient action. [Kottwitz 1992, §5, printed pp. 391–392 (PDF pp. 19–20)][Kottwitz]

`IntegralRepresentation.levelMap` takes a transporter arrow \(f:U\to W\) and
representations at both ends. Full faithfulness of lifted Yoneda realizes
the natural transformation given by the presheaf at \(f\) as a map of these
schemes. `uliftYoneda_map_levelMap` records its functor of points.
`IntegralLevelMapFiniteEtaleStatement` asserts `IsFinite` and `Etale` for the
underlying scheme map at any such arrow between sufficiently small levels.
With \(g=f.\mathrm{element}\), the arrow factors as the translation to
\(g^{-1}Ug\) and the inclusion into \(W\) in the Library's transporter group.
Section 6 gives an isomorphism for the translation and an étale covering for
the inclusion. The index of the inclusion is finite since the smaller level
is open and the larger level is compact. [Kottwitz 1992, §6, printed p. 392 (PDF p. 20)][Kottwitz]

[Kottwitz]: https://doi.org/10.1090/S0894-0347-1992-1124982-1
[HT]: https://press.princeton.edu/books/paperback/9780691090924/the-geometry-and-cohomology-of-some-simple-shimura-varieties
