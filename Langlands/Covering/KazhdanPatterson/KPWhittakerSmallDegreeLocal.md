# Local Whittaker rank bounds in small degree

The local input for the tensor argument is an upper bound at every selected
finite place. The statements below use the number field cover with the
prescribed Steinberg defects and an adelic exceptional character. At a finite
place the local pairing is the inverse norm residue pairing.
`kpExceptionalLocalComponent` transfers exceptionality using the specified
equality of central characters and the diagonal formula for the cocycle.

## From a tame place to the orbit count

`kpFreeDotOrbitImageCount_eq_one_of_tame_rank` chooses a finite place with
$|n|_v=1$, independently of the selected places. Existence of an irreducible
realization supplies a realization to which the assumed tame rank condition
applies. The character is obtained from the given nontrivial adelic character
trivial on the field. The residue-normalized absolute value of $n$ in the
completion is $|n|_v$, by the norm comparison and the formula for the norm
of the field embedding. Thus `kpExceptionalWhittakerDimension`
(Kazhdan and Patterson, *Metaplectic forms*, Theorem I.3.5, p. 79) gives the
rank of this same space as the number of images of free dot-action orbits.
Comparing the two cardinal ranks gives `kpFreeDotOrbitImageCount (r + 1) n c = 1`.

## Transfer at the other places

* For $r=0$, `kpFinitePlaceWhittakerRank_eq_one_of_rankZero` applies
  `kpExceptionalWhittakerExistenceAtCover_rankZero` with this count to
  obtain rank one, with no restriction on residue characteristic.
* `kpFinitePlaceWhittakerRank_le_one_of_quadratic` specializes the hypothesis
  `KPQuadraticExceptionalWhittakerUpperBoundStatement` to a completion with
  $|2|_v\ne1$ for $r=1$ and $n=2$. Injectivity of the field embedding gives
  characteristic zero, and the same norm comparison verifies the dyadic
  hypothesis. This is the upper bound in the double-cover case of
  Kazhdan and Patterson, Corollary II.2.6(b).

`rank_kpWhittakerFunctionals_le_one_of_smallDegree` first handles places
where the rank-one condition holds. At any remaining place the tame
hypothesis and the matrix-size-one argument give $|n|_v\ne1$ and $r>0$.
With matrix size $m=r+1\ge2$, `kpFreeDotOrbitImageCount_eq_one_iff`
(Corollary I.3.6, p. 79) implies either $m+1=n$ with a divisibility condition
or $m=n$. Since $n\le2$, necessarily $m=n=2$. The dyadic transfer now gives
the bound. Applying the resulting assertion to the data of the given
realization yields the desired dimension inequality.
