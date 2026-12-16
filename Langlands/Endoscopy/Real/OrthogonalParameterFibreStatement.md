# The one or two special classes above an even orthogonal parameter

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §1.5, p. 20,
assert surjectivity with fibres of size one or two from the A-parameters
of $\mathrm{SO}_{2n}$ to those of $\mathrm O_{2n}$. We take $n=m+1$ and
write $\chi$ for the sign character of the Weil group $W$ defining the
discriminant action. The comparison below includes the analogous
L-parameter map and specifies the two cases by outer stability.

## The two maps

For the sources `LSource` and `ASource` of `Parameter.LocalGL`, pull
$\chi$ back by the projection to $W$, giving `lSign` and `aSign`. The
Deligne factor occurs at nonarchimedean places and the final Arthur factor
only in `ASource`. Neither changes the sign. For each source use
homomorphic sections of the corresponding semidirect product, testing the
standard image by `IsL` or `IsA` respectively. Thus semisimplicity and
continuity on $W$ and the appropriate polynomial conditions are imposed,
with bounded Weil image required in the A-case.

`OrthogonalSection.specialConjugacy` uses conjugation by the embedded
complex dual special orthogonal group on the section itself. The quotient
map `standardClass` is well defined because the standard representation
sends such an intertwiner to a general linear intertwiner. The two
specializations `toLClass` and `toAClass` land in the corresponding
`Parameter.LClass` and `Parameter.AClass` of dimension $2n$.

## Image and fibres

`OrthogonalParameterFibreStatement` asserts `HasExpectedFibres` for both
maps. The range consists exactly of classes with a representative
satisfying `ForEvenO` for the indicated complex sign character. This
realizes the full orthogonal parameter set as a subset of the general
linear classes. For every special representative the fibre above its
image is finite, of size one when `Stable` holds and two otherwise.

The size criterion comes from the two components of the orthogonal
group. Once linear equivalence has been identified with full orthogonal
conjugacy, every lift is represented up to special conjugacy by either the
original section or its reflection. These two classes agree precisely
when the nontrivial component preserves the special class. The change of
basis must preserve the local tests when realizing the representative on
the model space.

## Bounded real specialization

`RealTemperedSection` uses the actual `RealWeil` group, the discriminant
character for $r^2=d$ in $\mathbf C$ and the boundedness test `TemperedL`.
`OrthogonalParameterFibreStatement.real_stable` is conditional on the
fibre statement, `OrthogonalSectionStatement` and
`EvenParameterCentralizerStatement`. It uses the given representative to
witness temperedness and applies the size-one clause under stability.
With the additional hypothesis that the dual centralizer is finite, it
invokes `OrthogonalSectionStatement.real_centralizer` to obtain a finite
abelian full centralizer surjecting onto the signs as in Appendix E.1,
pp. 195–196. Finiteness remains a separate hypothesis.
