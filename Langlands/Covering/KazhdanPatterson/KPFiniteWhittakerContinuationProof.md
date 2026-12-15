# The finite Whittaker coefficient for smooth sections

`kpFiniteWhittakerContinuation` proves `KPFiniteWhittakerContinuationStatement`,
the formulation of Kazhdan–Patterson, Corollary II.2.4, for the Hilbert symbol
cover over a totally imaginary number field. The argument passes from
archimedean compact-finite sections to smooth sections at the level of the two
scalar identities in the corollary.

## Choice of the finite coefficient

Choose entire Jacquet continuations $J_v^0$ by
`exists_isKPComplexEntireJacquetContinuation`. Restrict the prescribed Eisenstein
continuation to the compact-finite submodule and apply
`kpFiniteWhittakerContinuationKFinite` with these local continuations. Indeed,
for each compact-finite tuple of flat families the assumed extension of the
finite factor gives a genuine section. The section itself is compact-finite by
`IsKPComplexSectionFactorization.isInfiniteCompactFinite`. Thus the compact-finite
corollary supplies a positive constant independent of the finite factor and,
for each such factor, a function $\Phi$ on a dense open $V$ with all the stated
analyticity and singularity properties. Keep this same constant, function and
set throughout.

## Regular parameters

Write $N(\nu)=\prod_v N_v(s_v+\nu)$ for the product of the complex normalizing
factors. `normalization_meromorphic` writes it as a quotient of entire products
of reciprocal Gamma and local $L$ factors. The denominator is nonzero at a
simultaneously dominant translate, so its nonvanishing locus $Z$ is open dense.
For a tuple $F$ let $C_F(\nu)=\prod_v J_v^0(s_v+\nu)(F_v(s_v+\nu))$. This is
entire. Write $q$ for the power of $\pi$ times the product of the shifted
completed root $L$-functions in the statement.

For compact-finite data the identity
$$\Phi(\nu)N(\nu)C_F(\nu)=q(\nu) W(\mathrm{Eis}_\nu f)$$
holds on a nonempty open set depending on the data. The right side is
meromorphic by the compact-finite Theorem II.2.3 and the root analyticity
conditions on $V$. The meromorphic identity theorem therefore gives the identity
on all of $V\cap Z$ for every compact-finite tuple. This common domain is
important when taking limits of tuples.

At each parameter there, `transfer_regular` uses `smooth_transfer` to extend the
identity to smooth factors. In positive rank `kpWhittakerUnitaryAverageEvaluation`
gives continuous unitary tests for the scaled Whittaker functional, so
`KPUnitaryAverageEvaluation.transfer` applies the simultaneous approximation of
sections and Jacquet values one complex place at a time. In rank zero the local
group is a singleton, so every factor is already compact-finite. Finally, for
each smooth tuple intersect $V\cap Z$ with the translated dense open sets on
which the given $J_v$ agree with $J_v^0$ on that family. The archimedean product
agrees with $N C_F$ there, giving its required meromorphy and the identity.

## Exceptional residue

Exceptionality forces $s_v$ into the open dominant chamber at every place.
There $J_v^0$ evaluates to the coordinate Jacquet integral. For an exceptional
residue map $\theta$, restrict its defining limit to compact-finite sections.
Choose compact-finite reference families with nonzero Jacquet product at the
base point by `exists_kpComplexKFiniteFlatFamily_jacquetIntegral_ne_zero`.
Dividing their limit formula by this product yields a limit $b$ of the finite
$L$-normalized $\Phi$ along $V$ at zero. Density makes the filter nontrivial,
so uniqueness of limits gives $a W(\theta f)=b C_F(0)$ for every compact-finite
tuple. `transfer_limit` extends this identity by the same averaging argument,
using `kpThetaResidueContinuity` for the group continuity of the residue in
positive rank. Multiplication by the fixed Jacquet product now gives the claimed
limit along the original $V$, including when that product vanishes.
