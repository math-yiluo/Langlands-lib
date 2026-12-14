# Finite local tests against a commuting operator

`kpFiniteTestProduct` is the product of the integrated local tests on a
Hilbert space, ordered by `Finset.univ.toList` on a finite set of places.
The local actions come from homomorphisms into a common group acting by
isometries. Orbit maps at each place are continuous. Each local group is
second countable, locally profinite, and equipped with a Haar measure.

`exists_kpFiniteTestProduct_trace` assumes that distinct local actions
commute and that occurrences of the specified irreducible admissible
representation at each place separate bounded operators. Fix a bounded
operator $L$ commuting with every local action. Suppose that for every
family $f$ of local Schwartz–Bruhat tests the product $Y(f)L$ is trace class,
where $Y$ denotes `kpFiniteTestProduct`. Then a single complex constant $a$
satisfies

$$
\operatorname{tr}(Y(f)L)=a\prod_p\Theta_{\rho_p,\mu_p}(f_p)
$$

for all these tests. The conclusion allows $a=0$.

This is the untwisted case of `RestrictedTensor.localProd_trace` with the
trace-class hypothesis expressed on test functions. At each place the proof
chooses a smooth rank-one idempotent using an irreducible representation's
nonzero vector. Take $a$ to be the trace after applying their local product
to $L$. Every smooth finite-rank endomorphism of a local representation is a
Hecke operator by `isHeckeOperator_of_isSmoothFiniteRank`. Hence the assumed
trace-class condition supplies the one needed in `localProd_trace`.
`localOperator_commute` supplies commutation with $L$ and
`localOperator_integratedAction` identifies each operator from an integrated
local endomorphism with the corresponding action on the Hilbert space.
The finite-rank traces are the local distribution values by definition.
