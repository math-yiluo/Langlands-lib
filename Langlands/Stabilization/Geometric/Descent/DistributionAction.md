# Conjugation of distribution indices by rational components

Arthur, *A stable trace formula I*, §1, pp. 16, 18–19, requires
conjugation invariance and fixes bases compatible with Jordan
decomposition (1.3). In *A stable trace formula II*, §1, pp. 11–12,
he uses a finite group orbit for the ambiguity of the unipotent part.
Here is the action on the indices, conditional on the precise closure and
invariance properties of the tests and basis.

## Hypotheses

Write $L$ for `localLifts q x` and $N$ for the kernel of the projection
onto `LocalRationalComponents x`. The kernel calculation in `LocalLifts`
identifies $N$ with the product of the local descendant point groups in
the ambient group. Take a complex vector space $V$, a linear evaluation
map $R:V\to (N\to\mathbb C)$ and a family of distinct linear forms
$E_i$ on $V$. In the application $R$ records the values of a test on the
descendant and the forms are normalized unipotent distributions.
`ConjugateTest R g f t` means

$$
 (Rt)(y)=(Rf)(gyg^{-1})\qquad(y\in N).
$$

`ConjugationCompatible` requires existence of a test $t$ for each $g,f$,
inner invariance $E_i(f)=E_i(t)$ for $g\in N$, and preservation of the
chosen family. The last condition means that for each $g,i$ a label $b$
exists with $E_b(f)=E_i(t)$ for every such pair of tests. This includes
preservation of the normalization, with no extra factor. It is an
explicit hypothesis on the choice of basis. The test need not be unique.

## Construction

Existence of tests and injectivity of $E$ show that the resulting label
is unique. Pullback by a product $gk$ factors by pulling back first by
$g$, then by $k$. Thus the label maps multiply in the order $g,k$.
Inner invariance makes every element of $N$ act trivially, in particular
the identity. Inversion in $L$ now gives the inverse permutations.

`action` factors the permutation homomorphism through $L/N$ and uses
`localLiftQuotient` to identify this quotient with the rational component
group. `action_projection` computes the action on any lift. Surjectivity
of the projection gives `mem_orbit_iff`, which tests membership by the
transformation of the actual linear forms under some lift. The orbit is
a finite set of distinct labels, allowing sums over an orbit to count
each label once even when it has a nontrivial stabilizer.
