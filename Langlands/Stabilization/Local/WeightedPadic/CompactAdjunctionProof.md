# Proof of compact Hermitian adjunction

`StandardChart.compactAdjunction` uses a norm similitude and the two fixed
Hermitian coefficients to compare the operators. All pairings in the proof
are conjugate linear in their first argument.

## Similitude on a common open set

`generic_similarity` takes the product of regular factors giving irreducibility
of the two normalized inductions, the denominator of the forward family and
the inverted denominator for an auxiliary reverse family on the contragredient.
The construction of the auxiliary family uses admissibility and the invariant
form. Each factor is nonzero, and the regular functions form a domain.

For a unitary parameter off this zero set, the forward operator is bijective
by irreducibility and nonvanishing. The inductions for the contragredient at
the inverse parameter are irreducible by duality, giving bijectivity for the
auxiliary reverse operator as well. These are the generic locus hypotheses
of `exists_compactForward_similitude`. Thus the forward compact operator $J$
is surjective and multiplies norms by a positive real number $r$.

We also exclude the zeros of the denominator of the reverse family on the
original representation. For this reverse operator $O$, the scalar composition
lemma of `ReturnScalar` gives $OJ=s\,\mathrm{id}$ by irreducibility of the source.

## Determining the constant

`adjunction_of_tests` applies the complex polarization identity in the two
fixed norm models to obtain
$\langle Ju,Jx\rangle=r^2\langle u,x\rangle$. Writing $y=Ju$ gives

$$
\langle Oy,x\rangle=\frac{\overline{s}}{r^2}\langle y,Jx\rangle.
$$

By `hermitianTests`, a single pair $f,g$ has constant nonzero coefficients
$c=\langle g,Jf\rangle$ and $d=\langle f,Og\rangle$. Hence
$\overline{s}/r^2=\overline d/c$ on the entire common open set of unitary
parameters. `compactNormModel_inner` identifies the inner products used here
with the compact probability pairings in the statement.
