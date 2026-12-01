# Neighbourhoods of one, roots and Teichmüller lifts

Notation is that of `Langlands.KTheory.MooreSymbol.UnitLevels`: \(F\) is a
nonarchimedean local field with normalized valuation \(\nu\), \(U_j\) is
`unitLevel F j` and \(q\) is the order of the residue field.

## Inverse function theorem

`image_pow_mem_nhds_one_of_natCast_ne_zero` holds over any complete nontrivially
normed field \(K\): if \(N\neq0\) in \(K\), the \(N\)-th power map on \(K^\times\)
sends neighbourhoods of \(1\) to neighbourhoods of \(1\). The derivative of
\(x\mapsto x^N\) at \(1\) is \(N\neq0\), so the one-variable inverse function
theorem `HasStrictDerivAt.map_nhds_eq` shows that the map sends the
neighbourhood filter of \(1\) in \(K\) onto itself; the units carry the
subspace topology (`Units.isEmbedding_val₀`). This is the argument of
`Langlands.Global.AdelicFunctoriality.image_pow_mem_nhds_one`, with the
hypothesis "characteristic zero" replaced by \(N\neq0\) in \(K\).

## Levels as neighbourhoods

The proofs use the norm `Langlands.LocalGalois.localNormedField F`, whose
topology is the given one; `localNorm_le_iff` compares its norm with \(\nu\).
`unitLevel_mem_nhds`: every \(U_j\) is a neighbourhood of \(1\) in \(F^\times\),
since it contains the units in the closed ball of radius \(\|\pi^{j+1}\|\)
around \(1\). `exists_unitLevel_subset_of_mem_nhds`: every neighbourhood of
\(1\) contains some \(U_M\) with \(M\ge1\), because \(\|\pi\|^M\) tends to zero.
Together with the inverse function theorem, `exists_unitLevel_subset_pow` gives,
for \(N\neq0\) in \(F\) and every \(j\), a level \(M\ge1\) all of whose elements
are \(N\)-th powers of elements of \(U_j\).

## Successive approximation

`unitLevel_le_sup_of_step`: for a subgroup \(H\le F^\times\), if
\(U_j\le H\,U_{j+1}\) for all \(j\ge j_0\), then \(U_{j_0}\le H\,U_M\) for all
\(M\ge j_0\). `unitLevel_le_of_step` adds the hypothesis \(U_M\le H\) for one
\(M\) and concludes \(U_{j_0}\le H\). `mem_sup_of_div_mem` is the membership
criterion \(y\in H,\ x/y\in K\Rightarrow x\in H\sqcup K\) in a commutative group.

## Roots

`powLevel N j` is the subgroup of \(N\)-th powers of elements of \(U_j\).

- `unitLevel_le_powLevel_of_residue`: if \(m\neq0\) in the residue field and
  \(j\ge1\), every element of \(U_j\) is the \(m\)-th power of an element of
  \(U_j\). On each graded piece the \(m\)-th power map is multiplication by
  \(m\) (`grade_pow`), which is bijective, and deep levels are \(m\)-th powers
  by `exists_unitLevel_subset_pow`. This is the root statement of J. Milnor,
  *Introduction to Algebraic K-Theory* (1971), Appendix, Lemma A.3, printed
  p. 167.
- `unitLevel_add_le_powLevel`: let \(p\) be a prime with
  \(\nu(p)=\exp(-e)\). If \(j\ge1\) and \((p-1)j>e\), every element of
  \(U_{j+e}\) is the \(p\)-th power of an element of \(U_j\). On the graded
  pieces the \(p\)-th power map \(U_k\to U_{k+e}\) for \(k\ge j\) is
  multiplication by the nonzero residue of \(p/\pi^e\), by
  `pow_prime_mem_unitLevel_and_grade`. This is the first statement of Milnor's
  Lemma A.4, printed pp. 167–168.

`natCast_ne_zero_of_residue` passes from \(m\neq0\) in the residue field to
\(m\neq0\) in \(F\).

## Teichmüller lifts

`valuation_eq_one_of_pow_eq_one`: a unit with \(\eta^N=1\), \(N\neq0\), has
valuation one. `exists_teichmuller`: every nonzero residue class \(r\) is the
residue of a unit \(\eta\) with \(\eta^{q-1}=1\). Lift \(r\) to a unit \(c\);
then \(c^{q-1}\in U_1\), and since \(q-1\) is prime to the residue
characteristic, \(c^{q-1}=w^{q-1}\) with \(w\in U_1\). Put \(\eta=c/w\). This is
the splitting of \(\mathcal O^\times\to k^\times\) in the proof of Milnor's
Lemma A.3.
