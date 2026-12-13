# The centralizer of a compact-regular Lie algebra element

Knapp, *Representation Theory of Semisimple Groups* (1986), printed p. 131,
uses the analytic Weyl group of a maximal torus in the compact group, with
its normalizer and centralizer. Here we derive the stabilizer property needed
for the compact Weyl quotient from the Library's linear compact torus theory.
Regularity is required only on compact roots. The stabilizer result assumes
the ambient real reductive group is connected.

* `exists_commuting_log_of_regular` treats a compact connected linear group
  with an invariant positive form. If $g$ fixes $X$, take the identity
  component $H$ of its centralizer in the compact group. A logarithm of $g$
  provides a one-parameter subgroup in this centralizer, so $g$ belongs to
  $H$. In the Lie algebra of $H$, the centralizer of $X$ contains $X$ and
  is commutative by hypothesis. This makes it maximal commutative. The
  compact torus theorem `exists_mem_expUnit_eq_of_commute` now puts $g$ in
  its exponential image, since $g$ commutes with the Lie algebra of $H$.
* `mem_cartan_of_commute_of_compactRegular` expands a commuting compact
  Lie algebra element in a weight basis of the complexified compact algebra.
  Each nonzero weight is a compact root and has nonzero value at $X$, so its
  coefficient vanishes. Taking real parts in the zero root space gives
  membership in the Cartan.
* `exists_cartan_exp_eq_of_compactRegular` combines these facts in the
  maximal compact subgroup, using its connectedness from the Cartan
  decomposition and commutativity of the Cartan algebra.
* `mem_maximalCompact_of_compactCartan_normalizer` works even without
  connectedness of the ambient group. For $n$ normalizing the compact
  Cartan in the identity component, $nX=Yn$ with $X,Y$ skew-adjoint for
  every Cartan element $X$. Taking adjoints shows that $n^\dagger n$
  commutes with $X$, and so does its logarithm. Self-normalization places
  this logarithm in the Cartan, where it is both self-adjoint and
  skew-adjoint. Thus it vanishes and $n$ is in the maximal compact subgroup.
* `compactWeylGroup_mk_eq_one_of_compactRegular` writes a representative
  fixing $X$ as a Cartan exponential. Every compact Cartan subgroup element
  fixes its logarithm under the adjoint action. It therefore commutes with
  the representative, giving the identity class in the quotient.
