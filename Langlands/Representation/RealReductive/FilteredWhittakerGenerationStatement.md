# Generation by the bottom of a Whittaker filtration

`Langlands.RealReductive.FilteredWhittakerGeneration` is a linear algebra
criterion for generating a space of generalized Whittaker vectors by the
ordinary ones. Let \(V\) be any complex vector space, with subspaces \(F_m\)
indexed by integers and zero in negative degrees. Consider finitely many
operators \(N_i,T_i\) with positive integer weights \(w_i\), in a fixed
order. Assume the following conditions.

* \(N_i F_m\subset F_{m-w_i}\) and \(T_i F_m\subset F_{m+w_i}\).
* For \(m>0\), if \(v\in F_m\) and \(N_i v\in F_{m-w_i-1}\) for all \(i\),
  then \(v\in F_{m-1}\).
* For \(j>i\), the commutator \([N_j,N_i]\) is in the span of the \(N_k\)
  with \(k>j\) and \(w_k=w_i+w_j\).
* For \(j\ge i\),
  \[
  ([N_j,T_i]-\delta_{ij}I)F_m\subset F_{m+w_i-w_j-1}.
  \]

Then every subspace \(S\) containing \(F_0\) and stable under the \(T_i\)
contains every \(F_m\). Neither monotonicity nor exhaustiveness of the
sequence of subspaces is required.

The intended example takes \(N_i\) to be the action of a homogeneous
nilpotent Lie algebra basis element \(X_i\) minus its character value,
in order of increasing weight. One can take \(F_m\) to consist of vectors
killed by every word in the \(N_i\) of total weight greater than \(m\).
Then \(F_0\) is the joint kernel, and the second condition follows by
applying the rightmost letter of a word first. The third condition reflects
addition of weights under Lie brackets. The last condition models a choice
of operators of Lie degree \(1-w_i\) dual to the \(X_i\) under the character
of the bracket. All operator conditions are hypotheses here.

The criterion comes from successive elimination of the \(N_i\) in reverse
order. At each index the last condition gives the relation
\([N_i,T_i]=I\) up to terms of smaller degree. Positivity of the weights
allows a finite recursion to invert \(aI+T_iN_i\) up to such terms for
each positive integer \(a\). This is an internal algebraic step for
reducing generalized Whittaker functionals, such as weighted Jacquet
integrals, to ordinary ones.
