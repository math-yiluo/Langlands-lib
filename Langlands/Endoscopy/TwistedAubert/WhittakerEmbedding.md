# The Whittaker-normalized inclusion in the standard induction

The inclusion used in the twisted Aubert calculation of AGIKMS §4.1
must respect the operators with the Whittaker normalization of §1.4.
`Embedding.ofWhittaker` proves this from an ordinary injection \(i\)
of an irreducible representation \(U\) into the standard induction \(V\),
with the same automorphism on the two groups. The operators on \(U\) and
\(V\) must fix nonzero functionals for the same Whittaker character.

For positive degree, `Columns.whittakerLine` identifies the functional
space of \(V\) with a line. It uses supercuspidal Kirillov on each column,
inheritance of Whittaker type by normalized induction, and transport
through the specified equivalence with \(V\).

Write \(\ell,\Omega\) for the preserved functionals on \(U,V\). The
existence of \(\ell\) implies local constancy of the character. Since
the upper unipotent subgroup is a limit of compact subgroups, \(\ell\)
extends along **every** injective intertwiner \(f:U\to V\). The line
property gives \(\ell=c\,\Omega\circ f\) for some \(c\ne 0\).

Apply this first with \(f=i\). Then \(\Omega\circ i\) is invariant under
the operator \(T_U\). The ordinary intertwiner
\[
  d=T_V^{-1}iT_U-i
\]
is consequently annihilated by \(\Omega\). If \(d\ne0\), irreducibility
makes it injective. Extending \(\ell\) along \(d\) would give \(\ell=0\).
This proves `commute_of_functionals` and hence the twisted compatibility
of the original injection.
