# Finite group invariants in a long exact sequence

`InvariantsLocalizationStatement` is a linear algebra reduction for
the comparison of lattice refinements in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §8.1, pp. 139–140. In this application the
maps between long exact sequences are pullbacks along finite étale
covers and the finite group acts by covering transformations.

Over a field of characteristic zero, let
\[
 \cdots\longrightarrow C_{i-1}\longrightarrow A_i
 \longrightarrow B_i\longrightarrow C_i
 \longrightarrow A_{i+1}\longrightarrow\cdots
\]
be a `LongExactRow`. Take another such row with primed terms and a
map \((a,b,c)\) from the first to the second, commuting with all arrows.
Suppose a finite group acts linearly on the primed terms, compatibly
with every arrow. Assume the images of \(b_i\) are fixed pointwise.
If \(a_i\) and \(c_i\) are injective with images exactly the fixed
subspaces in every degree, then \(b_i\) has the same property in
every degree.

Indeed averaging any preimage of an invariant vector produces an
invariant preimage. Taking invariants in the second row therefore
preserves exactness. The five lemma applies to the five displayed
terms with the invariant subspaces as targets. The reduction imposes
no dimension or boundedness hypotheses.
