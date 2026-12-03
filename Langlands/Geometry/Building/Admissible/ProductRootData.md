# Relative roots of a product

Let \(T\subset G\) and \(U\subset H\) be the chosen tori over a field. For
affine groups, `IsMaximalSplitTorus.tensor` proves that their product is
maximal split when both factors are. The two projections of a split
overgroup of \(T\times U\) factor through split subtori of \(G\) and \(H\).
Maximality in each factor gives inverse maps from these subtori to \(T\)
and \(U\), which together give an inverse to the overgroup inclusion.

For smooth affine groups and split \(T,U\), `relativeRoots_tensor`
identifies the product roots with the pullbacks of the roots of the two
factors. A nonzero Lie weight vector has a nonzero projection to at least
one factor. Conversely, the smooth projection of the product group lifts
the corresponding Lie weights of the factor.

On every test scheme, the second projection kills the relative root
subgroup of a nonzero character pulled back from \(T\). After restriction
to \(T\), its image belongs to the subgroup for a nonzero character of a
torus acting trivially on \(H\). That subgroup is trivial by the
contracting cocharacter description. For a character pulled back from
\(U\), `mem_relativeRootSubgroup_tensor_snd_iff` identifies its root
subgroup with the second-factor root subgroup included by \(u\mapsto(1,u)\).
The reverse inclusion uses the centralization of the first torus.

These are relative-root calculations for the product torus used in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma 14.0.4,
printed pp. 491–492, and the valuation construction of §6.1.
