# Changing the patch diagram

For two spans $U\leftarrow K\to D$ and $U'\leftarrow K'\to D'$ over
the same scheme $S$, a `Patch.Refinement` consists of arrows
$u:U'\to U$, $d:D'\to D$, $k:K'\to K$ commuting with the two legs.
No open immersion or cartesian condition is required.

`Refinement.pull` restricts the two torsors along $u$ and $d$. On the
overlap, `square` compares restriction along the two paths of each
commuting square. It uses the composition isomorphisms of
`FppfTorsor.reindex` and the equality of composites. The overlap map
is the left comparison, the restriction of the old overlap map along
$k$, and the inverse right comparison, in that order. Naturality of
the comparisons and the old overlap square give the condition on arrows.

`Refinement.restrictIso` compares restricting a global torsor and then
applying `pull` with restricting directly to the new diagram. Its two
components are the pullback comparisons on $U'$ and $D'$. The proof
tests their compatibility on the overlap after projection to the
original torsor. Two applications of pullback extensionality justify
this test. `square_fst` and `pull_e_fst` then reduce the equality to
the projection identity `restrictPatch_e_fst` on the old diagram.
Naturality follows independently on the two pieces.

This is a construction from the pseudofunctor of scheme torsors and
the explicit patching groupoid. It uses no effectivity assumption.
