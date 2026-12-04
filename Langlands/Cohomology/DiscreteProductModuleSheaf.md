# Module sheaves repeated on the copies of a discrete product

`Langlands.Cohomology.DiscreteProductModuleSheaf` treats a space `X` with a
homeomorphism `e : X ≃ₜ I × Y` onto the product of a finite discrete space `I`
and a space `Y`. Given a sheaf `F` of `R`-modules on `Y`, it builds the sheaf on
`X` that is `F` on every copy of `Y`, and computes its sections, its
restriction to a copy and its ordinary cohomology. Spaces, `I` and the ring are
in one universe `u`.

## Main declarations

- `copyOpen e j`: the clopen copy `{x | (e x).1 = j}`; `copyHomeomorph e j` its
  homeomorphism with `Y` (sending `y` to `e.symm (j, y)`); `copyInclusion e j`
  the resulting map `Y ⟶ X`.
- `pairwise_copyOpen e` and `iSup_copyOpen e`: different copies are disjoint and
  the copies cover `X`.
- `replicatedSheaf e R F`: the limit over `Discrete I` of the pushforwards of `F`
  along the maps `copyInclusion e j`.
- `replicatedSheafSectionsIso e R F O`: for an open `O` of `X`, the sections over
  `O` are the product over `j` of the sections of `F` over
  `productComponentOpen e O j`, the preimage of `O` in the `j`-th copy (Library
  module `Langlands.Topology.DiscreteProductCoverOpens`);
  `replicatedSheafSectionsIso_hom_apply` and `replicatedSheafSectionsIso_restrict`
  compute its components and show that it commutes with restriction.
- `replicatedSheafRestrictionIso e R F j`: the restriction of the replicated
  sheaf to `copyOpen e j` is isomorphic to the pushforward of `F` along the
  homeomorphism `copyHomeomorph e j`.
- `replicatedSheafCohomologyIso e R F n`: the ordinary cohomology of the
  replicated sheaf in degree `n` is the product, indexed by `I`, of copies of
  the ordinary cohomology of `F` on `Y`.

## Proof

Evaluation on an open preserves limits, so the sections of the replicated sheaf
are the product of the sections of the pushforwards, and the pushforward along
`copyInclusion e j` evaluated at `O` is `F` on the preimage of `O`. For an open
contained in one copy all other preimages are empty, their section modules are
zero, and projection to the remaining factor is an isomorphism; on opens of
`copyOpen e j` these projections are natural, which gives
`replicatedSheafRestrictionIso`. The copies form a finite disjoint open cover,
so `disjointOpenCohomologyIso` (`Langlands.Cohomology.DisjointOpenCohomology`)
writes the cohomology as a product over the copies; on each copy the
restriction is the transported sheaf, and the Library isomorphism
`SheafCohomologyHomeomorph.ordinaryCohomologyIso` identifies its cohomology with
that of `F`.
