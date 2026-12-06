# Sections of a finite free sheaf of modules

`freeSectionsBasis` associates a basis of sections to a finite free trivialization and an object of the site. The basis vector for an index is the image of the section \(1\) under the corresponding summand inclusion followed by the trivialization, as recorded by `freeSectionsBasis_apply`.

The evaluation functor is additive and therefore preserves finite coproducts. The coordinate module, with inclusions along its standard basis, has the coproduct property by linear extension from that basis. Comparing the two coproducts identifies their generators and gives the basis of sections. Finiteness of the index set allows the empty family as well.
