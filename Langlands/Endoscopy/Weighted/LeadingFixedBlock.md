# Combining leading blocks with a fixed centralizer test

`Inherited.Centralized.CommonAt` expresses a pair of expansions at one grade test $\psi$. The leading position, depth and function are fixed. A common complex coefficient and a common list of proper Levi corrections are existentially quantified. Each field supplies its own local witnesses and its own integral identity through `Evaluates`. This condition does not assert equality of the two integrals.

The definition isolates the finite linear algebra of adding the terms in Waldspurger, *Changement de caractéristique et intégrales orbitales pondérées*, §6.9, pp. 1807–1809. In particular, the existence of an expansion with an unspecified leading function on each face would not by itself give a common expansion at $\psi$.

In each field, `eval_iff` separates evaluation of the individual corrections from summation of the resulting complex numbers. `eval_add` concatenates the two lists, proves the required local properties separately on the two parts and adds the leading coefficients. The paired version `CommonAt.add` uses the same concatenation in both fields. The zero block has empty correction list. Real scaling follows from `Evaluates.scale`.

Induction on finite sets gives `CommonAt.sum`. Applying this twice and scaling each nonzero term gives `CommonAt.sumFaces` for the face expansion of `LeadingFaceSum`. This argument requires the two realizations of the centralizer position for the range identities of the leading test. `CommonAt.exists_block` then forgets the prescribed test to give the existential form used in `LeadingBlockStatement`.
