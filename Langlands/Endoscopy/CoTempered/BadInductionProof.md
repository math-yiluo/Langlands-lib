# Proof of uniqueness after irreducible induction

`Langlands.Endoscopy.CoTempered.badInduction` proves `BadInductionStatement`.

First `StandardModules.Occurs.eq_of_equiv` compares an irreducible subquotient with a given irreducible model of the full induction. Map the invariant subspace onto the subquotient and inject it into the full model. This injection has nonzero image because the quotient is nonzero. Irreducibility makes the injection surjective. Its inverse followed by the quotient map is a surjection between irreducibles, hence an isomorphism, which identifies their classes.

Each inclusion from the central splitting has a left inverse, so each listed class is a central member. Apply the occurrence hypothesis to any central member. By the preceding argument its corresponding irreducible subquotient has class $\pi$. This gives the asserted standard data for $\pi$ with that member as tempered part. Choose one class from the nonempty splitting. It is tempered by the definition of a standard module, and uniqueness of the tempered part identifies every central member with it. This includes all classes in the splitting.
