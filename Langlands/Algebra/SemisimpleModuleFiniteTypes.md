# Finite lists of simple factors for bounded-dimensional modules

Fix a semisimple algebra \(R\) over a field \(F\). `semisimpleModuleFiniteTypes` produces a finite family of simple left ideals from which every finite-dimensional \(R\)-module can be assembled. A module of \(F\)-dimension \(d\) is isomorphic to a product of a list of at most \(d\) members of this family.

Decompose the left regular module of \(R\) and the given module into finite products of simple submodules. Each simple factor of the given module embeds as a left ideal of \(R\). Its embedding has nonzero projection on some simple factor of the regular module. A nonzero map between simple modules is an isomorphism. The sum of the positive \(F\)-dimensions of the simple factors bounds the number of terms.

This follows from the Wedderburn–Artin decomposition. The finite lists supply module types for classifying embeddings of finite étale algebras, which in turn gives the finite Cartan families used in Harish-Chandra's *Admissible invariant distributions on reductive \(p\)-adic groups*, §1.3, Lemma 1.8.
