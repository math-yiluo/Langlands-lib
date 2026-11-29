# Finitely many finite reduced algebra types of bounded dimension

Fix a characteristic-zero nonarchimedean local field \(F\) and a dimension bound \(d\). `finiteReducedAlgebraTypes` gives a finite family of commutative reduced \(F\)-algebras such that every commutative reduced \(F\)-algebra of dimension at most \(d\) is isomorphic to a member of the family.

A finite-dimensional commutative reduced algebra is Artinian, so it is the product of its residue fields. Each field dimension is positive, and their sum is the algebra dimension. Thus there are at most \(d\) factors, each of dimension at most \(d\). Each embeds in an algebraic closure of \(F\). The bounded-degree subextension theorem gives finitely many choices inside that closure. The models are the ordered products of at most \(d\) fields from this finite list.

The bounded-degree input is the Krasner finiteness theorem used in `FiniteSubextensionsBoundedDegreeProof`. These algebra models provide the first finite list in the Cartan conjugacy finiteness needed for Harish-Chandra's Weyl integration formula in *Admissible invariant distributions on reductive \(p\)-adic groups*, §1.3, Lemma 1.8.
