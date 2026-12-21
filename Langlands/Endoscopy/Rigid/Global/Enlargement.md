# Enlarging a set of places at a fixed level

This is the finite selection argument for [Conditions 3.3.1](Admissible.md)
in T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`, PDF
SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`,
pp. 25–26. We separate the choice of embeddings from the choice of a finite
set of places.

For a fixed $E/F$, $N$, and fixed embeddings, suppose the decomposition
images $D_v$ of the chosen lifts cover $\operatorname{Gal}(E/F)$ as $v$
runs over all places. `Index.exists_admissible_enlargement` extends any
finite set of places to an admissible one, keeping $E$, $N$ and the embeddings.

Start with the prescribed finite set and add the following finite sets.

* Include every prime containing $N$, and the contractions of primes of $E$
  with ramification index different from one. Finiteness and the criterion
  in terms of ramification indices are from
  [restricted ramification](../../../Galois/RestrictedRamification/Unramified.md).
* Choose an integral representative of each of the finitely many ideal
  classes of $E$ using `ClassGroup.mk0_surjective`. Each nonzero ideal has
  finitely many prime divisors. Include their contractions to $F$.
* The stabilizers of all cosets in `Index.Above` take values in a finite
  set of subgroups. Choose a witness for each value that occurs and add
  the underlying place of $F$.
* For each element of the finite Galois group add a place whose chosen
  decomposition image contains the element, using the hypothesis.

Finally `exists_full_superset` adds all infinite places and saturates the
finite part over $\mathbb Z$. Every prime with the same contraction as $v$
contains the positive integer $\operatorname{N}(v)$, so each added fiber is
finite. All the witnesses chosen above survive this enlargement.

`CoversQuotients` asks for the covering hypothesis at every finite quotient.
Given an admissible tower, lift an arbitrary quotient element to the absolute
Galois group and project it to a stage dominating the index. Condition (4)
there and compatibility of the decomposition images under projection give
the desired place (`Tower.Admissible.coversQuotients`).
