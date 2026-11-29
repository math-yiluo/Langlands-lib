# Small extensions of the solvable \(\{2,3\}\)-compositum

Let \(k\) have characteristic zero and let \(\Omega\) be an algebraic closure.
The field `solvableTwoThreeClosure` is the compositum \(C\) in \(\Omega\) of
the finite solvable Galois extensions of \(k\) whose degrees have prime factors
in \(\{2,3\}\). `SolvableTwoThreeClosureSplitsStatement` asserts that every
polynomial of degree at most four over \(C\) splits over \(C\).

The proof descends the polynomial to a finite stage \(F/k\). It adjoins to
\(F\) the roots of the descended polynomial and of each of its conjugates
under \(\operatorname{Gal}(F/k)\). Each splitting field over \(F\) has a Galois
group that embeds in a symmetric group on at most four letters. It is
solvable and its degree has prime factors in \(\{2,3\}\). The compositum
of these splitting fields has the same properties over \(F\) and is stable
under the automorphisms of \(\Omega/k\). It is therefore another admissible
finite stage over \(k\) and contains all roots of the polynomial.

`solvableTwoThreeClosure_finrank_eq_one_of_le_four` applies the splitting
result to the minimal polynomial of a primitive element. Every finite
extension of \(C\) of degree at most four has degree one.

This is the field property used by Platonov and Rapinchuk, *Algebraic Groups
and Number Theory* (1994), §6.8, printed pp. 386–387, in their treatment of
groups of type \(E_8\) split by cyclic quintic extensions.
