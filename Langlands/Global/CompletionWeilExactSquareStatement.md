# Completion squares on continuous exact Weil classes

`Langlands.Global.CompletionWeilExactSquareStatement` compares restriction of
an exact Weil class along two routes. The inputs include a finite place `w`
above a finite place `v` in an extension \(E/F\) of number fields, two
p-adic fields \(K\) and \(M\) identified with \(F_v\) and \(E_w\), and a
\(\mathbb{Q}_p\)-algebra embedding \(K \to M\). Here \(p\) is the common
residue prime. The embedding commutes with the completion map under the two
identifications. The first route transports a class from \(F_v\) to \(K\)
and restricts along the supplied embedding. The second restricts to \(E_w\)
and then transports to \(M\). The equality is in the exact Grothendieck group
of continuous finite-dimensional complex representations of \(W_M\).
The universes of \(K\), \(M\), the number fields, and the representation
carriers are independent.

Both routes use `continuousRestrict`. The restriction from \(F_v\) to
\(E_w\) uses `completionWeilMap` composed with the inverse of
`padicFieldAtWeilEquiv` at `w`, which identifies the two presentations of
the Weil group of \(E_w\) indexed by the equal residue primes.

Tate describes the Weil subgroup for a finite extension in a common
separable closure in §1.1 and the local realization inside the absolute
Galois group in (1.4.1). Section 1.6 uses the corresponding comparison
along closure embeddings in the local-to-global setting. For the completion
square, the two composites of chosen algebraic-closure embeddings extend
the same embedding \(F_v \to M\). They differ by an automorphism of the
closure of \(F_v\) over \(F_v\). The resulting maps into \(W_{F_v}\) differ
by conjugation by that absolute Galois element.

By Tate (2.2.1), an irreducible continuous complex representation of
\(W_{F_v}\) is a Galois-type representation tensored with an unramified
quasi-character. The Galois representation has finite image and open
kernel. The coset of the conjugating element modulo that kernel meets the
dense Weil group, so the conjugation on the Galois-type factor is
implemented by a Weil element. The unramified quasi-character factors
through the Weil degree, which absolute Galois conjugation preserves.
This gives isomorphic restrictions on irreducible representations. The
short exact sequence relations express all continuous exact classes in
terms of the irreducible classes.

## Source

John Tate, *Number theoretic background*, in *Automorphic Forms,
Representations and L-Functions*, Proc. Sympos. Pure Math. 33, Part II
(1979), pp. 3–26. Registered as `tate-1979-number-theoretic-background`
with SHA-256
`c890894fe19783890cc4def2c5bf92a18d71619acf8ba7005aefce4984fe70d6`.
The locators in the retained `Part II.pdf` are §1.1, printed pp. 3–4
(PDF pp. 12–13), (1.4.1), printed p. 6 (PDF p. 15), (1.6.1), printed
pp. 8–9 (PDF pp. 17–18), and §2 through (2.2.1), printed pp. 9–10
(PDF pp. 18–19).
