# Rational transporters between geometrically conjugate similitudes

Let \(A\) be a \(\mathbb Q\)-algebra with an involution \(\sigma\) fixing
\(\mathbb Q\), and let \(\sigma\)`.similitudes` be the group of pairs
\((g, c)\) with \(g\,\sigma(g) = c\), \(c \in \mathbb Q^\times\). For a
commutative \(\mathbb Q\)-algebra \(K\), `diagonalPoints K` sends a rational
similitude to its image in the similitude group of \(K \otimes_{\mathbb Q} A\).

- `AlgebraInvolution.IsGeometricallyConjugate γ γ'` says that the images of
  \(\gamma\) and \(\gamma'\) over `AlgebraicClosure ℚ` are conjugate. This is
  the relation `KottwitzTriple.Equivalent` imposes on the rational entries of
  two triples.
- `AlgebraInvolution.units_units_mul_self`: for a unit \(d\) of \(A\), the
  product \(\sigma(d)\,d\) is fixed by \(\sigma\).
- `AlgebraInvolution.multiplier_eq_of_isConj_diagonalPoints`: if the images of
  \(\gamma\) and \(\gamma'\) over a field \(K\) are conjugate, their multipliers
  are equal. The multiplier is a homomorphism to the commutative group
  \(K^\times\), and \(\mathbb Q^\times \to K^\times\) is injective.

Two general lemmas carry polynomial relations across a conjugation. Let
\(\iota : A \to B\) be a ring homomorphism sending the scalars of a commutative
ring \(F\) acting on \(A\) to central elements of \(B\), and let
\(\iota(a') = x\,\iota(a)\,x^{-1}\) for a unit \(x\) of \(B\).

- `ringHom_aeval_eq_conj`: \(\iota(p(a')) = x\,\iota(p(a))\,x^{-1}\) for every
  \(p \in F[X]\), by induction on \(p\), since \(\iota\) of a scalar commutes
  with \(x\).
- `aeval_minpoly_eq_zero_of_ringHom_conj`: if \(\iota\) is injective, then
  \(a'\) is a root of the minimal polynomial of \(a\) over \(F\).
- `commute_includeRight_algebraMap`: \(a \mapsto 1 \otimes a\) from \(A\) to
  \(K \otimes_{\mathbb Q} A\) sends the scalars of \(F\) to central elements.

Now let `D : CentralSimpleUnitaryData E F A n` (so \(A\) is central simple
over the CM field \(F\) with an involution of the second kind) and
\(\sigma\) = `D.rationalInvolution`.

- `aeval_minpoly_eq_zero_of_isConj_diagonalPoints`: if the images of rational
  similitudes \(\gamma, \gamma'\) over a field \(K\) are conjugate, then the
  underlying element of \(\gamma'\) is a root of the minimal polynomial over
  \(F\) of the underlying element of \(\gamma\). Apply the previous lemma to
  \(a \mapsto 1 \otimes a\), which is injective because \(K\) is flat over
  \(\mathbb Q\).
- `exists_conj_commute_of_aeval_minpoly_eq_zero`: assume `D.IsDivision`. Let
  \(\gamma, \gamma'\) have the same multiplier \(c\), with underlying elements
  \(g, g'\), and let \(g'\) be a root of the minimal polynomial \(p\) of \(g\)
  over \(F\). Then there is a unit \(d\) of \(A\) with \(g' = d g d^{-1}\), and
  \(\sigma(d)\,d\) commutes with \(g\).
- `exists_conj_commute_of_isConj_diagonalPoints` combines the three previous
  results for conjugacy over any field \(K\), and
  `exists_conj_commute_of_isGeometricallyConjugate` is the case
  \(K = \overline{\mathbb Q}\).

## Proof of the transporter

Since \(A\) is a division algebra, \(p\) is irreducible and
\(L = F[X]/(p)\) (`AdjoinRoot p`) is a finite field extension of \(F\).
Evaluation at \(g\) and at \(g'\) vanishes on the ideal \((p)\), so it
descends to two \(F\)-algebra maps \(L \to A\) (`Ideal.Quotient.liftₐ`; the
target \(A\) is not commutative). Both send the class of \(X\) to \(g\),
respectively \(g'\). By Skolem–Noether for field embeddings into a central
division algebra (`Langlands.CentralDivision.fieldEmbeddingsConjugate`) they
are conjugate by a unit, which gives \(d\).

For the commutation, write \(s\) for the central unit \(c\). From
\(g\,\sigma(g) = s\) and \(g'\,\sigma(g') = s\) one gets
\(\sigma(g) = g^{-1}s\) and \(\sigma(g') = g'^{-1}s\). Substituting
\(g' = d g d^{-1}\) and using that \(\sigma\) reverses products,
\[
  \sigma(d)^{-1}\,g^{-1}s\,\sigma(d) = d\,g^{-1}d^{-1}\,s .
\]
Cancelling the central \(s\) gives
\(\sigma(d)^{-1} g^{-1} \sigma(d) = d g^{-1} d^{-1}\). Hence
\(\sigma(d)\,d\) commutes with \(g^{-1}\), and so with \(g\).

## Source

The conjugating unit comes from the Skolem–Noether theorem: J. S. Milne,
*Class Field Theory*, version 4.03 (2020), Chapter IV, §2, Theorem 2.10,
printed p. 129 (registered as `milne-2020-class-field-theory`). The
commutation is a direct computation from the similitude equations. A
\(\sigma\)-fixed unit \(\sigma(d)\,d\) of the centralizer of \(g\) is the
datum one uses to describe the centralizer of \(\gamma'\) as a twist of that
of \(\gamma\); this file does not construct that twist.
