# Fixed points in invariant nilpotent orbits

`CoprimeNilpotentCocycle.exists_fixed_in_orbit` considers a nilpotent group \(N\)
acting on a set \(X\) and a finite group \(F\) acting on \(X\) compatibly with
automorphisms of \(N\). Suppose every element of \(N\) has \(n\)-th power one,
\(|F|\) is prime to \(n\), and the \(N\)-orbit of \(x\) is stable under \(F\).
The result gives an \(F\)-fixed point in this orbit.

The proof restricts to the orbit, where \(N\) acts transitively. Quotienting
by the orbits of the center \(Z\) gives a transitive \(N/Z\)-action and a
compatible \(F\)-action. Induction on the nilpotency class gives an
\(F\)-stable \(Z\)-orbit. On that orbit, the stabilizer in \(Z\) is the
same at every point because \(Z\) is commutative. Thus the compatible
automorphisms of \(Z\) preserve the stabilizer. The displacement of a
chosen point under \(F\) defines a cocycle in the quotient of \(Z\) by this
stabilizer. The averaging lemma `CoprimeNilpotentCocycle.abelian` makes the
cocycle a coboundary, giving the required translate of the chosen point.

This abstracts the positive-characteristic averaging argument in the proof
of Lemma 12.2.5 in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*
(2023), printed p. 442 (PDF p. 473).

- Source `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
