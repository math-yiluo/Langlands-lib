# The quotient for residue characters

This is an algebraic calculation for the compact torus indices in the measure comparison of Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146. It derives a finite lattice formula from the character conditions underlying `TorusIndex.index_eq_card`.

Let a group act through \(\rho\) on a finitely generated abelian group \(X\). Choose a subgroup \(I\) and an element \(\phi\) acting with finite period \(m>0\). For a finite field \(k\) of order \(q\), `TorusIndex.ResidueQuotient` is

\[
 Q=X\big/\left(\sum_{i\in I}(\rho(i)-1)X + (\rho(\phi)-q)X\right).
\]

In the intended application \(I\) is inertia and \(\phi\) is an arithmetic Frobenius lift. Torsion in the inertia coinvariants is retained.

The image of \(\rho(\phi)^j x\) is \(q^j\) times the image of \(x\). Consequently \(q^m-1\) kills \(Q\). This makes \(Q\) finite and its exponent prime to the characteristic of \(k\).

`pull_bijective` identifies the characters of \(Q\) in \(\bar k^\times\) with homomorphisms \(f\) on \(X\) satisfying inertia invariance and \(f(\rho(\phi)x)=f(x)^q\). The proof descends an additive map to the quotient by verifying the relations on the displayed generators. `character_bound` shows all values are \((q^m-1)\)-st roots of unity. Since the algebraic closure contains enough roots of unity for the exponent, finite abelian duality gives `residueCharacters_card`, the equality of the character count with \(|Q|\).
