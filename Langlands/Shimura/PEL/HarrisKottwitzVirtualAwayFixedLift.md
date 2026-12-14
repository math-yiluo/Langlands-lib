# Norm lifts for fixed adelic units

Let $S/T$ be an extension of number fields, and let $\sigma$ be a nontrivial involutive rational algebra homomorphism of $S$ whose fixed elements are exactly the image of $T$. Write $F$ for the prime-to-$p$ finite adeles of the rationals, with $p$ nonzero. Denote the scalar extension of $\sigma$ by $c$.

For $u\in (F\otimes S)^\times$ with $c(u)=u$, `VirtualAway.fixedLift` gives $z\in F\otimes S$ with $c(z)z=u$ at almost every away place. This is the norm calculation needed to bound the support of the local polarization differences in the regular case of Kottwitz, *Points on some Shimura varieties over finite fields* (1992), Lemma 18.1.

For any commutative rational algebra, the sum of an element and its conjugate comes from the tensor product with $T$, by induction on tensors. Dividing by two gives descent for fixed elements. Apply this to a fixed unit and its inverse. Flatness of rational vector spaces makes the inclusion injective, so their lifts are inverse to one another.

With $a$ the descended unit, choose $l=\sigma(t)-t\ne 0$. Its square comes from a nonzero $d\in T$. The cofinite binary norm lemma `exists_away_binary_norm` gives $x,y$ with $x^2-dy^2=a$ almost everywhere. After extending the coefficients to $S$, the norm of $x+ly$ has precisely this value.
