# The CM factor on a finite model

`rationalIsoConj i` is the ring isomorphism on rational endomorphisms induced by an isomorphism of abelian schemes. The conjugation equivalence is additive by bilinearity of composition.

Suppose a CM field acts faithfully on an abelian scheme over an algebraic extension of a field of size $p^a$. Assume the action contains the centre of the rational endomorphism algebra and sends $g$ to the rational image of the virtual Frobenius of degree $r>0$. Given a `CMFrobeniusPowerFactor` for $g$ of exponent $s$, write $\pi$ for its integral Weil factor. For any model over the finite field and any identification with its base change, `exists_power_eq_on_model` gives $t>0$ for which the transported action of $\pi^{at}$ equals the base-changed field Frobenius to the power $rst$.

This adapts the central power construction in `VirtualFrobeniusFiniteModel` while retaining the degrees. Take $j>0$ such that the $j$-th power of genuine Frobenius is central. Its $r$-th power is still central, hence in the transported field action. Transporting the twist and applying the iterated relative Frobenius formula shows that the virtual power of exponent $aj$ equals the genuine power of exponent $jr$ followed by a prime-local automorphism. The identity $a(jr)=r(aj)$ allows `CMFrobeniusPowerFactor.exists_power_eq` to be applied. Its further exponent $m$ gives $t=jm$.
