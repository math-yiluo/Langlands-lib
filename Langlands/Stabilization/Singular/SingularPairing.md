# The local pairing through an elliptic maximal torus

Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §5.6, pp. 380–381, and the character calculation in (7.5.3), p. 389, use evaluation of a dual centre element on the relative class of a stable conjugate. This module treats the pairing on the whole first cohomology set of a connected reductive group $I$ over a nonarchimedean local field. In the orbital application $I$ is the connected centralizer and one evaluates on the transporter class.

`singularPairing` pairs a fixed point $\kappa$ of the dual centre with $x\in H^1(F,I)$ by evaluating its restriction to torsion coinvariants on the canonical reductive invariant of $x$. Here $K$ is a separable closure and first cohomology uses locally constant cocycles.

`SingularPairingStatement` first gives compatibility with every morphism $i:T\to I$ from a torus. The value on $i_*x$ is the positive local Tate pairing of $x$ with the restriction of $\kappa$. For a supplied elliptic maximal torus of $I$ it also asserts that $H^1(F,I)$ is finite, that $i_*$ is surjective and that this one torus determines the entire function on classes. Ellipticity is tested by vanishing of invariant cocharacters of the preimage torus in the simply connected derived cover. The group $I$ may be an inner form.

This is an auxiliary reduction for computing the local weight. It uses the natural reductive invariant, elliptic projection on torsion coinvariants and torus duality in the Library.
