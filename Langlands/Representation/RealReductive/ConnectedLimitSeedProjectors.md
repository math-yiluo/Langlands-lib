# Central projectors with a fixed discrete-series character

`HasSeedProjectors` expresses the following local character identity. Fix a
finite-dimensional factor $F$, a function $\theta$ on the zero group, a
central character $\xi$ and a representation $\delta$. For each finite family
of comparison characters there is a central element $z$ with $\xi(z)=1$
which annihilates each comparison character different from $\xi$. A local
regular trace density of $\delta$ is the right derivative by $z$ of the
tensor character $\theta\,\mathrm{tr}(F)$ in the sense of
`IsLocalTensorCharacterDerivative`. The index universe is that of the
ambient algebra, sufficient for a Weyl group times a finite weight index.

`exists_limitSeedProjectors` strengthens the construction of
`exists_limitLocalRegularTraceDensity` for the bound in Knapp,
*Representation Theory of Semisimple Groups* (1986), printed p. 462.
It retains the growth and Casimir data needed for the real-wall argument
on printed pp. 434–436. The group is connected and its zero group is the
full group. For every choice of Borel Haar measure and split character,
the theorem produces the projectors, with the discrete-series character
and finite-dimensional factor fixed before the comparison family is chosen.

The proof uses the discrete series of parameter $\lambda+\mu$ in the
definition of a limit and the same finite-dimensional module with a lowest
weight vector of weight $-\mu$. Using the original Haar measure it obtains
both the polynomial Weyl bound and a regular Casimir representative for the
pullback of this character to the group. Changing Haar measure preserves
the character identity. The split component is trivial, so the two spaces
of tests agree. The trace-class property for the limit follows from
`ConnectedLimitTrace`. The equality of infinitesimal characters identifies
the target of `nonempty_tensoringCharacterProjector` with the compact Cartan
central character of $\lambda$. Applying its local trace identity gives the
required central derivative. Only the discrete-series representation is
required to be unitary in this argument.
