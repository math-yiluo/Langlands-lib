# Integral lattice transport on the common tame Hecke diagram

The tame Hecke operator on a local system uses the action of its translating
element on coefficients. At an integral coefficient place this action may
take a stable lattice outside itself. The theorem
`exists_cmHarrisTameLambdaLattice_pow_smul_mem` applies local lattice
commensurability to the tame action. It gives a power of the underlying
coefficient prime that carries the translated source lattice into the target
lattice.

At a single tame level \(U\), let \(W=U\cap gUg^{-1}\) and let \(m\) be a
natural number for which the scaled map \(m\rho(g)\) preserves the chosen
lattice. The two legs of the Hecke correspondence carry \(k\in W\) to \(k\)
and \(g^{-1}kg\) in \(U\). The identity \(g(g^{-1}kg)=kg\) gives the
intertwining equation on the lattice. Reduction modulo each positive power
of the maximal ideal preserves this equation.

`cmHarrisPointCountHeckeModuleTransport` identifies these reductions with
maps between the two restrictions of the integral coefficient modules to
the quotient-group diagram of the common Hecke frames. The morphism runs
from the transporter leg to the forgetting leg. Its naturality comes from
the functorial reduction transitions, and its equivariance follows by
checking the intertwining equation on a representative of each deck class.
