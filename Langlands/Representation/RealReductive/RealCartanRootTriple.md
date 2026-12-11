# A normalized triple of a real Cartan root

`RealCartanRootTriple` packages a real root vector `E`, its dagger `F`, and a Cartan element `H`. The positive and negative root equations hold over ℝ, `[E,F] = H`, and the root takes the value `2` on `H`.

For a real root of a θ-stable Cartan, `nonempty_realCartanRootTriple` descends a nonzero complex root vector to the real form. Dagger sends that vector to the opposite root space. The bracket of the two vectors commutes with the Cartan by the Jacobi identity, so self-normalization places it in the Cartan. Invariance and positivity of the trace form give a positive root value on this bracket. Rescaling the root vector by a positive square root normalizes the value to `2`.

This normalization gives the rank-one Lie algebra data for the inverse Cayley transforms at real roots used in Shelstad, *Orbital integrals, endoscopic groups and L-indistinguishability for real groups*, §3.7, especially (3.7.1)–(3.7.2).
