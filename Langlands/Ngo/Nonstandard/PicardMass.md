# Stable local mass in Picard coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.2.2–5,
uses a model of the regular centralizer both to form the local Picard
group and to give the volume in Proposition 8.2.5. This module derives
the formula for the trivial character from `Counting.localMass` under
explicit hypotheses on the actions and their comparisons.

Let `J` be a commutative group scheme over a valued field `k`, `𝓙` an
integral model, and `Ω` a valued extension. Suppose that `c` identifies
`J(Ω)` with the stabilizer of `y` in `G`. The map `picardProjection`
is the surjection

\[
 G_y \xrightarrow{c^{-1}} J(\Omega)
       \longrightarrow J(\Omega)/\mathcal J(\mathcal O_\Omega).
\]

If `c` intertwines the coefficient automorphism `ρ` with `σ` on `G`,
`picardProjection_aut` identifies the induced action with `picardAut`.
Here `ρ` preserves and reflects integrality. `picardProjection_lang`
transfers the equation \(a\rho(b)=b\) on extended integral points to
the kernel of the projection.

Now take `k` to be a nonarchimedean local field and `J` affine.
Suppose that a topological group isomorphism `e` identifies `J(k)`
with the stabilizer of `y` in the fixed group of `σ`, compatibly with
`c` on scalar extensions. By `picardClass_extend_eq_one`, an element
on this rational stabilizer maps to the identity precisely when its
coordinate under `e` is integral. `picardProjection_kernel` applies
`kernelAt_of_mem` to show that this kernel is compact open and that
its inverse image under `e` is exactly `integralOpen 𝓙`.

For `J` locally of finite type, `stableMass_picard` proves finiteness
of the twisted groupoid and gives

\[
  \operatorname{stableCard}([M/P]) =
  \operatorname{vol}_{dt}(\mathcal J(\mathcal O_k))\,
  \operatorname{SO}_{x,A}(\mathbf 1_U),
  \qquad P=J(\Omega)/\mathcal J(\mathcal O_\Omega).
\]

The left side denotes the cardinality of `TwistedGroupoid s τ he`,
with `s` the automorphism of `P` induced by `ρ`. The hypotheses include
finiteness of its skeleton and of the rational classes, a comparison
of rational actions preserving stable orbits and integral conditions,
and an identification of `M` with the integral coset locus respecting
the twist and stabilizer action. The two integral Lang equations, the
comparison `c` with its compatibility on rational points, and the
isotropy map `κ` with the transporter formula from inertia transport
are inputs. Here `κ` is a homomorphism of stabilizers. Both counting
weights are one. The Haar measure on the acting group gives its chosen
compact open subgroup mass one, and `IsNormalized` relates the orbital
family `A` to that measure and the torus measure `dt`.

The proof transports the rational stabilizer coordinates through the
comparison of the fixed groups. It uses `stabilizerCoordinates_conj`
for the required conjugation law and derives commutativity of the
extended stabilizer from `c`. Finally it applies `stableMass_of_localMass`
to `Counting.localMass` with the projection above and substitutes the
kernel calculation. The geometric comparisons and Lang equations for
a particular affine Springer fibre remain separate hypotheses.
