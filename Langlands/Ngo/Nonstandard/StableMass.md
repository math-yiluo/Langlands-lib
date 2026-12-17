# Local stable mass in centralizer coordinates

This is the trivial-character specialization of the calculation in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§8.2.2–5, especially
Proposition 8.2.5 (pp. 144–146), in the coordinates needed for Theorem
1.12.7 (p. 25). The measure in the paired comparison lives on the rational
points of the generic centralizer torus. The local quotient calculation
uses a stabilizer of a Frobenius-fixed point. These groups can have
different presentations even when they describe the same rational points.

`kernelAt e N ho` pulls the open subgroup `N` of a stabilizer `H` back
along a continuous group isomorphism `e` from the centralizer `R`.
Compactness pulls back along the homeomorphism. For the volume,
`kernelAt_volume` evaluates the pushforward measure on the open, hence
measurable, subgroup. `normalized_map` shows that the quotient measures
in a normalized orbital family are unchanged by this reparametrization.
Indeed, if a representative uses a stabilizer identification `d` from
`R`, use `d ∘ e⁻¹` from `H`. Its pushforward of `e_* dt` is `d_* dt` by
composition, and conjugation uses the original embedding composed with
`e⁻¹`. The ambient measure stays fixed.

`stableCard` sums the reciprocals of automorphism orders over isomorphism
classes of a finite groupoid, with values in the complex numbers.
`stableMass_of_localMass` assumes `Counting.LocalMassStatement` and
retains its hypotheses on the two actions, their comparison, integral
subgroups and loci, the quotient map `φ`, the twisted points, finiteness,
transporters and normalized measures. It takes the centralizer measure on
`R` together with `e` to the rational stabilizer `T`. Here `N` is the kernel
of `φ` restricted to `T`. The compact open subgroup on the ambient group
has volume one. The centralizer subgroup has its actual volume.

The proof applies the local formula with the pushed measure. In the
transporter identity it substitutes the inverse image under `e`, then
uses `e (e⁻¹ a) = a`. The trivial character and constant weight one turn
the two sums into `stableCard` of the twisted groupoid and the stable
orbital integral of the unit test. The volume identity gives

\[
 \operatorname{stableCard} = dt(e^{-1}N)\,\operatorname{SO}(1_U,dt).
\]

The connected-model application still requires the geometric realization
of these data, including the identification of the integral points with
the kernel. This calculation makes no assertion for disconnected models
without the additional comparison of §8.2.7.
