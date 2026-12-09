# Rapid decrease of the Kazhdan–Patterson constant-term majorant

`kpConstantTermTestDecay` proves `KPConstantTermTestDecayStatement` for
a smooth metaplectic form \(\varphi\) on the Kazhdan–Patterson adelic
cover, a block shape \(P\), and a continuous compactly supported cutoff
\(b\) on the block logarithmic heights. The constant term
`blockConstantTerm U Q φ` is assumed to vanish for every block shape
\(Q\) with \(P.\mathrm{cuts} \subsetneq Q.\mathrm{cuts}\), where \(U\)
is the unipotent lift family of the cover. The theorem supplies a left
Haar measure and one fundamental domain of the lifted rational points.
For every natural number \(N\), the integral over this domain of the
\(N\)-th power of the adelic matrix height times the pseudo-Eisenstein
majorant of the test function \(\chi_b\) is finite.

Smooth metaplecticity and vanishing along the strictly finer block
shapes give the hypotheses on \(\varphi\) for applying
`kpConstantTermTestCuspidal` with the constant cutoff \(1\).
The conjugate of the block constant term is then invariant under
lifted cut elements projecting into the parabolic radical and has
zero average along each nontrivial maximal cut with a lift projecting
outside that radical. Complex conjugation commutes with the averages
and is injective, so these conditions hold for the block constant
term itself.
`exists_norm_blockConstantTerm_le_on_blockSiegel` yields exponential
decay at every rate on block Siegel representatives with bounded
logarithmic sums in each block.

Continuity and compact support make \(b\) bounded, so its product with
the conjugate constant term retains this decay. Nonzero values of the
product have block logarithmic height in the support of the cutoff,
which bounds each height coordinate. Cuspidality of the test with the
given cutoff supplies continuity and rational parabolic invariance.
`exists_kp_fundamentalDomain_height_moments_of_blockSiegel` then gives
the height moments by unfolding the nonnegative periodization. In rank
zero the linear group is a singleton. The cover is compact by
properness, and the compact-support version of the height-moment
theorem applies directly.
