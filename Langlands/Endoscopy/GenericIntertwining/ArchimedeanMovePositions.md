# Conjugating the Whittaker subgroup throughout a gallery

In the Jacquet integral of AGIKMS, arXiv:2410.13504v3, §1.8 and Theorem
1.8.1, the Whittaker subgroup is fixed as the inducing chamber changes.
One can compute the signs of the rank-one characters in opposite
coordinates and then conjugate the entire construction to that fixed
subgroup. This module gives the change of coordinates for the smooth
model used in the reduction of §§2.1–2.3.

Suppose conjugation by \(k\) carries \(U\) onto \(V\).
`Transports.move` sends a character \(\chi\) of \(U\) to
\(v\mapsto\chi(k^{-1}vk)\) on \(V\). For \(k\) in the maximal compact,
`move_generic` takes a generic position \(g\) to \(kg\). It proves the
radical identity by cancellation, pulls continuity and unitarity back
along conjugation, and conjugates each witness to nontriviality on a
simple root while retaining its Lie algebra vector.

`move_lower` cancels the same two factors of \(k\) in the lower
unipotent test. Consequently `move_root` retains the real or complex
rank-one map, lift and additive character. `move_positions` applies
these results simultaneously to the base and all steps of a chamber
system. Every representative \(r(d)\) becomes \(k r(d)\) and the
additive scale stays fixed. No choice of Haar measure enters this
change of positions.
