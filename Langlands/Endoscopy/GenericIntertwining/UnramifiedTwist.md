# Unramified twists of a representation of a Levi subgroup

## Source

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, p. 82:
for a representation \(\pi\) of \(M(F)\) and \(\lambda\in\mathfrak a^*_{M,\mathbb C}\),
the twist \(\pi_\lambda(m) = \pi(m)\,e^{\lambda(H_M(m))}\), where
\(H_M : M(F)\to\mathfrak a_M\) is the Harish-Chandra map, characterized by
\(e^{\langle\chi, H_M(m)\rangle} = |\chi(m)|\) for rational characters \(\chi\)
of \(M\).

## Contents

- `unramifiedCharacter H q s : M →* ℂˣ`, for a group `M`, a finite type `ι`, a
  homomorphism `H : M →* Multiplicative (ι → ℤ)`, a real number `q` and `s : ι → ℂ`,
  is the character `m ↦ exp(-(Σ_i s_i H(m)_i) log q)`, that is
  \(m\mapsto q^{-\sum_i s_i H(m)_i}\).
- `unramifiedTwist π H q : (ι → ℂ) → Representation ℂ M V` is the family of twists
  `Langlands.twist (unramifiedCharacter H q s) π` (module
  `Langlands.Representation.Twist.Definitions`), i.e.
  \(\pi_s(m) = q^{-\sum_i s_i H(m)_i}\,\pi(m)\).

## Origin

For a Levi subgroup \(M \cong \prod_i \mathrm{GL}_{n_i}(F) \times G_-\) of a
classical group over a p-adic field with residue field of order \(q\), the
determinants \(\det_i\) of the general linear blocks form a basis of the rational
characters of \(M\) up to finite index, with
\(|\det_i(m)| = q^{-\operatorname{ord}\det_i(m)}\). Writing
\(\lambda = \sum_i s_i \det_i\), one gets
\(e^{\lambda(H_M(m))} = \prod_i |\det_i(m)|^{s_i} = q^{-\sum_i s_i \operatorname{ord}\det_i(m)}\).
So Arthur's \(\pi_\lambda\) is `unramifiedTwist π H q s`, with
`H(m)_i = ord det_i(m)`. For unitary groups the blocks are general linear groups over
the quadratic extension \(E\), and the same holds with \(q\) the order of the
residue field of \(E\) and \(\operatorname{ord}_E\).

## Scope

`H` and `q` are arbitrary here. The valuation vectors of the Levi subgroups of the
classical matrix models are not defined in this module.
