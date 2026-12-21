# Unpaired Weyl operators for a co-tempered presentation

`ArthurPacketOperatorsStatement` gives the operator laws used in AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §6.2, p. 104. The normalization comes from §1.7,
pp. 24–25. The statement is a conditional version for realized packet data.
It separates the Weyl operator from the isomorphism back to the original
inducing representation.

## Charts and conclusion

Take a presentation `p : B.Presentation x` with `x.G.CoTempered x.ψ`,
a nonarchimedean ambient group and the operators `R` of the packet table.
For each class `c`, use `Z c : R.GenericRealization p c` with the very
same `p`, `c` and `R` as in the module `Classification.MultiplicativeActionStatement`,
whose statement is `PacketTable.Transfers.Operators.MultiplicativeActionStatement`.

* The inducing representation is `R.linear.inducing p c`. The model of
  `Z c` identifies the packet Levi with the Levi of a parabolic `D`,
  matches the projection and positive half modulus, and transports the
  induced functions to `D.sections π` by `toD`, with inverse transport
  `fromD`. Here `π` is the representation obtained by `model.rep`.
* At a Weyl index $a$ the lift $t_a$ of `Z c` uses the representative of
  the packet lift by `rep_eq`. Write $Q_a=t_a^{-1}Dt_a$ for its pullback.
  The intertwiner `R.normalized p a c` is identified by `normalized_eq`
  on every section and every group element with
  $$N_a(\pi)=\kappa(a)L(t_a)F_{Q_a|D}(\pi),\qquad
    (L(t_a)h)(g)=h(t_a^{-1}g).$$
  `F` is the same-Levi family of `Z c` and `κ` is its scalar. The
  translated operator uses the same formula on $a\pi$.

For every `c` the conclusion gives `R.NormalizedUnit p c` and a witness
`T : R.Translates p c` with `T.Natural` and `T.Composes`. Thus $N_1$ is
the identity. For $e:a\pi\simeq\pi$, $N_b$ applied after pointwise
application of $e$ agrees with pointwise $e$ after the translated $N_b$.
Applying $N_a$ and then the translated $N_b$ gives $N_{ba}$, evaluated
as functions with values in the same underlying space. With the separate
`R.ExtensionMultiplicative p c` for every `c` these laws give
`PacketCoordinates.Normalized R p`. The assertion does not supply the
extension law or a scalar local intertwining relation.

## Normalization and hypotheses

`ArthurOperatorData` imposes the following conditions on the realized
representation, lifts, scalar and family.

1. `ArthurLifts` gives the signed Weyl action, individual Tits matrices,
   parameter weight spaces and compatibility of the central character.
   This includes the two components allowed for full even orthogonal
   groups, with the final-pair condition for an extended Levi. The field
   for the local factors has characteristic zero. The lift scalar is
   $\kappa(a)=\lambda(a)^{-1}\epsilon_a(0,1/2)$, with the lambda factors
   on the inverted reduced labels. No product law on lifts or lift
   scalars is required.
2. For each $a$, `ArthurLifts.OnLine` uses the same Weil–Deligne pairs
   $V_\beta$ as `ArthurLifts` on the inverted positive dual weights.
   For an additive shift $h$ on weights, the factor at $(z,s)$ is a
   product of factors of $V_\beta$ at $s+zh(\beta)$. This is required for
   epsilon at every $z,s$ using `conditionalEpsilonValue`, and for $L$ at
   $s=0,1$ on the convergence region using regular `spectralLValue`
   points. In the application the pairs are the weight spaces of the
   adjoint quotient for $\phi_{\psi_M}$ of the Levi Arthur parameter.
   They need not arise from a bounded Langlands parameter.
3. `regular` and `translated` use one `ArthurSection` for $\pi$ and all
   its translates for a given target. Its quotient integral on the
   convergence region has multiplier
   $$\frac{\epsilon_a(z,0)L_a(z,1)}{L_a(z,0)\epsilon_a(z,1/2)}.$$
   After smooth dual testing, the meromorphic continuation is analytic
   at zero and there gives the indicated same-Levi value. This condition
   allows individual factors to be singular at the unitary point.
   `closed` and `smooth` apply to the Levi and $\pi$ respectively.
4. `identity`, `product` and `conjugate` are same-Levi inputs at zero.
   They require $F_{D|D}=1$, the product through $D,Q_a,Q_{ba}$, and
   compatibility of $F_{Q_{ba}|Q_a}$ under transport by $t_a$ to
   $F_{Q_b|D}$ on $a\pi$. These concern parabolic changes before the
   Weyl normalization by $\kappa$.

The realizations are supplied for each class. Identifying the local field
and parameter of these models with the packet data, matching the shift
with the twist direction of the section, and choosing the normalized
quotient measure are part of their intended application. The statement
does not derive those identifications or the analytic inputs from
co-temperedness. The co-tempered hypothesis selects the presentations
of interest. The operator argument itself works whenever the indicated
data are supplied.

The product formula follows the decomposition in Arthur, *The Endoscopic
Classification of Representations*, §2.3, pp. 90–95, Lemma 2.3.4 and
(2.3.25)–(2.3.28), and Mok, arXiv:1206.0882v5, §3.3, pp. 61–67,
Lemma 3.3.4 and Proposition 3.3.5. For the full group compare AGIKMS,
Appendix A.6, pp. 151–156, especially Lemma A.6.1. Here the input on
lines uses the Arthur factors even for non-tempered inducing data.
