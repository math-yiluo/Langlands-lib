# Exchanging two co-tempered rows at distance one half

`CoTemperedHalfShiftStatement` states a consequence of the unlinked Speh
block criterion for the two exchanges in the proof of AGIKMS Proposition
4.5.2. The module states the result without proving it.

Let `X` and `Y` be finite families of positive-dimensional tempered
A-parameters over the Weil group of `E`. Let `P` and `Q` be Arthur rows
for their swaps, with the same involutive field automorphism, additive
character and full correspondence. Their total ranks are positive by
`ArthurRow.pos`. At either $x=-1/2$ or $x=1/2$ the normalized transpositions
on

$$
 P|\det|^x\times Q \qquad\text{and}\qquad Q\times P|\det|^x
$$

are both holomorphic in the two independent exponents. The assertion uses
`rankOneBlocks` and `IsNormalizedHolomorphicAt` with the self-dual measure
for the given character. The block actions play no role in these untwisted
operators.

The formulation allows two families because the same calculation applies
constituent by constituent. Under the GL correspondence the swaps of the
tempered summands give centered Speh blocks on unitary supercuspidal data.
In the notation of Mœglin–Waldspurger the two discrete-series parameters
$t,t'$ are then zero. If the segment lengths agree, shifting one center by
$\pm 1/2$ makes the difference of lower endpoints nonintegral. If the
lengths differ, the longer interval contains the shorter, so the two strict
endpoint inequalities for linkage cannot hold. Thus each crossing is
unlinked. Applying the criterion in both directions and passing from these
blocks to the rows by induction in stages explains the proposed statement.
The correspondence with products of Speh blocks and the passage to the rows
are part of the mathematical content of this consequence.

For the mixed middle term take `X` to have the single member $\phi_0$ and
`Y` to be the family off the distinguished index. The two signs come from
the factors of the middle induction. In this application all the members
of `Y` are tempered. The statement makes no assertion about exchanges
with further mixed members.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
  and co-tempered A-packets of classical groups*, Proposition 4.5.2, proof,
  p. 96, the two displayed exchanges and the invocation of MW.
  `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, §I.6.3, p. 622,
  linkage conditions (1)–(3) and Lemma (ii), expressed for single blocks
  by `NormalizedIntertwining.UnlinkedSpehPairStatement`.
  `moeglin-waldspurger-1989-residual-spectrum`, SHA-256
  `a46e3549d05d2cd39f396ef326840f4484f3935ff3daa17e6339091962de9e94`.
