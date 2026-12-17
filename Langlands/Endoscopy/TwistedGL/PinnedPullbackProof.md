# The unique pinned pullback of normalized GL sections

`Langlands.Endoscopy.TwistedGL.pinnedPullback` proves
`PinnedPullbackStatement`. Write $\theta$ for `glTwist c n hc`, $r$ for
reversal of the block indices and $J$ for `thetaTensor`. The map is

$$
(Lf)(g)=J\bigl(f(\theta(g))\bigr).
$$

It intertwines the source action pulled back through $\theta$ with the
normalized induction on the reversed blocks. The formula holds on the full
group for every section, every smooth complex inducing tuple and every
complex parameter tuple.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
Section 1.9, p. 28, defines the pullback by precomposition. The proof of
Lemma 3.4.1(3), p. 70, uses its bijectivity. This result constructs the
horizontal pullbacks in the left rectangle of the proof of Theorem 3.4.2,
pp. 71–72. Commutation with the vertical intertwining operators is a
separate assertion. Here $J$ accounts for the explicit indexing of the
inducing tensor product in `NormalizedIntertwining.induced`.

## The parabolic and the normalizing characters

Write $B'$ for `B.reverse`. By `blockOffset_reverse_add`, reversing the
coordinate in position $a$ of block $i$ of $B'$ gives position $a^{\rm rev}$
of block $r(i)$ of $B$. In `glTwist_entry` this reversal combines with
transposition. The below-diagonal block conditions on $\theta(x)$ for $B'$
therefore amount to the below-diagonal conditions on $x^{-1}$ for $B$.
Inversion preserves the parabolic, so $\theta$ identifies $P_B$ with
$P_{B'}$. For $x\in P_B$ with Levi projection $m$, the $i$-th diagonal
block of $\theta(x)$ is $\theta_{n_{r(i)}}(m_{r(i)})$. Indeed the Levi
projection commutes with inversion, and the signs coming from the common
block offset multiply to one.

The inverse of $c$ equals $c$, so `LocalField.residueNormalizedAbsoluteValue_map`
applies to the underlying bicontinuous ring equivalence. The comparison
`residueNormalizedAbsoluteValue_eq_normalizedAbs` gives invariance of the
absolute value used by the determinant character. Conjugation by the signed
antidiagonal leaves the determinant unchanged, while inverse transpose
inverts its norm. Consequently for every block matrix $a$ of rank $d$,

$$
|\det \theta_d(a)|^{-t}=|\det a|^t.
$$

In Lean, `power_twist` compares the character at $\theta_d(a)$ with its
value at $a^{-1}$ before applying `determinantComplexPower_neg`. The same
norm calculation identifies the half modulus on the blockwise twists with
that on the inverse transposes. By `leviHalfModulus_inverseTranspose` this
inverts the original half modulus. Reversing the blocks inverts it again by
`leviHalfModulus_reverse`, giving $\delta_{P_{B'}}^{1/2}(\theta(x)) =
\delta_{P_B}^{1/2}(x)$.

## Tensor action, sections and uniqueness

On the target block $i$, `thetaBlocks` applies the smaller twist once more
to $\theta_{n_{r(i)}}(m_{r(i)})$. Involutivity recovers $m_{r(i)}$, and the
exponent $-s_{r(i)}$ from `thetaParameter` recovers the original determinant
character by `power_twist`. Thus the target family of linear actions is the
reindexed source family. `PiTensorProduct.map_reindex` gives the corresponding
identity on every tensor. Together with the half-modulus equality, it gives
$J\rho(x)=\rho'(\theta(x))J$ for the normalized inducing actions.

`Induction.transportSmoothInducedEquiv` takes the restriction of $\theta$
from $P_{B'}$ to $P_B$ and the coefficient isomorphism $J^{-1}$. Its forward
map has the displayed evaluation formula by definition. The transport pulls
open right stabilizers back along the continuous group equivalence and uses
the inverse equivalences to recover the original section. For uniqueness,
two such maps agree on each section at every group element. Function and
subtype extensionality give equality of the sections, and
`Representation.Equiv.ext` gives equality of the equivalences. The remaining
field of `PinnedPullback` is a proof.
