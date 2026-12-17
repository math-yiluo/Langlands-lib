# The pinned involution on the parameters of Arthur truncation

For the diagonal torus of $\mathrm{GL}_n$ use the upper triangular chamber selected by
`Aubert.General.RationalPointFamily.GL.upperCocharacter`. With the coefficient
action trivial, the involution of AGIKMS §1.4, printed p. 18, conjugates inverse
transpose by the signed antidiagonal matrix. On diagonal elements it reverses and
inverts the entries. Thus the induced operation on both lattices is the negative
of the longest permutation $w_0$. The module uses the action on characters
`reverseCharacter` and its counterpart `reverseParameter` on the full real
cocharacter space $\mathfrak a_0$. In particular the central direction also
changes sign.

`reverseCharacter_coord` computes the coordinates and `reverseCharacter_twice`
proves involutivity. `eval_reverseParameter` follows from invariance of the
pairing under simultaneous Weyl actions, since the two signs cancel.
`parameter_ext` uses the perfect pairing of the split torus and the fact that
integral characters span the real character space. It gives involutivity on
parameters as `reverseParameter_twice`.

On the simple characters $e_j-e_{j+1}$, numbered from zero, reversal sends
$j$ to $n-2-j$. `reverseCharacter_simpleRootCharacter` follows by exchanging
the two endpoints. This gives `reverseCharacter_simpleRelativeRoots` and
`reverseCharacter_blockSimpleRoots`. In the latter, an edge is internal to a
block exactly when it is absent from the cut set, so the image of the subset of
internal roots corresponds to `TwistedAubert.reflect` on the cuts.

## Relative weights and cones

`PinnedConeStatement` states the following consequence of the root and coroot
conventions in Arthur (1978), §1, pp. 915–916, and the strict inequalities in §5,
p. 936 immediately before Lemma 5.1. Let $I\subseteq J\subseteq\Delta_0$ be
subsets of simple roots, $\theta$ the character action, and $\sigma$ the real
cocharacter action. For every $\alpha\in J$ and $H,T\in\mathfrak a_0$ the two
identities are

$$
 \varpi^{\theta J}_{\theta\alpha}(\sigma H)=\varpi^J_\alpha(H),\qquad
 \widehat\tau_{\theta I}^{\theta J}(\sigma H-\sigma T)
    =\widehat\tau_I^J(H-T).
$$

The weights are the coordinates dual to the simple coroots of $J$, extended by
zero on the common annihilator of $J$. Permuting these coroots and carrying the
annihilator to the corresponding annihilator gives the weight formula. The cone
tests positivity for the indices in $J\setminus I$. For truncation one takes
$J=\Delta_0$. These are linear algebra statements over the real torus spaces
attached to any field and any relative reflection data, extending the split GL
calculation beyond Arthur's base field $\mathbb Q$. This module states the two
identities and proves the preceding lattice and parameter lemmas.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, §1.4, p. 18, first display,
  `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* Arthur, *A trace formula for reductive groups I*, §1, pp. 915–916 and §5,
  p. 936, `arthur-1978-trace-formula-reductive-groups-I`, SHA-256
  `80ec482ea894e3af960e79cc1316ac2c2e806ad466f92c106650a59a0b2f17cc`.
