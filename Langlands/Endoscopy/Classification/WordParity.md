# A supported reference packet from one induction

This is a consequence of [component induction](ComponentInductionProof.md), [cancellation by determinant partners](WordDeterminant.md) and [mark parity](MarkParity.md). It concerns the supported comparisons and shifted character convention in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Remark 1.6.2 and §1.10](https://arxiv.org/abs/2410.13504v3).

`TwistBalance` at a key asks for a spectral determinant twist, vanishing of the parameter determinant on the central relation, and a difference of at most one between the counts of every joint label and character before and after twisting. With `SignedPairs` and regular Haar measure, injectivity of the target marks suffices. Indeed the sign character in those pairs gives a twist by `residualSpectrum`, and mark injectivity gives the bound. This sufficient condition does not enter the definition.

Fix a presentation $p$, descent of its operators and a component action $M$ modelling them. Take any marking $d$ of $M$. To compute the distribution of $d.\mathrm{packet}$ at $s$, lift the class of $s+s_\psi$ to a word $w$. The marking formula identifies this distribution with the value of $M$, and `Models.word_value` replaces the action in each summand by its word operator. The determinant descends to the quotient and $D(s_\psi)=0$, so $D(p.\mathrm{component}(w))=D(s)$.

* On component $D(s)$, `WordComparisons` identifies the word value with the corresponding whole word. `WholeModel` evaluates the latter as the target distribution. Its argument agrees with $s$ modulo the central relations because the two Arthur shifts cancel.
* On the other component, `SignedPairs` and descent cancel the word value.

Thus `Models.reference` makes the marked packet a supported reference. Given finite constituent lists with splittings, descent constructs such an action and it admits a marking. `WordComparisons.parity_support` now applies mark parity and `TwistBalance` to obtain determinant support of the target.

For `parity_generators`, assume the target is even orthogonal, the presentation is positive, dual conjugation preserves dimensions and the operator action laws hold. Assume the whole model, supported word comparisons, signed pairs, twist balance and unitarizability of all the inducing-class representations after induction. Positivity gives positive target degree. The [unit expansion](WordExpansion.md) supplies the required lists and the kernel tests supply descent. Finally, determinant support applied at the component of a whole word plus the Arthur shift gives the generator identities for the identity parabolic. The argument only needs one such positive presentation. The inputs, including balance of the target, remain hypotheses.
