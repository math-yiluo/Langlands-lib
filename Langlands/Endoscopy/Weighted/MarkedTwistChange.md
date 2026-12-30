# Evaluating a shift of the target Picard factor on frames

This is a pointwise calculation for the two equivalences of
`TorsorTranslation` and `TwistEquivalence`. It relates the arrow test of
`MarkedLoopTorsors` to the frame coordinates of `MarkedTwistFrames`.
Write $[r,p]$ for the class of two representatives in a product of
torsors or in a twist. A section $l$ of $L$ gives a section of the
opposite torsor $L^{-1}$ denoted by $l^{-1}$, with the same underlying
map of schemes.

The evaluation of $[l^{-1},l]$ in the trivial torsor is the difference
of $l$ from itself, hence the identity. Applying the braiding gives the
section $[l,l^{-1}]$ used by the inverse counit (`diagonal_section`).
For left tensoring by $L$, the inverse counit therefore takes $r$ to
$[l,[l^{-1},r]]$ by the unit and associator formulas. Let
$i:Z\simeq L^{-1}\otimes R$ and let $i^\flat:L\otimes Z\to R$ be its
transpose. Composing the transpose with the inverse counit recovers
left tensoring of $i$ by $L$. Cancelling the fixed representative $l$
gives `transposeChange_iff`,
\[
 i^\flat([l,z])=r \quad\Longleftrightarrow\quad i(z)=[l^{-1},r].
\]

For twisting Higgs pairs the inverse counit has the same formula.
The triangle identity gives the unit after applying the functor of
twisting by $L$. Evaluate using the representative $l$ and cancel that
representative to see that the unit takes $q$ to $[l^{-1},[l,q]]$.
For an arrow $v:R\cdot P\to L\cdot Q$ let $v'$ be its image under
`twistHomEquiv`, with source twisted by $L^{-1}\otimes R$. Postcomposing
$v'$ with the unit gives the associator followed by the twist of $v$
by $L^{-1}$. The formula for the unit and cancellation with the fixed
section $l^{-1}$ give `twistHom_frame_iff`,
\[
 v([r,p])=[l,q] \quad\Longleftrightarrow\quad v'([[l^{-1},r],p])=q.
\]

The map `shiftedFrame` sends a section $d$ of the difference torsor
to $v'([d,p])$. Suppose its value at $i(z)$ is $q$ and the field at $p$ lies in the
regular open for the stabilizer evaluation. The bundle map of $v'$ is
an isomorphism, and `rep_injective_left` cancels the fixed frame $p$.
Thus `change_frame_iff` identifies the condition on $v$ with
$i^\flat([l,z])=r$. This implication uses the indicated value of $v'$
as a hypothesis.
