# Unique descent of an isomorphism of frame systems

`Langlands.GroupScheme.GLFrame.recognition` proves `RecognitionStatement`.
Fix a faithfully flat map of commutative rings \(R\to A\) and two solutions
\(b,d\) of the same GL cocycle on finite projective modules \(P,Q\) of
constant rank \(r\). The proof uses descent of module isomorphisms between
the given modules. It works for every rank, including zero.

## The comparison at a point

For an \(R\)-algebra map \(x:A\to S\), write \(P_S=S\otimes_R P\), and
similarly for \(Q\). Define the comparison by

\[
 E_x = d_x\circ b_x^{-1} : P_S \xrightarrow{\sim} Q_S.
\]

The lemma `mapFrame_iff` identifies the condition that an isomorphism
\(e:P\to Q\) carry \(b_x\) to \(d_x\) with the equation \(e_S=E_x\), by
cancelling \(b_x\). For any second point \(y:A\to S\), both frames at
\(y\) are obtained from the frames at \(x\) by precomposition with the
inverse of the same matrix \(C(x,y)\). These factors cancel in \(E_y\),
so `comparison_eq` gives \(E_x=E_y\).

Write \(x_*\) for the map on tensors applying \(x\) to the coefficient.
The inverse coordinates satisfy

\[
 b_x^{-1}(x_* z)_i=x\bigl(b_{\mathrm{id}}^{-1}(z)_i\bigr).
\]

For \(z=1\otimes m\), naturality of the solution reduces this equation to
`restrict_symm_unit`. The comparison for successive scalar extensions sends
\(1\otimes m\) to \(1\otimes(1\otimes m)\). Applying the extended inverse
frame and then `TensorProduct.piScalarRight` gives the indicated coordinates.
`coordinates_natural` extends the computation to \(a\otimes m\) by linearity
and to sums by tensor induction. Applying the formula to both inverse frames
and using injectivity of \(d_x^{-1}\) gives `comparison_natural`, namely

\[
 E_x(1\otimes m)=x_*\bigl(E_{\mathrm{id}}(1\otimes m)\bigr).
\]

## From the double overlap to descent

Let \(F\) be extension of scalars to \(A\), \(G\) restriction to \(R\),
and \(\eta\) the adjunction unit. Put \(E=E_{\mathrm{id}}\). In `compatible`
take \(S=A\otimes_R A\) and use the two inclusions \(\iota_1(a)=a\otimes 1\)
and \(\iota_2(a)=1\otimes a\). For \(z=E(1\otimes m)\) the two comparison
lemmas give \((\iota_1)_*z=(\iota_2)_*z\).

The module `coeff` uses the scalar action from restriction of scalars.
`splitCoeff` identifies the coefficients on the double overlap with the
tensor of two such modules, using the identity maps on elements and
`Algebra.smul_def`. After tensoring with \(Q\) and reassociating, the two
maps on a pure tensor \(a\otimes q\) give, respectively,

\[
 a\otimes(1\otimes q),\qquad 1\otimes(a\otimes q).
\]

Tensor induction therefore identifies the equality at \(z\) with
\(F(\eta_Q)(z)=1\otimes z\). This verifies on \(1\otimes m\) the equation

\[
 F(\eta_Q)\circ E=F(G(E))\circ F(\eta_P).
\]

`ModuleCat.ExtendScalars.hom_ext` shows these generators suffice.
`Langlands.Algebra.Modules.faithfullyFlatModuleIsoDescent` now gives a
unique \(R\)-linear isomorphism \(e\) with \(F(e)=E\). For every \(x\),
`comparison_natural` yields \(E_x(1\otimes m)=1\otimes e(m)\), since
\(x(1)=1\). Thus \(e_S=E_x\), and `mapFrame_iff` gives the required frame
equality. Conversely, the equality at \(x=\mathrm{id}_A\) forces
\(F(e)=E\), so uniqueness follows from the same descent theorem.
