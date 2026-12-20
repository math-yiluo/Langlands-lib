# Arthur descent through an irreducible standard projection

`Langlands.Endoscopy.TwistedGL.standardDescent` proves
[`StandardDescentStatement`](StandardDescent.md). Write \(T\) for the
operator of the given Whittaker twist on \(I\), and let \(q:I\to\pi\)
be the standard projection. The proof recovers the auxiliary equivalence
needed by [`arthurQuotient`](../ArthurQuotientProof.md) from the
irreducible head property of \(\pi\).

Put \(\pi_\theta(g)=\pi(\theta(g))\). Since \(\pi\) is irreducible and
\(\theta\) is an automorphism, `CuspidalSupport.isIrreducible_comp_mulEquiv_iff`
gives irreducibility of \(\pi_\theta\). The linear map \(qT\) is surjective
because \(T\) is a linear equivalence and \(q\) is surjective. It intertwines
\(I\) with \(\pi_\theta\) by the calculation
\[
  qT I(g)x=q I(\theta(g))Tx=\pi(\theta(g))qTx.
\]
Thus `Classification.IsIrreducibleHead.nonempty_equiv_of_quotient`
gives an equivalence \(e:\pi_\theta\simeq\pi\). Its inverse \(S\) satisfies
\(S\pi(g)=\pi(\theta(g))S\). Applying `arthurQuotient` with \(S\), the
involutivity of \(T\), surjectivity of \(q\), and the hypothesis that \(q\)
spans the intertwining space gives a unique involutive linear automorphism
\(A\) satisfying the twisted intertwining law and \(Ar=rT\) for every
intertwiner \(r:I\to\pi\). These are exactly the conditions of
`IsArthurDescent`.

For any such \(A\), taking \(r=q\) gives \(Aq=qT\). If a function \(D\)
on the space of \(\pi\) satisfies \(Dq=qT\), choose for each \(y\) a
preimage \(x\) under \(q\). Then
\[
  D(y)=D(qx)=q(Tx)=A(qx)=A(y).
\]
This proves equality of functions without any linearity assumption on
\(D\). Conversely, substituting \(D=A\) gives the required equation at \(q\).
