# Straightening a self-dual filtration by its isotropic half

`Langlands.Endoscopy.Tempered.gradedAxes` proves
[`GradedAxesStatement`](GradedAxesStatement.md). The steps of positive
index are totally isotropic, and [`isotropicChain`](IsotropicChainProof.md)
straightens them all by one \(k\in K\). The integer weights are read off
from the coordinates of the moved summands \(kW_i\). An orthogonality
criterion then recovers the step \(P_a\) for every integer \(a\),
including \(a\le0\), where \(P_a\) is in general not isotropic.

## Notation

Write \(B\) for the form `C.B` and \(kx\) for `(C.ρ k).val *ᵥ x`. Let
\(e_j\) be the standard vector `Pi.single j 1` and \(j'=N-1-j\) the paired
coordinate `j.rev`, so that \(j''=j\). Put
\[
  P_a=\sum_{i\ge a}W_i
\]
for `gradeAtLeast W a`, and let \(E_l\) be the span of
\(e_0,\dots,e_{l-1}\). The structure field `C.axis` says that for
\(j<r\) one has \(B(e_j,z)=0\) exactly when \(z_{j'}=0\). The field
`C.invariant` says that \(B(kx,ky)=B(x,y)\). Vanishing of \(B(x,y)\) is
symmetric in \(x\) and \(y\). The steps decrease: \(P_b\subseteq P_a\)
for \(a\le b\) (lemma `anti`).

## An orthogonality criterion for the steps

Lemma `perp`: if \(i+a>0\), then \(B(W_i,P_a)=0\). Indeed every summand
\(W_j\) of \(P_a\) has \(j\ge a\), so \(i+j>0\) and in particular
\(i+j\ne0\).

Lemma `mem_grade` gives the converse. Suppose \(B(y,x)=0\) for all
\(y\in W_i\) with \(i+a>0\). The \(W_i\) span \(F^N\), so
\(x=u+v\) with \(u\in P_a\) and \(v\in\sum_{j<a}W_j\). Let \(y\in W_i\).
If \(i+a>0\), then \(B(y,v)=B(y,x)-B(y,u)=0\) by `perp`. If
\(i+a\le0\), then \(i+j<0\) for every summand \(W_j\) of \(v\), so
again \(B(y,v)=0\). By spanning, \(v\) is orthogonal to all of \(F^N\).
Nondegeneracy gives \(v=0\), hence \(x=u\in P_a\). This is the only use
of nondegeneracy and of spanning.

## The positive steps

Lemma `positive`: the subspaces \(P_a\) with \(a>0\) are pairwise
comparable because the steps decrease. Each is totally isotropic: for
\(x\in W_j\) with \(j\ge a\) and \(y\in P_a\) we have \(j+a>0\), so
\(B(x,y)=0\) by `perp`, and additivity extends this to \(x\in P_a\).
Applying `isotropicChain` to the family indexed by \(\{a\in\mathbb
Z: a>0\}\) gives one \(k\in K\) and for each \(a>0\) some \(l_a\le r\)
with \(kP_a=E_{l_a}\). This step uses the anisotropy of the middle and
`C.ReducesLines K`.

## The weights

Fix this \(k\). Lemma `maximum`: for each coordinate \(j\), the set of
indices \(i\) for which some \(v\in W_i\) has \((kv)_j\ne0\) consists of
indices with \(W_i\ne0\). Since the \(W_i\) are independent in a
finite-dimensional space, this set is finite. Let \(m_j\ge0\) be the
maximum of zero and this set. Then \(i\le m_j\) whenever \(v\in W_i\)
and \((kv)_j\ne0\). If \(m_j>0\), the maximum is attained by some
\(v\in W_{m_j}\).

Suppose \(m_j>0\), and take such a \(v\). Then \(v\in P_{m_j}\) and
\(kP_{m_j}=E_l\) with \(l=l_{m_j}\le r\). As \((kv)_j\ne0\), we get
\(j<l\le r\), so \(e_j\in E_l\), that is \(k^{-1}e_j\in P_{m_j}\).
Consequently \(m_j=0\) for every \(j\ge r\).

Lemma `weights` sets
\[
  d_j=m_j-m_{j'}.
\]

*Opposite weights on paired coordinates.* Since \(j''=j\),
\[
  d_{j'}=m_{j'}-m_j=-d_j .
\]

*Zero weights in the middle.* If \(j\ge r\), then \(m_j=0\), so
\(d_j=-m_{j'}\le0\). For a middle coordinate both \(j\ge r\) and
\(j'\ge r\). Thus \(d_j\le0\) and \(-d_j=d_{j'}\le0\), so \(d_j=0\).
This is the second conclusion of the statement.

*Vanishing below the weight.* If \(v\in W_i\) and \(d_j<i\), then
\((kv)_j=0\). Suppose instead \((kv)_j\ne0\). Then \(i\le m_j\), and
\(i>m_j-m_{j'}\) gives \(m_{j'}>m_j-i\ge0\). By the previous paragraph,
\(j'<r\) and \(k^{-1}e_{j'}\in P_{m_{j'}}\). Moreover
\(i+m_{j'}>m_j\ge0\), so `perp` gives \(B(v,k^{-1}e_{j'})=0\). By
symmetry of vanishing and invariance, \(B(e_{j'},kv)=0\). Now `C.axis`
at \(j'<r\) gives \((kv)_{j''}=(kv)_j=0\), a contradiction.

## The equivalence for every integer index

The remaining argument in `gradedAxes` holds for an arbitrary
\(a\in\mathbb Z\).

*Forward.* Let \(x\in P_a\) and \(d_j<a\). Each summand of \(x\) lies in
some \(W_i\) with \(i\ge a>d_j\), so its image under \(k\) has vanishing
\(j\)-th coordinate. By additivity \((kx)_j=0\).

*Backward.* First, \(k^{-1}e_j\in P_{d_j}\) for every \(j\), by
`mem_grade`. Let \(y\in W_i\) with \(i+d_j>0\). By invariance it suffices
to show \(B(ky,e_j)=0\). Since \(d_{j'}=-d_j<i\), the vanishing property
gives \((ky)_{j'}=0\).

- If \(j<r\), then `C.axis` gives \(B(e_j,ky)=0\), hence \(B(ky,e_j)=0\).
- If \(j\ge r\), then \(d_j\le0\), so \(i>0\). Every \(l\ge r\) has
  \(d_l\le0<i\), so \((ky)_l=0\), and \(ky\) lies in \(E_r\). Lemma
  `orthogonal` expands \(ky=\sum_{l<r}(ky)_le_l\). The coefficient
  at \(l=j'\) vanishes. For \(l\ne j'\), `C.axis` gives
  \(B(e_l,e_j)=0\) because the \(l'\)-th coordinate of \(e_j\) is zero.
  Hence \(B(ky,e_j)=0\).

Now let \(x\) satisfy \((kx)_j=0\) whenever \(d_j<a\). Expanding
\(kx\) in the standard basis gives
\[
  x=\sum_j (kx)_j\,k^{-1}e_j .
\]
The terms with \(d_j<a\) vanish. Each term with \(d_j\ge a\) lies in
\(P_{d_j}\subseteq P_a\). Hence \(x\in P_a\).

Thus `isotropicChain` is applied only to the steps of positive index.
The weights and the vectors \(k^{-1}e_j\in P_{d_j}\) handle every
integer index, including nonpositive ones.
