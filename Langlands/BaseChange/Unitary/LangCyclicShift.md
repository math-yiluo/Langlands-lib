# The cyclic shift twisted by an automorphism

For a group \(K\), an automorphism \(\sigma_0\) of \(K\) and \(k\ge 0\),
`cyclicShiftAut σ₀ k` is the automorphism of \(K^{k+1}\) (tuples indexed by
`Fin (k + 1)`) given by
\[
(a_0,\dots,a_k)\longmapsto (a_1,\dots,a_k,\sigma_0(a_0)).
\]
It is the automorphism through which the Frobenius of an unramified extension of
degree \(k+1\) acts on the points of a group restricted from that extension, after
the extension of scalars to the completed maximal unramified extension has been
split into \(k+1\) coordinates. The conditions of R. E. Kottwitz, *Base change for
unit elements of Hecke algebras*, Compositio Math. 60 (1986), §1, printed p. 240
(`kottwitz-1986-base-change-unit-elements`), ask for surjective Lang maps
\(x\mapsto x^{-1}\sigma(x)\); this file derives them for the shift from those for
\(\sigma_0\).

## Statements

- `cyclicShiftAut_castSucc`, `cyclicShiftAut_last`, `cyclicShiftAut_apply`: the
  coordinates of the image; coordinate \(i<k\) is \(a_{i+1}\) and coordinate \(k\)
  is \(\sigma_0(a_0)\).
- `cyclicShiftAut_pow_apply`: for \(r\le k+1\), coordinate \(i\) of the \(r\)-th
  iterate is \(a_{i+r}\) when \(i+r\le k\) and \(\sigma_0(a_{i+r-(k+1)})\) otherwise.
- `cyclicShiftAut_pow_succ`: the \((k+1)\)-st power is \(\sigma_0\) in every
  coordinate (`MulEquiv.piCongrRight`); `cyclicShiftAut_pow_mul` gives the
  \((k+1)m\)-th power as \(\sigma_0^m\) in every coordinate.
- `cyclicShiftAut_eq_self_iff`: the fixed tuples are the constant tuples whose
  value is fixed by \(\sigma_0\).
- `langSurjective_cyclicShiftAut`: if the Lang map \(x\mapsto x^{-1}\sigma_0(x)\)
  of \(K\) is surjective, so is the Lang map of the shift.
- `cyclicShiftAut_mem_pi_iff`, `langSurjective_cyclicShiftAut_restrict`: for a
  subgroup \(L\) of \(K\) with \(\sigma_0(x)\in L\iff x\in L\), the shift
  preserves \(L^{k+1}\), and surjectivity of the Lang map of \(\sigma_0\) on \(L\)
  gives surjectivity of the Lang map of the shift on \(L^{k+1}\).

## Proofs

The coordinate formulas unfold `Fin.snoc` and `Fin.tail`. The formula for the
iterates is an induction on \(r\), splitting on whether the index has wrapped
around. For \(r=k+1\) every index wraps around, which gives `cyclicShiftAut_pow_succ`,
and `cyclicShiftAut_pow_mul` follows by induction on \(m\).

A fixed tuple satisfies \(a_{i+1}=a_i\) for \(i<k\), so it is constant by
induction along `Fin (k + 1)`, and the last coordinate gives
\(\sigma_0(a_0)=a_0\); the converse is the coordinate formula.

For the Lang map, given \(y=(y_0,\dots,y_k)\) put \(P_0=1\) and
\(P_{r+1}=P_r y_r\), so that \(P_{k+1}=y_0\cdots y_k\). Choose \(x_0\) with
\(x_0^{-1}\sigma_0(x_0)=P_{k+1}\) and set \(x_i=x_0P_i\). For \(i<k\),
\(x_i^{-1}x_{i+1}=P_i^{-1}P_{i+1}=y_i\); for \(i=k\),
\(x_k^{-1}\sigma_0(x_0)=P_k^{-1}x_0^{-1}\sigma_0(x_0)=P_k^{-1}P_{k+1}=y_k\).
The version on \(L^{k+1}\) applies this to the restriction of \(\sigma_0\) to \(L\)
through the identification of the subgroup \(L^{k+1}\) of \(K^{k+1}\) with the
product group \(L^{k+1}\), and compares coordinates. Stability of \(L^{k+1}\) is
read off the coordinate formula, using index \(k\) for the coordinate \(a_0\) and
index \(i-1\) for \(a_i\) with \(i>0\).
