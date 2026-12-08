# The all-swaps path of a standard intertwiner on tame classes

This file proves the lower-bound step of Kazhdan and Patterson's Theorem I.3.5 (*Metaplectic
forms*, Section I.3, printed pp. 79–80) for standard intertwiners of tame, unit-symmetric principal
series. Let \(w\ne1\) be a permutation, and let \(I_w\) be the standard intertwiner for a lift of
\(w\), given by the coordinate measure `kpInversionMeasure`. For every class \(m\) of
\(\mathbb Z^{r+1}/\Lambda\) with trivial stabilizer under the dot action, the range of the transpose
\(I_w^\sharp\) contains a functional supported at \(m\) along \(w\) (`KPTameSupportedAt`). Its
coefficient at the class \(w^{-1}[m]\), reached by applying every simple transposition of a reduced
word, is nonzero. In the proof of Theorem I.3.5, Kazhdan and Patterson use that on a free orbit the
class \(w[f]\) determines \(w\); the same fact makes this path the only contribution here.

## The root condition

`KPTameRootCondition σ H c hA hσ ω w`: for every root \((a,b)\), \(a<b\), inverted by \(w\)
(\(w(b)<w(a)\)), the root power character `kpRootPowerCharacter … ω a b` is trivial on the integral
units and has absolute value \(<1\) at \(\varpi\).

- `kpRootPowerCharacter_swap_apply`: the root power character of \((b,a)\) is the inverse of that of
  \((a,b)\) (`kpRootDiagonal_swap`).
- `KPTameRootCondition.weylTwist`: if \(s=(k,k')\) is a descent of \(ws\), i.e. \((k,k')\) is an
  inversion of \(ws\), the condition for \(ws\) and \(\omega\) gives the condition for \(w\) and the
  Weyl twist of \(\omega\) by a lift of \(s\). The root characters of the twist are those of
  \(\omega\) at the roots permuted by \(s\) (`kpRootPowerCharacter_weylTwist`). The map
  \((a,b)\mapsto(s(a),s(b))\) takes the inversions of \(w\) bijectively to the inversions of \(ws\)
  other than \((k,k')\): an inversion \((a,b)\) of \(w\) is not \((k,k')\), since
  \(w(k)=(ws)(k')<(ws)(k)=w(k')\); then \(s(a)<s(b)\)
  (`GeneralLinear.PositiveSpherical.lt_of_simpleReflection_lt`) and
  \((ws)(s(b))=w(b)<w(a)=(ws)(s(a))\). The proof uses only that this map sends inversions of \(w\)
  to inversions of \(ws\).

## Transport of intertwiners

`range_kpWhittakerTranspose_ndrec`: transporting an intertwiner along an equality of its target
principal series does not change the range of its transpose. This is applied to the equality
`KPPrincipalSeriesCharacter.weylTwist_mul` of successive Weyl twists.

## The path

`exists_kpTameSupportedAt_range`: assume a normalized integral splitting \(D_0\) for \(\sigma\), the
Hilbert symbol hypotheses with \(|n|=1\), and an additive character of conductor \(\mathcal O\).
Let \(w\ne1\), and let \(P\) be tame and unit-symmetric (`IsTameUnitSymmetric`) with
`KPTameRootCondition` for \(w\). Let \(I\) be an intertwiner with `HasKPIntertwiningIntegral` for
the coordinate measure. Then for every class \(m\) with trivial stabilizer, some \(\ell\) in the
range of \(I^\sharp\) is supported at \(m\) along \(w\).

The proof is by strong induction on the length, as in the convergence proof
`exists_hasKPIntertwiningIntegral_coordinate`. Choose a descent: a simple transposition \(s_i\) with
\(w(i+1)<w(i)\) (`GeneralLinear.PositiveSpherical.exists_descent`).

- At the simple step, the root condition at the inversion \((i,i+1)\) says that the root power
  character of \((i,i+1)\) is trivial on the integral units and has absolute value \(<1\) at
  \(\varpi\). By `kpRootPowerCharacter_swap_apply`, the root power character of the reversed root
  \((i+1,i)\) is its inverse, so it is trivial on the integral units and has absolute value \(<1\)
  at \(\varpi^{-1}\). These are the two character hypotheses of the row formula for \(P\).
  `IsTameUnitSymmetric.kpSimpleUnitsCompatible` gives the unit hypothesis.
- If \(w=s_i\), then `KPTameSupportedAt.simpleStep` applied to a torus evaluation gives the claim.
- Otherwise \(w=w_1s_i\) with \(\ell(w)=\ell(w_1)+1\). The simple intertwiner for \(s_i\) at \(P\) exists
  (`exists_hasKPIntertwiningIntegral_simple`). So does the standard intertwiner for \(w_1\) at the
  Weyl twist (`exists_hasKPIntertwiningIntegral_coordinate`, with
  `KPTameRootCondition.weylTwist` and `powerRootCondition_of_norm`). By
  `hasKPIntertwiningIntegral_comp_succ` and `HasKPIntertwiningIntegral.unique`, \(I\) is their
  composite. Hence the range of \(I^\sharp\) contains the image under the simple transpose of the
  range of the transpose for \(w_1\) (`kpWhittakerTranspose_comp`,
  `range_kpWhittakerTranspose_ndrec`). The Weyl twist is again tame and unit-symmetric
  (`IsTameUnitSymmetric.weylTwist`). The induction hypothesis gives a functional supported at \(m\)
  along \(w_1\), and `KPTameSupportedAt.simpleStep` adds \(s_i\).
