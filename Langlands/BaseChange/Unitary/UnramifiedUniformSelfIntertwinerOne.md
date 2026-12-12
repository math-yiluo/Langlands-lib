# The normalized self-intertwiner of the identity Weyl element

This file states the proposition
`Langlands.BaseChange.Unitary.PrincipalSeries.UnramifiedUniformSelfIntertwinerOne`
and does not prove it.

## Statement

For a `RationalBorelModel` `M` with a `RationalRootModel` for `R`, an unramified character
\(\chi\) and an equivariant endomorphism \(A\) of \(I(\chi)\): if \(A\) is normalized along
every admissible deformation for the identity element \(1\) of the Weyl group
(`IsUniformlyNormalizedSelfIntertwiner R χ 1 A`, see
[UnramifiedUniformNormalization](UnramifiedUniformNormalization.md)), then \(A\) is the
identity map `Representation.IntertwiningMap.id`. No unitarity is assumed.

## Mathematical background

Keys, *Reducibility of unramified unitary principal series and class-1 representations*,
Math. Ann. 260 (1982), §2, printed p. 398, states that \(w\mapsto\mathcal A(w,\lambda)\) is a
homomorphism from the stabilizer \(W_\lambda\) to the group of invertible intertwining
operators; in particular \(\mathcal A(1,\lambda)\) is the identity. In the definitions used
here this comes from the following computation.

The uniform normalization quantifies over all representatives, so one may take the
representative \(n=1\) of \(1\), which lies in the level. The first conjunct of the
normalization (`IsNormalizedSelfIntertwiner`) provides, for each \(f\in I(\chi)\), a
deformation \(f_s\) agreeing with \(f\) on the level for a radial direction \(\nu\); the
uniform clause applies to it with \(n=1\) and the same \(\nu\). For \(n=1\) the group
`B.intertwiningRadical 1` is \(U\cap\bar U\), the intersection of the \(k\)-points of the
unipotent radicals of the Borel subgroup and of the opposite Borel subgroup fixed by the
root model, which is trivial. Its Haar measure normalized on the level is the unit point mass,
so the integral is \(f_s(k)=f(k)\). The set `R.inversions 1` is empty, since no positive root
is the negative of a positive root, so the scalar `R.c (χs s) 1` is the empty product \(1\).
Hence \(Af\) and \(f\) agree on the level \(K\), and they agree on \(G\) by the Iwasawa
decomposition \(G=PK\).
