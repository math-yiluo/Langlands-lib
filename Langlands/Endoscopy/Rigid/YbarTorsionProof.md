# Norm kernels and torsion in the augmentation quotient

`Langlands.Endoscopy.Rigid.ybarTorsion` proves `YbarTorsionStatement`
from `PairingStatement`. This is the formulation of Proposition 5.3 of
T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math.
184 (2016), p. 597, in terms of algebraic fundamental groups.

Write \(K\) for the separable closure of \(F\), \(\Gamma=\operatorname{Gal}(K/F)\),
\(M=\pi_1(\bar G)\) and \(p=\pi_1(q)\colon\pi_1(G)\to M\).
The module `YbarPlusRed` is the quotient of \(M\) by the subgroup generated
by \(\gamma p(y)-p(y)\). Write \([x]\) for the class of \(x\) in this quotient.
For a level \(i\) whose subgroup acts trivially on \(M\), let \(D_i\) be its
finite Galois quotient and \(N_i\) the sum of the actions of its elements.
`YbarPlusTorRed` is spanned by the classes \([x]\) with \(N_i x=0\) at
some such level.

## Lifting a multiple

In characteristic zero, `YbarTorsion.exists_lift_smul` shows that each
\(x\in M\) satisfies \(nx=p(y)\) for some nonzero integer \(n\) and
\(y\in\pi_1(G)\). The key point is surjectivity on geometric points of
the map between suitable maximal tori.

Take the chosen maximal torus \(T\) of \(G\). Use
`Choice.exists_torusFactorization` to factor its map to \(\bar G\)
through a maximal torus \(S\) of \(\bar G\). Given \(s\in S(K)\), lift it
to \(g\in G(K)\) using validity of the reductive object. For \(t\in T(K)\)
the commutator \(gtg^{-1}t^{-1}\) lies in the finite central kernel on
points, since the images of \(g\) and \(t\) commute in \(S(K)\).
If \(d\) is the order of that kernel, raising \(gtg^{-1}\) to the
\(d\)-th power gives \(t^d\) (`commute_pow`). The power map on \(T(K)\)
is surjective by `torusTorsionObject_valid`, so \(g\) centralizes all of
\(T(K)\).

After base change to \(K\), the torus is split and maximal. Over this
infinite field `normalizerPointsInfiniteField` identifies the centralizer
on points with the points of the torus centralizer. By
`maximalTorusCentralizer` this gives \(g\in T(K)\) (`mem_torus`).
The inclusion of \(S\) is a monomorphism, so the resulting point of
\(T(K)\) maps to \(s\) (`torus_surjective`).

The comparison between choices of maximal torus lets us represent \(x\)
by a cocharacter of \(S_K\) modulo the coroot image.
`RationalCocharacterLift.exists_cocharacterMapInt_eq_smul` lifts a
nonzero integer multiple of this cocharacter to \(T_K\). Project the lift
to \(\pi_1(G)\) and apply `algebraicFundamentalGroupMap` for the given
factorization to obtain \(p(y)=nx\).

## The torsion inclusions

For a generator \([x]\) with \(N_i x=0\), `YbarTorsion.le_torsion` uses
the lift to write
\[
  (|D_i|n)x = \sum_{\gamma\in D_i} (nx-\gamma(nx)).
\]
Each summand is the negative of an augmentation generator, so the nonzero
integer \(|D_i|n\) kills \([x]\). The inclusion follows by taking the span.

For the reverse inclusions the proof applies `PairingKernel.torsion_le_of_step`
from `PairingKernelProof`. For a torsion class this reduces the problem to
finding a level with zero norm given \(aN_i x=0\) for some \(a\ne 0\).
When \(G\) is a torus, `isNormZero_of_torus` uses torsion-freeness of \(M\)
to cancel \(a\). Over a nonarchimedean local field of characteristic zero,
`isNormZero_of_local` refines the level by an index divisible by \(|a|\).
The norm at the finer level is the old norm multiplied by this index.

## The real character criterion

An isomorphism \(F\simeq\mathbb R\) supplies characteristic zero. For
any \(\sigma\ne 1\) in \(\Gamma\), `real_level` uses `ArchimedeanGalois`
to take the open trivial subgroup and enumerate its quotient as
\(\{1,\sigma\}\). Its norm is \(N=1+\sigma\).
By `levelNorm_augmentation` this norm descends to the augmentation
quotient. It kills every generator of `YbarPlusTorRed` since the trivial
subgroup refines every level and `levelNorm_of_le` multiplies the norm by
the relative index. Conversely, \(Nx=0\) already witnesses membership
of \([x]\) at this level. Thus `mem_iff_norm_zero` gives a test valid for
every representative of a class.

For a complex character \(s\colon M\to\mathbb C^\times\) the product
\(s(x)s(\sigma x)\) is \(s(Nx)\). Membership therefore implies both
torsion and the character identity for every lift. Conversely, choose
any lift and apply `eq_zero_of_forall_character` to \(Nx\). The character
identity alone forces \(Nx=0\), proving membership.
