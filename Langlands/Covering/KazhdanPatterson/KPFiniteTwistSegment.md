# Finite determinant twists of cuspidal segments

This module twists the base of a genuine cuspidal segment by a finite
character of the determinant. It shows that the result is again a cuspidal
segment with the same step, and computes its support.

## Setting

Let \(F\) be a nonarchimedean local field and \(n\) a natural number with
`hn : (n : F) ≠ 0`; `hA` says that every element of \(\mu_n(F)\)
(`rootsOfUnity n F`) has \(n\)-th power \(1\). For every rank \(s\), the
cover of \(\mathrm{GL}_s(F)\) is the central extension by \(\mu_n(F)\)
defined by the cocycle `(K s).pointwiseMul (determinantTwist H c)`, that
is, \(K_s\) multiplied by \(H(\det g,\det h)^c\). Here `D s` is an open local
splitting of it. `ε` is a faithful character of \(\mu_n(F)\), and genuine
representations are those on which the kernel acts through \(\varepsilon\).

A finite character is `χ : Fˣ →* ℂˣ` with `hχ : ∀ x, χ x ^ n = 1`. On each
rank the twist by \(\chi\) is the Library functor `kpDeterminantTwist`
(multiplication by \(\chi\circ\det\circ p\)). The twist by
\(\nu^s=|\det\circ p|^s\) is `kpRealPowerTwist`. A segment
`KPSegment` has a rank \(r_0\), a base \(\rho\), a step \(s_\rho\)
(`exponent`, an arbitrary real number), a start \(a\) and a length \(\ell\).
Its \(j\)-th member is \(\rho\nu^{s_\rho(a+j)}\), and its support
`KPSegment.support` is the set of the ranked isomorphism classes of its
members. For a cuspidal segment `KPCuspidalSegment` the step is the
reducibility exponent of the base (`IsKPReducibilityExponent`), which is
positive.

## Results

- `kpRealFiniteTwistCommIso hn K H c D ε χ hχ s ρ`: an isomorphism
  \((\rho\chi)\nu^s\cong(\rho\nu^s)\chi\), with the identity as underlying
  map.
- `IsKPReducibilityExponent.determinantTwist`: if \(s_0\) is a reducibility
  exponent of \(\rho\) in the sense of `IsKPReducibilityExponent`, it is
  one of \(\rho\chi\).
- `IsKPReducibilityExponent.of_baseIso`: if \(\rho\cong\rho'\) and \(s_0\)
  is a reducibility exponent of \(\rho\), it is one of \(\rho'\).
- `IsKPQuasicuspidal.determinantTwist`: if \(\rho\) is quasicuspidal
  (`IsKPQuasicuspidal`: its coinvariants under the unipotent radical of
  every proper standard parabolic vanish), so is \(\rho\chi\).
- `KPSegment.determinantTwist` replaces the base \(\rho\) of a segment by
  \(\rho\chi\) and keeps the rank, step, start and length.
- `KPCuspidalSegment.determinantTwist` does the same for a cuspidal
  segment. Its base stays irreducible and quasicuspidal, and its step stays
  a reducibility exponent. `KPCuspidalSegment.determinantTwist_val` says
  that the underlying segment is `KPSegment.determinantTwist`.
- `KPSegment.supportClassDeterminantTwist` sends a ranked class
  \((r,[V])\) to \((r,[V\chi])\).
- `KPSegment.support_determinantTwist`: the support of the twisted segment
  is the image of the original support under this map.
- `KPSegment.supportClassDeterminantTwist_leftInverse`: the map for
  \(\chi^{-1}\) is a left inverse of the map for \(\chi\).

## Proof

Both twists multiply the action by scalars, and scalars commute, so the
identity map intertwines the two orders of twisting.

`IsKPReducibilityExponent` asks that \(s_0>0\) and that, for every
comparison `m`, real \(s\), central character \(\omega\) and every \(\tau\)
satisfying `IsGenuineMetaplecticTensorProduct` for the pair
\((\rho,\rho\nu^s)\) on the two-block shape `Shahidi.twoBlocks r r`, the
normalized induction of \(\tau\) is reducible exactly when \(s=\pm s_0\).
Let \(\tau\) be such a representation for \((\rho\chi,(\rho\chi)\nu^s)\).
By `kpRealFiniteTwistCommIso` and
`IsGenuineMetaplecticTensorProduct.of_block_isos`, it is one for the pair
\((\rho\chi,(\rho\nu^s)\chi)\). By
`IsGenuineMetaplecticTensorProduct.blockDeterminantTwist_iff` (module
`KPFiniteTwistTensor`), it is one for \((\rho,\rho\nu^s)\). The hypothesis
for \(\rho\) then applies to the same \(\tau\). The base change along an
isomorphism uses `of_block_isos` and the isomorphism
\(\rho'\nu^s\cong\rho\nu^s\) obtained by applying the twist functor.

The determinant of an element of the unipotent radical of a standard
parabolic is \(1\) (`det_projection_eq_one_of_mem_kpRadical`). So \(\rho\)
and \(\rho\chi\) restrict to the same representation of the radical and
have the same coinvariants. Irreducibility passes through a twist by a
smooth character (`SmoothRep.isIrreducible_twist_iff`); the kernel of
\(\chi\circ\det\circ p\) is open by `isOpen_ker_kpDeterminantCharacter`.

The \(j\)-th member of the twisted segment is \((\rho\chi)\nu^{s_\rho(a+j)}\),
which `kpRealFiniteTwistCommIso` identifies with the twist by \(\chi\) of the
\(j\)-th original member. This gives the support formula. Twisting by
\(\chi\) and then by \(\chi^{-1}\) multiplies the action by
\(\chi(\det p(g))\chi(\det p(g))^{-1}=1\), so the composite is the identity
on isomorphism classes.

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).

- The twist \(\pi\chi\) and the weak equivalence of Definition 4.2 are on
  p. 1063 (PDF p. 23).
- The reducibility exponent \(s_\rho\) is from Proposition 6.10 (2),
  p. 1081 (PDF p. 41).
- Segments \([a,b]_\rho\) are defined in Definition 7.1, p. 1082
  (PDF p. 42). Definition 7.3 on the same page calls two segments weakly
  equivalent when they can be written as \([a,b]_{\rho_1}\) and
  \([a,b]_{\rho_2}\) with weakly equivalent bases.

The paper does not state the results of this module separately; they are
the routine facts behind Definition 7.3 for twists by finite characters.
