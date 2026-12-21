# Orbital volumes on deep cosets for principal transfer

`PacketTable.GLComparison.PrincipalCosetsStatement` asserts that
`A.CosetDescent` implies `A.DeepMatching` for the principal rows and Levi
charts in any `A : Y.PrincipalData`. It leaves the geometric hypotheses,
including the existence of suitable levels, to be verified for those data.

## Tests and orbital values

Fix a reflection-stable cut and take any twisted Levi test $\varphi$ and
ordinary Levi tests $\psi_b$. The levels are as in `LocalPrincipalLifts` and
the inverse images of their compact open subgroups must be compact. In both
`CutLevi.Level` and `PrincipalCuts.Ordinary.Level`, `base` is the mass-one
right coset test in the Levi at $h$, and `image` is its counterpart in the
ambient group at the image of $a^n h$, multiplied by the inverse half
modulus at $a^n h$. The definitions use `Jacquet.DeepLevel.coset` and
`imageCoset`, with the same change of coordinates and Haar measure on GL
as in `CutLevi.Level.lift`. All orbital values include the discriminant
specified in `PrincipalCuts.Orbit`.

## The geometric condition

For all sufficiently large $n$ and each ambient row $R$, choose a finite
list of Levi rows $L_{bj}$ for each relevant Weyl label $b$. The lists may
be empty. Each twisted source orbit $y$ of a listed row maps to an orbit
$\iota_{bj}(y)$ of $R$. The factors must satisfy

$$
  \Delta_R(\iota_{bj}(y))=\chi_b^n\Delta_{L_{bj}}(y).
$$

For each $h$ with $\varphi(h)\ne 0$, the value of each twisted orbit of
$R$ on `image` must equal the sum of the `base` values over its fibre,
including all labels and list entries. For each $b$ and each $h$ with
$\psi_b(h)\ne 0$, the sum of ordinary orbital values of $R$ on `image`
must equal the sum of the ordinary `base` values over the list for $b$.
The lists and maps are common to the cosets. The levels and scalars
$\chi_b$ are fixed before choosing $n$ and $R$.

## Origin and implication

This sufficient condition is a test-function formulation motivated by
Xu, *On the cuspidal support of discrete series for $p$-adic quasisplit
$Sp(N)$ and $SO(N)$*, arXiv:1504.08364, Appendix C, application of
Casselman's formula (central translations, discriminants and central
character law), and Xu, *On Mœglin's parametrization of Arthur packets
for $p$-adic quasisplit $Sp(N)$ and $SO(N)$*, Appendix A, (A.2) and the
relevance discussion after Proposition A.4.

The simultaneous expansions in `Jacquet.DeepLevel.DeepCosetsStatement`
use the same coefficients in `base` and `image`. Linearity thus gives the
volume identities for the full tests. Weighting the twisted identity by
$\Delta_R$ and summing over the ambient source gives the sum of the
Levi source expressions weighted by $\chi_b^n$. Under Levi matching these
are the corresponding ordinary sums, which give the ordinary side of
`R.Matches` for the weighted sum of the lifts.
