# Elliptic SL₂ transfer with the relative Weil pairing

Use the algebraic quadratic relative Weil group `Relative d u` of
`EndoscopicSL2Weil` with a group topology. Suppose `C` satisfies
`SL2.IsChoice C χ s` and its lift of $E^\times$ is the inclusion
`unitLift d u`. The choice includes existence of a comparison value. The
function `relativeChoice C` keeps the embeddings, lifts and root data and
replaces the torus pairing by `relativePair d u`.

The calculation derives the inputs for the comparison in
Langlands–Shelstad, *On the Definition of Transfer Factors*, §§1.1 and 3.5,
using the following facts.

* The kernel of parity lies in the kernel of `C.q` by the condition on
  lifts. Both kernels have index two, hence they are equal.
* Take a comparison from `C` and use `SL2.comparison_iff`. The endoscopic
  embedding is the section `sectionH C`. Its root system is empty, so its
  Weyl twist is trivial. Consequently the dual action is conjugation by the
  section. The section acts trivially on the even coset and by inversion on
  the odd coset, giving `relativeChoice_act`.
* In characteristic zero, assume `LocalClasses d` and that $u$ is a non-norm.
  Transport `relativePair_isTorusPairing` and `relativePair_apply` along
  the action equality. This proves that `relativeChoice C` satisfies both
  `SL2.IsChoice` and `SL2.BaseChange`, retaining the same witness for the
  comparison cocycle. `SL2.cocycleLaw` supplies the cocycle assertion.

For χ-data satisfying `IsChi d χ`, `relativeChoice_torusTerm` identifies
$\Delta_{\mathrm{III}_2}$ with the inverse restriction of $\chi$, and
`relativeChoice_agrees` gives `SL2.Agrees`, including the comparison with
the Labesse–Langlands factor. Given an embedding into a separable closure,
`relativeChoice_deltaZero` identifies the whole product with `tateDeltaZero`
on all pairs, including the zero extension. `transfers_iff_relativeChoice`
then expresses the transfer identity using the five-term product and the
same orbital measures, with normalizing multiplier $L^{-1}$ for
$L^2=\kappa(-1)$. These last comparisons apply `sl2Transfer` and the
identities of `EllipticSL2.TateProduct`.
