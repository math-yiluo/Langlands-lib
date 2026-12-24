# An explicit comparison for the quadratic relative Weil group

This constructs the choices for the elliptic example of Langlands and Shelstad,
*On the definition of transfer factors*, §1.1, using their embeddings of §2.6
in the comparison of §3.5. Let $E=F(\sqrt d)$ be a quadratic extension of a
characteristic-zero field. Give the crossed product `Relative d u` a group
topology in which the kernel of parity is open. The projection in `weilChoice`
is the Galois projection `fieldProjection`. The lift of $E^\times$ is the
kernel inclusion and the pairing is `relativePair`. The two integral bases,
the scaled dual root maps, and the field data at $2$ and $-2$ are those of
`SL2Pairing`, `SL2DualSplitting` and `QuadraticRootData`.

Suppose $u$ is a non-norm and $\chi$ satisfies `IsChi`. On the ambient side
the Tits lift is given by the empty word for positive parity and by the
one-letter word `SL2.pinnedTits` for negative parity. Thus the lift is exactly
`relativeSection`. The action on the dual torus agrees with the field action
by `fieldProjection_dual`. The cochain calculation `fieldCochain_inv` now
identifies the ambient embedding with `relativeChiMatrix`. The endoscopic
side has no roots, hence an empty set of orbit representatives, an empty
Tits word and matrix part `relativeSection`.

Writing $c$ for `relativeParameter` of the inverse restriction of $\chi$ to
the norm-one torus, the ambient part is $j(c(w))^{-1}$ times the endoscopic
section. Cancellation proves `weilChoice_comparison` with this precise
parameter. In particular this constructs the two embeddings in the equation
without assuming the existence of a comparison value.

Under `LocalClasses d` the Hilbert pairing satisfies the torus pairing laws
for this action. Using the constructed comparison as witness at the identity
gives `weilChoice_isChoice` for every $s\in F^\times$ in the $a$-datum
$2\sqrt d\,s$. Finally `weilChoice_torusTerm` applies the relative comparison
theorem to obtain both `HasValue` and the equality
$\Delta_{\mathrm{III}_2}(z)=\chi(z)^{-1}$ on the norm-one torus. These
calculations use the quadratic relative Weil group and algebraic characters.
