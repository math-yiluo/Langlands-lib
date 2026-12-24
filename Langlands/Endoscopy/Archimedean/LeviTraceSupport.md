# From compact types to ambient spectral support

`LeviTraceSupportStatement` gives a criterion for the forward inclusion of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1), p. 461. It uses the imaginary trace expansion in an elliptic basis at each Levi and allows a different basis for the Paley–Wiener transform.

Let $G$ be a linear real reductive group of inner type with maximal compact $K$, a topological twisted space with a point and unitary $\omega$. Use smooth compactly supported tests in the twisted charts. Take a finite indexing set for Levis. Each index has the following data.

* `LeviSection` specifies a parabolic pair $P$ of $G$, a twisted space on its full Levi $L$, and an elliptic section at trivial fixed split central character for $\omega|_L$. The chosen twisted point on $L$ acts by a Lie automorphism compatible with exponentiation, preserving the split centre, and its action on the group centre of $L$ has finite order.
* For each elliptic index, `LeviSection.models` takes the ordinary normalized induction inside $L$ for the lift, restricts that representation to the zero Levi of $P$, then induces to $G$ and restricts to $K$. The inner parabolic can vary with the prescribed full Levi of the lift. The inner and outer complex exponents are arbitrary.
* `PW.Levi.Characters` supplies infinitesimal character blocks, their ambient spectral labels in a common set $U$, and the coordinates used for the transform. A second basis of the same blocks is indexed by the elliptic section.

For each finite set $\Omega$ of compact types there is a finite set $F\subset U$ that works for every left invariant Borel measure and every linear transform into the product of these Paley–Wiener spaces with the following property. At each Levi and each imaginary parameter, evaluation on each second basis vector is in the complex span of `IsTraceOf` characters whose ordinary compact actions embed into the indicated models. These characters allow arbitrary height twists. This expansion is the required link between the spectral data and the twisted space.

For every test with left types in $\Omega$, all coordinates in the original basis with ambient label outside $F$ then vanish identically. The criterion imposes no right compact type bound and requires no surjectivity of the transform.
