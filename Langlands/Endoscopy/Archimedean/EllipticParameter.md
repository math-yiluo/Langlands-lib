# Elliptic parameters and separation of twists

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, uses the lifted elliptic parameters of Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2, §6.2. We work with representatives of their conjugacy classes. The character factor in conjugation follows the two normalizer actions of §2.8 as explained in `NormalizerLift`.

## Inducing data

In `Langlands.Endoscopy.Archimedean`, `NormalizerLift.IsElliptic` uses a minimal parabolic pair $P_0$ and a parabolic pair $P$ whose full Levi $M$ contains the Levi of $P_0$. The subgroup in the lift must equal $M$. The representation $\sigma$ of the lift, read on $M$ by `onLevi`, must be unitary and belong to the irreducible discrete series of `P.leviGroup`. Its restriction to the split component satisfies
\[
  \sigma(\exp Y)x=e^{\nu(Y)}x,\qquad \Re\nu(Y)=0.
\]
We use this $\nu$ and the restriction to the zero Levi for the Library's normalized induction. The operator and normalizing point of the lift satisfy the twisted intertwining equation. `Essential` imposes the phase condition of §2.9.

`fixedSplit` consists of the central elements of the ambient split component fixed by all the torsor automorphisms. In the real reductive setting of MW this is $A_{\widetilde G}$. `Regular` asks that the fixed elements of the Levi split component under the normalizing point be precisely this subgroup. This expresses the fixed-space condition of §2.11 on the exponentiated split parts. `IsEllipticZero` additionally requires that the fixed split subgroup lie in the Levi and act trivially.

## The reflection subgroup

The other condition in §2.11 is $W_0^G(\sigma)=1$. We use a numerical formulation, `FullCommutant`. The set `weylStabilizer` consists of cosets $gM$ with $g$ normalizing $M$ and preserving $\sigma$ up to unitary equivalence. We require this set to be finite and the space of bounded operators commuting with normalized induction to have a complex basis indexed by this set.

Here is the reason for this formulation. Under the R-group decomposition of Waldspurger §1.11 (2), the irreducible constituents have multiplicities $\dim\rho$ for the irreducible representations of the central extension with prescribed circle action. The commutant has dimension $\sum_\rho(\dim\rho)^2=|R^G(\sigma)|$, the dimension of the twisted group algebra. Thus one can index a basis by $R^G(\sigma)$. The quotient from the stabilizer onto this group has kernel $W_0^G(\sigma)$.

`FullCommutant.iff_injective` proves the finite-dimensional step in Lean. **Given** a surjection from the finite stabilizer and a commutant basis indexed by its target, `FullCommutant` is equivalent to injectivity of that surjection. Two bases give equal cardinalities, and a bijection reindexes a basis. The R-group decomposition and the construction of its commutant basis are external mathematical motivation here. They are not proved by this lemma.

## Separation statement

`Height.SplitCoordinates` asks that the group height restrict to a bijection from `fixedSplit` onto the real coordinate space. For two parameters $p,q$ at zero split central character, phases $a,b$ and imaginary twists $z,t$, `EllipticTwistSeparationStatement` states
\[
  (ap)_z\sim(bq)_t\quad\Longleftrightarrow\quad z=t\ \text{ and }\ ap\sim bq .
\]
For $q=p$ the right side reduces to $z=t$ and $a=b$. Here $\sim$ is `NormalizerLift.Conjugate`. This is the uniqueness part of the parametrization in MW IV.1.2 together with freeness of the phase on a fixed conjugacy class. Existence of a normalized parameter for each elliptic class is a separate assertion.
