# Excluding a positive derivative

`initialJacquet` proves [InitialJacquetStatement](InitialJacquet.md). This is the deduction in Lemma 7.2.2(1) from almost supercuspidality, with the derivative identifications of Appendix C as explicit hypotheses. See Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, pp. 122–123, 167–169 and 174–176 (`agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Work over a $p$-adic field $E$ with the supplied topology and normalized absolute value. Let $C$ supply the parabolics and Levi coordinates of the group of $\pi_0$. The proof assumes `IsAlmostSupercuspidal C π₀`. Applying this to a specific classical group requires the actual parabolics of that group.

Write $v=[q_0]$ for the class assigned to $\sigma=\widehat\pi_0$ and $[p_0]$ for the class assigned to $\pi_0$ in the free commutative monoid of multiplicities. The identification with packet members is application data. For a present block $(c,d)$ with $d\ge 2$, let $D$ and $D'$ denote the two first derivative maps in `InitialJacquetInputs`. The proof takes their compatibility with the injective map $A$ representing unsigned Aubert duality from this hypothesis, as well as the full derivative test, nonvanishing at one order below full multiplicity in the specified case, and detection of a nonzero $D'[p_0]$ in a Jacquet module.

## Detecting a subquotient

The auxiliary `JacquetTwistOccurs.of_derivative_sum` verifies the last implication in `InitialJacquetInputs` when the first derivative at a fixed maximal parabolic is given by the finite sum of Definition C.2.1. Its coefficients are Jordan–Hölder multiplicities of external tensors in the actual normalized Jacquet module. A nonzero sum requires at least one positive coefficient, even if residual labels repeat. `ClassicalLevi.occurs_of_multiplicity` picks a corresponding graded factor of a composition series, transfers its irreducibility along the representation equivalence and uses `WeylBranchPieces.isSubquotient_of_positive_multiplicity` to obtain a surjective intertwiner from a subrepresentation. This application requires the specified sum formula. If there is no appropriate parabolic and the derivative is zero, the implication is vacuous.

## Real twists

Suppose $\rho$ is irreducible and unitarizable on $\mathrm{GL}_m(E)$ with $m>0$. The central character supplied by `Classification.exists_hasScalarCharacter_norm_one_of_isUnitarizable` has absolute value one. On twisting by $|\det|_E^s$, the absolute value at the scalar matrix $zI_m$ becomes $|z|_E^{ms}$. If the twist is unitarizable, its scalar action preserves the norm of a nonzero vector. Hence $|z|_E^{ms}=1$. Taking $z$ to be a uniformizer and using uniqueness of the real exponent yields $ms=0$, so $s=0$. This is `unitary_segmentFactor_exponent`.

In a witness of `JacquetTwistOccurs`, the determinant twist is itself irreducible supercuspidal by `GeneralLinear.SupercuspidalRep.twist`. The occurrence in the normalized Jacquet module therefore makes the twist unitarizable by [Definition 7.2.1](AlmostSupercuspidal.md). The Levi data give the strict positivity of its rank. Applying the preceding argument proves `JacquetTwistOccurs.exponent_zero`.

## Multiplicity

Fix a present block $(c,d)$ with $d\ge 2$ and multiplicity $k$. If the first derivative at the conjugate contragredient $D'[p_0]$ were nonzero, its Jacquet witness would have exponent $-(d-1)/2$, which is strictly negative. Thus $D'[p_0]=0$. Since $Av=[p_0]$ and $A(Dv)=D'(Av)$, injectivity of the linear map $A$ gives $Dv=0$.

Every positive iterate vanishes by writing $D^{j+1}v=D^j(Dv)$. In particular $k>0$ gives $D^k v=0$, which identifies the full derivative label with `none` by the assumed test. The normalization by $k!$ in Definition C.2.1 does not affect this test for zero. If $k\ge 2$, the penultimate derivative hypothesis from Theorem C.4.4 would give $D^{k-1}v\ne 0$, contrary to $k-1>0$. Hence $k\le 1$.

`Setting.initialBlocks_of_almost` rewrites the parameter of the tempered member as $\phi_0$ and supplies [the two block conditions of the initial sign comparison](InitialSign.md). Both results allow arbitrary multiplicity at length one.
