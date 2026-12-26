# An inducing model for an elliptic parameter

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I, IV.1.2, p. 429, associates a twisted representation to an elliptic parameter and describes its phases and imaginary twists. `EllipticRealizationStatement` gives a formulation on a chosen Hilbert space using the induction in Waldspurger, *La formule des traces locale tordue*, §2.8, pp. 40–41, with the elliptic conditions of §2.11, pp. 45–46.

An `EllipticRealization` for the normalizer lift $p$ records the data in `IsElliptic` for a fixed minimal pair $P_0$. These include a pair $P$ with the prescribed Levi containing the minimal Levi, the actual split exponent $\nu$ of the discrete series and the full commutant condition. The realization also chooses a split action of the point of $p$ and a twisted point operator $T$. This operator is obtained by unitary transport to the image pair $Q$ followed by a strongly specializing change of parabolic back to $P$.

The first assertion assumes `Induction.DiscreteParabolicChangeStatement`. Take the real points model of a connected reductive group of inner type, a topological twisted space with point $\delta$, and a unitary character. Assume $\operatorname{ad}_\delta$ acts on exponentials by a Lie algebra automorphism $\theta$ preserving the split centre of the Lie algebra, and some positive power acts trivially on the group centre. Then `p.IsElliptic P₀` is equivalent to the existence of a realization with respect to $P_0,\theta$.

The second assertion starts with a realization and uses no ordinary change-of-parabolic hypothesis. Fix Haar measure and height $H$. There is a unique family $D_z$ of distributions on smooth compactly supported twisted tests giving the traces of the complex twists of the extension of $T$, in every chart. This is `IsCharacterFamily`.

For each imaginary parameter $t$, `RealizesTranslations` gives a shift $\mu$ for the restriction of the height character to the split group, a section isometry $V$, and a twisted point operator $S$ for $q=p_t$ at exponent $\nu+\mu$. The same $S$ works for every phase and every further complex twist. Its extension satisfies
$$
\widetilde S(\gamma)Vx=\exp\langle t,H(\gamma)\rangle V\widetilde T(\gamma)x.
$$
For each $a\in S^1$ the lift $a q$ is elliptic, the operator $a S$ arises from its induction via strong specialization, and the trace of the further twist by $z$ on a test $f$ is $aD_{t+z}(f)$ in every chart.

The uniqueness refers to the family for the chosen realization. This statement does not compare different choices of parabolic or prove holomorphy or the uniform Paley–Wiener bounds.
