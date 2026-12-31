# Splitting into weighted integrals on Levi subgroups

`PairDescentStatement` gives the parabolic descent step in Waldspurger,
*Une formule des traces locale pour les algèbres de Lie p-adiques*
(1995), V.1(e), p. 62, using the convention of
[the splitting on the original orbit](PairSplitting.md).

Work over a nonarchimedean local field of characteristic zero. Fix the
ambient connected reductive group $G$, its Haar measure, and Arthur
heights for $M$ in $G$. For each face $Q$, `FaceLevi` specifies a
connected reductive Levi $L_Q$, parabolic coordinates, compatible
nested heights as in [`RefinesFace`](FaceCoordinates.md), and measures
including the Iwasawa normalization. The coordinate systems are inputs.

One can choose an additive Haar measure $dN_Q$ on each Lie radical and
a complex linear map $T_Q$ from Schwartz–Bruhat tests on $\mathfrak g$
to such tests on $\mathfrak l_Q$. The condition `FaceLevi.IsTransform`
requires the displacement normalization
[`Matches`](ParabolicDisplacement.md) and absolute convergence of
$$
T_Qf(y)=\int_{K_Q\times\mathfrak n_Q}
 f\big(\operatorname{Ad}(k^{-1})(\iota_Q y+N)\big)\,dk\,dN_Q.
$$
The choices work simultaneously for all regular elements, splitting
sections and tests below.

Take regular semisimple $X$ whose rational stabilizer lies in $M$.
For each $Q$, `FaceLevi.Lift` supplies a regular semisimple $z_Q$ with
$\iota_Q z_Q=X$ and a measure-preserving isomorphism of stabilizers
induced by the Levi map. Then `faceWeightedJ` on the original orbit is
equal to `FaceLevi.factor`, namely
$I_Q(f)=J_M^{L_Q}(z_Q,T_Q f)$ with the Levi discriminant normalization.
For every splitting section $D$, writing $(Q_1,Q_2)=D(L,K)$, the
two-test integral satisfies
$$
J_M^G(X,f,f')=\sum_{L,K}d_M^G(L,K)
 I_{\overline{Q_1}}(f)\, I_{Q_2}(f').
$$
Here $L,K$ range over Levi spaces. The first face is replaced by its
opposite. Extending $I$ by zero off the face set only affects factors
in terms whose coefficient is zero.
