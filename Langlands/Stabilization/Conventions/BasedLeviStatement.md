# The real spaces in the determinant comparisons

Arthur, *The endoscopic classification of representations* (2013), §3.1,
pp. 125–126, writes $G^0$ for the connected group and uses
$\mathfrak a_G=\mathfrak a_{G^0}^{\theta}$. The space in the determinant of
(3.1.1), p. 124, is the kernel of the composite
\[
 \mathfrak a_M\longrightarrow\mathfrak a_{G^0}
 \longrightarrow (\mathfrak a_{G^0})_\theta.
\]
In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*
(2016), I.1.1, p. 3, the connected group is $G$ and the fixed central
space corresponds to $A_{\tilde G}$. The quotient spaces in X.5.1,
pp. 1205–1206, are $\mathfrak a_M/\mathfrak a_G$ for the action of the
normalizing element and $\mathfrak a_G/\mathfrak a_{\tilde G}$ for the
factor $j(\tilde G)=|\det(1-\theta)|$ of VI.6.2, p. 706.

`Langlands.Stabilization.Conventions.BasedLeviStatement` supplies the
spaces and maps used in `ArthurKSDeterminantStatement` and
`ArthurMWDeterminantStatement`. This is a derived identification using
`GroupScheme.ArthurRelative` and `TraceFormula.TwistedParabolic.BasedAction`.
Take a connected reductive group over a field, an embedded maximal split
torus $T$, a generic cocharacter with simple system $\Delta$, relative
root reflection data $D$ and an automorphism with a based action $b$.
For **every** $J\subseteq\Delta$, the statement gives finite dimensionality
of $A=\mathfrak a_M=\operatorname{aSpace}(T,J)$ and a
`TwistedLeviSpaces A` satisfying `TwistedLeviSpaces.Realizes`.

Inside $A$, its center is the common kernel of $\Delta$, and its
relative part is `relativeSpace D J Δ`, the intersection of $A$ with
the span of the coroots of $\Delta$. The projection to the center
agrees with `levelProjection` at $\Delta$. The center automorphism is
induced by the cocharacter map $\varphi$ of $b$ on $X_*(T)\otimes\mathbb R$,
and its fixed subspace in $A$ is the pullback of `b.fixedA Δ`.
The group identity induces the identity on the center.

The precise finite-order input used here, motivated by I.1.5, p. 8, is
$\varphi^n x=x$ on the central directions for some $n>0$. For each such
period the statement gives the complementarity of the image and kernel of
$\theta-1$ on the center. When $b$ preserves $J$, its cocharacter map
also induces an endomorphism of $A$ satisfying `IsWeylAction`. This last
clause concerns the based representative. It makes no assertion that all
normalizing elements preserve the chosen simple system. The identification
is linear and introduces no Haar measure or change of determinant scale.
