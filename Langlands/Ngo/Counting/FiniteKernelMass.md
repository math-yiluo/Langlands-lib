# Twisted mass under a finite quotient

`FiniteKernelMassStatement` formalizes the comparison of groupoid cardinalities in Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), Proposition 8.2.7, printed pp. 147–149. In the local application $P$ and $Q$ are the geometric points of the local Picard groups for the neutral model and the full model, respectively, and the kernel is the component group of the special fibre.

Suppose $\pi:P\to Q$ is a surjection of commutative groups with finite kernel and intertwines automorphisms $s,t$. Let $M$ carry a $Q$-action and its pullback to $P$, with a compatible automorphism $\tau$. Write $\mathcal C_P$ for the groupoid of pairs $(m,p)$ satisfying $p\,\tau(m)=m$ with changes of trivialization as arrows, and similarly for $Q$. Suppose $\mathcal C_P$ has finite skeleton and finite automorphism groups and that the twist defines an invariant class $\mathrm{cl}_P$ valued in $T_P=(P_s)_{\rm tors}$.

Then $\mathcal C_Q$ is finite in the same sense and has an invariant class $\mathrm{cl}_Q$ in $T_Q=(Q_t)_{\rm tors}$ represented by its twist. There is a surjection $\rho:T_P\to T_Q$ given by $[p]\mapsto[\pi(p)]$. For a character $\chi:T_Q\to K^\times$ over a field of characteristic zero the weighted cardinalities satisfy
$$
 \#^{\chi\rho}\mathcal C_P = \#^\chi\mathcal C_Q.
$$
For a character $\kappa:T_P\to K^\times$ that does not factor through $\rho$, one has $\#^\kappa\mathcal C_P=0$. Each weight is evaluated on the indicated twist class and each term is divided by the order of the automorphism group.

The geometric identification of the kernel, and the substitution of the local mass formula of Proposition 8.2.5 to express the result as an orbital integral, are separate steps.
