# The local parameter cokernel and the kernel of first cohomology

`LocalKernelParameterStatement` expresses the nonarchimedean calculation of Kottwitz (1986), §§4.3–4.6, p. 379, with the pairing of §5.6, p. 381. It uses the cokernel description in §4.6. This formulation of the kernel calculation allows any morphism of connected reductive groups, including the inclusion of a connected reductive semisimple centralizer.

Let $F$ be a nonarchimedean local field of characteristic zero with its topology and valuation, $K$ a separable closure and $\Gamma=\operatorname{Gal}(K/F)$. Let $i:I\to G$ be a morphism of connected reductive groups over $F$. For either group $J$, use the natural $\Gamma$-module $M_J=\pi_1(J)$, its torsion coinvariants $A_J=(M_{J,\Gamma})_{\rm tors}$, and the group $D_J=\operatorname{Hom}(M_J,\mathbb C^\times)^\Gamma$ with its topology of pointwise convergence. Write $i^*:D_G\to D_I$ for `localCentrePullback`, induced by $\pi_1(i)$. Put

$$A=\ker(A_I\to A_G),\qquad
 R=\pi_0(D_I)/\operatorname{im}(D_G\xrightarrow{i^*}D_I\to\pi_0(D_I)).$$

`LocalParameterQuotient` denotes $R$ and `localParameterClass` denotes the composite $q:D_I\to R$. `LocalPointedKernel` consists of classes $x\in H^1(F,I)$ mapping to the neutral class in $H^1(F,G)$, using locally constant cocycles on $\Gamma$.

The statement asserts finiteness of $A$ and $R$, surjectivity of $q$, and naturality of `singularPairing` for $i^*$ and pushforward on all of $H^1$. It asks for a unique bijection $d$ of the pointed kernel onto $A$ inducing the local reductive invariant. For every such $d$ it asserts the existence of a unique group isomorphism $e:R\to\operatorname{Hom}(A,\mathbb C^\times)$ such that

$$e(q(\kappa))(d(x))=\operatorname{singularPairing}(\kappa,x).$$

Only the finite dual cokernel is used here. Identifying it with a subgroup defined by the connecting homomorphism of the quotient of dual centres is a separate issue.
