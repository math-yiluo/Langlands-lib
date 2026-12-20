# Rational Lie classes and stabilizers under a Levi inclusion

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4
(3)–(4), pp. 153–154, compares the rational classes in two stable Lie
orbits by inclusion. `LeviLieClassesStatement` makes this comparison
on the full Lie algebras, so that the translated vectors occurring in
the exponential may be used. The stabilizer identities also apply to
the inclusion in the ambient group in §4.4, p. 145.

Let $i:R\to G$ represent the centralizer of a split subtorus $A$ of a
connected reductive group over a characteristic-zero field $F$, with
algebraic closure $K$. Take $x\in\mathfrak r(F)$ and put $Y=di(x)$.
Suppose the full scheme centralizer of $Y$ is a maximal torus.
With $r=i(F)$ and $T=\operatorname{Stab}_{G(F)}(Y)$ the conclusions are

$$
T\subseteq r(R(F)),\qquad
r^{-1}(T)=\operatorname{Stab}_{R(F)}(x).
$$

There is a rational cocharacter $\chi$ defining the same Levi. The
geometric stabilizer of $Y$ lies in $Z_G(\chi)(K)$, and `leviClassMap`
is bijective on `StableOrbit.RationalClasses` for the adjoint action
on $\mathfrak g(K)$ based at $Y$. Explicitly, if $(X_l)$ meets every
$R(F)$-orbit in the rational locus of the $R(K)$-orbit of $x$ once,
then $(di(X_l))$ meets every $G(F)$-orbit in the rational locus of
the $G(K)$-orbit of $Y$ once.

The centralizer contains $A$ because $Y$ comes from the Lie algebra
of $R$. Since the full centralizer is commutative it lies in $R$.
This gives the geometric stabilizer condition of
`LeviRationalClassesStatement`. The differential of the inclusion is
injective and intertwines the actions. Consequently one can read the
Levi orbit in the ambient Lie algebra and descend its Galois-fixed
vectors to $\mathfrak r(F)$.
