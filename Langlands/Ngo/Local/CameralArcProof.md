# Monodromy and conductor of a generically regular cameral arc

`Langlands.Ngo.Local.cameralMonodromyOfRegularArc` proves
[`CameralMonodromyStatement`](CameralArc.md). The geometric inertia map and
its defect are (3.7.3)–(3.7.4) on printed p. 47 of Ngô Bảo Châu,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010). The characteristic bound comes from §1.1 on p. 8. The comparison
with a single element of the Weyl group refines the choice of a topological
generator in §5.7 on p. 102. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## The geometric fibre

Let $K$ be algebraically closed, $R=K[[t]]$, $F=K((t))$ and
$\Omega=F^{\mathrm{sep}}$. Write $S$ for the toral algebra, $W$ for the Weyl
group and $\rho$ for its action on $S$. Compose $a:S^W\to R$ with
$R\hookrightarrow F\hookrightarrow\Omega$. Both maps are injective, so
the discriminant remains nonzero. This uses only regularity at the generic
point and allows the discriminant to vanish on the special fibre.

The resulting map $a_\Omega$ has a lift $x:S\to\Omega$ by
`toralRegularPoints`. The equality $x|_{S^W}=a_\Omega$ evaluated on each
invariant is precisely `IsCameralLift a x`. The same theorem gives a unique
$g\in W$ taking any such lift $x$ to any other lift $y=x\circ\rho(g)$.

Every $\sigma\in I=\operatorname{Gal}(\Omega/F)$ fixes the constants and
the values of $a_\Omega$, so $\sigma\circ x$ is again a lift. Applying
simple transitivity to this lift gives the equation
$$
\sigma\circ x=x\circ\rho(\pi(\sigma))
$$
with a unique solution in $W$. This is `freeOrbit_of_lifts`. The action
on points is on the right, which gives the homomorphism `cameralMonodromy`.

## The conductor and the tame quotient

`weylOrderUnit` gives finiteness of $W$ and invertibility of $n=|W|$ in $K$.
Apply `monodromyConductor` with the contragredient action on
$V=(K\otimes_{\mathbb Z}X)^\vee$. The kernel of $\pi$ is open. Replacing
$x$ by $x\circ\rho(g)$ conjugates $\pi$ by $g^{-1}$, so the two fixed
spaces are linearly isomorphic. Their common codimension is the conductor
$\dim_K V-\dim_K V^{\pi(I)}$. This applies to every lift by transitivity.

By `tameFactorization`, $\pi$ factors uniquely through `tameProjection K`,
and $e=|\pi(I)|$ divides $n$. A primitive rotation at level $e$ maps to a
generator of $\pi(I)$. To compare this with level $n$, fix any primitive
$n$-th root $\zeta\in K$. The divisor $n$ itself in `tameGenerator` gives
an inertia element acting by $\zeta$ on every $n$-th root of $t$.

Now take **any** $\sigma$ with this action. Given $x^e=t$, choose $y$ in
$\Omega$ with $y^{n/e}=x$. This is possible by separable closedness since
$n/e$ is invertible. Then $y^n=t$, so
$$
\sigma(x)=(\zeta y)^{n/e}=\zeta^{n/e}x.
$$
This restriction is `ActsBy.of_dvd`. The multiplier $\zeta^{n/e}$ has
order $e$, hence $\langle\pi(\sigma)\rangle=\pi(I)$. The cyclic fixed-space
comparison in `monodromyConductor` gives
$\dim_K V-\dim_K V^{\pi(\sigma)}$ as the same conductor. The argument also
covers $e=1$ and the case of a torus with $n=1$.
