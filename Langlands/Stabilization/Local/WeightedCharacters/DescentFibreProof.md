# Proof of the comparison for complementary Levi translates

`descentFibre` proves `DescentFibreStatement`. It handles the two
projections symmetrically in the index argument of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.1,
pp. 1181–1182. The route below is the one the Lean proof takes.

## The projection

Let $p:T\to T/B\times T/C$ be `descentProjection B C`.

- Surjectivity (`projection_surjective`). Take representatives $b,c$ and
  use $BC=T$ to write $b^{-1}c=vw$ with $v\in B$ and $w\in C$. Then $bv$
  maps to $(bB,cC)$.
- Kernel. `MonoidHom.ker_prod` and the kernels of the two quotient maps
  give $\ker p=B\cap C$.
- The formula $q(tA)=p(t)$ on representatives holds by the definition of
  `weightClass`.

The kernel identity turns the hypothesis $[B\cap C:A]\neq 0$ into
$[\ker p:A]\neq 0$. `weightClass_fibres` from the module
`MaximalWeightProof`, applied to the support $X\times Y$, then gives a finite
set $U\subset T/A$ with three properties. Its elements are exactly the classes
$t$ with $q(t)\in X\times Y$. Its cardinality is
$|X\times Y|\,[B\cap C:A]=|X||Y|[B\cap C:A]$. Every sum over $X\times Y$
is the sum over $U$ of the pulled-back terms with the factor
$[B\cap C:A]^{-1}$.

## The index identity

The index identity uses the modular law in the lattice of subgroups of an
abelian group (`covers_index`). If $DT=Z$ and $D\le I$ then
$D(T\cap I)=I$, so $[I:D]=[T\cap I:T\cap D]$. Fix $t\in U$ with
$q(t)=(x,y)$, and write $D=D_t$, $F=F_x$, $H=H_y$, $F_0=F\cap T$,
$H_0=H\cap T$ (`centre_indices`). Apply the modular law to $I=F\cap H$. The
two indices on the left of the comparison then telescope to
$[F_0\cap H_0:A]$.

Compute this index through $B\cap C$ instead (`pair_index`). The remaining
index $[F_0\cap H_0:B\cap C]$ is the product of the relative indices
`B.relIndex (C ⊓ (F₀ ⊓ H₀))` and `C.relIndex (F₀ ⊓ H₀)`, by
`Subgroup.relIndex_inf_mul_relIndex`. Since $C\le H_0$, the first
intersection is $C\cap F_0$, and since $BC=T$ the modular law makes the
first index $[F_0:B]$. Since $B\le F_0$, also $CF_0=T$, so the modular law
makes the second index $[H_0:C]$. Multiplying by $[B\cap C:A]$ gives the
stated identity.

## The weighted sums

Expand the product of the sums over $X$ and $Y$, times $d$, into one sum
over $X\times Y$. Pull it back to $U$ with the summation identity of
`weightClass_fibres`. Under `DescentComplementary` the stable coefficient
`descentE` unfolds to $d/[F_x\cap H_y:D_t]$. Substitute the index identity
term by term. The remaining algebra (`scale_product`) uses only the
multiplicativity of inversion in $\mathbb C$, where $0^{-1}=0$. The only
cancellation that needs a nonzero cardinality takes place inside
`weightClass_fibres`.
