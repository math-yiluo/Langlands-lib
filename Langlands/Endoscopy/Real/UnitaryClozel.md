# Clozel's operator for quasi-split real unitary base change

`Langlands.Endoscopy.Real.Unitary` uses the signed antidiagonal $\Phi$ and
`twistGL` of `UnitaryBaseChange`. Write $\Pi$ for the action `ρ` of
$GL_N(\mathbb C)$ on the complex vector space $V$. `ClozelOperator ρ` records
the **compact** input and the central law needed to construct the quasi-split
operator. The intended application takes the smooth vectors of the unitary
principal series for a discrete parameter `d`, in normalized induction, with
the ordered angular exponents `m` of `HasWeights d.param m`. Existence of this
realization and of the compact operator, and extension to a Hilbert space,
are external inputs. The algebraic construction requires no topology on $V$.

## Two compact weights

For $i=0,\ldots,N-1$, the exponents $m_i$ in $(z/|z|)^{m_i}$ are strictly
decreasing and congruent to $N-1$ modulo two. In Clozel's notation the
parameter on the compact torus corresponds to $\mu=m/2$. For the positive
roots $e_i-e_j$ with $i<j$, the half sum has coordinates
$\rho_i=(N-1)/2-i$. Thus the compact inner form representation $\pi^1$
has highest weight

$$\lambda_i=\mu_i-\rho_i=(m_i-(N-1))/2+i.$$

`compactWeight_eq` checks this formula in doubled coordinates, using parity
to remove the integer division in `compactWeight`. On a scalar $zI$ of the
compact form the highest weight line has character $z^{\sum_i\lambda_i}$.
As the scalar is central this is the character on the entire irreducible
representation.

The minimal compact type in the **complex** principal series has extremal
weight $2\mu=m$, dominant in the chosen order. Clozel works on the compact
derived group, here $SU(N)$. Restriction to its torus forgets simultaneous
integer shifts of all the weights. `IsMinimalType` tests a nonzero
finite-dimensional subspace invariant under all matrices fixed by
`compactTwist` of determinant one. It requires the trace on each such
diagonal matrix $\operatorname{diag}(t)$ to satisfy

$$\operatorname{tr}(\Pi(\operatorname{diag}(t))|_W)\,a_0(t)=a_m(t),
\qquad a_b(t)=\det(t_i^{b_j+N-1-j})_{i,j}.$$

This is the Weyl character formula with denominator cleared. The staircase
has the same root differences as the half sum and a common shift cancels
on the determinant-one torus. For continuous compact types the trace on
the regular torus determines the character by continuity and conjugacy.
The character determines the multiplicities of irreducibles, so the test
specifies one copy in that setting. Lean uses this trace condition directly.
`occurs` supplies at least one copy. The involutive compact intertwiner
$A_\tau$ must fix every vector of every such copy by `normalized`.

## Transport and its central correction

`compactTwist` is $\tau(g)={}^t\!\bar g^{-1}$, and `twistGL_inner` gives
$\sigma=\operatorname{Ad}(\Phi)\tau$. `compactTwist_signed` and `inner_norm`
compute $\tau(\Phi)=\Phi$ and
$z_0=\Phi\tau(\Phi)=(-1)^{N-1}I$. Thus `compactFactor m` represents

$$c=\pi^1(z_0)=\left((-1)^{N-1}\right)^{\sum_i\lambda_i}.$$

The field `central` assumes the central norm identity at $z_0$ from
Clozel's Lemma 7.1. It has the form $\Pi(z_0)=c^2 I_V$ because
$\tau(z_0)=z_0$. By compact intertwining, the square of `raw`, the product
$\Pi(\Phi)A_\tau$, is $\Pi(z_0)$. `ClozelOperator.A` is the linear
equivalence

$$A_\sigma=c^{-1}\Pi(\Phi)A_\tau.$$

`involutive` follows by cancelling the two inverse factors against the
square of `raw`. `intertwining` uses $\sigma(g)\Phi=\Phi\tau(g)$ to give
$A_\sigma\Pi(g)=\Pi(\sigma(g))A_\sigma$. On a minimal type
`A_on_minimal` reduces the formula to $c^{-1}\Pi(\Phi)$. In this model
$c^2=1$, hence `raw_involutive` also holds. Involutivity alone cannot
select the extension. For $N=2$ and $m=(3,-1)$, `compactFactor_two`
computes $c=-1$ from $\lambda=(1,0)$.

## Regular norm and tested characters

`IsTwistRegular x` means that $x\sigma(x)$ has separable characteristic
polynomial, the regular semisimple condition over $\mathbb C$ for this
general linear group. `IsNorm x y` asks that the real unitary point $y$ be
complex conjugate by a change of basis to $x\sigma(x)$. On the regular set
this describes the superstable class in Clozel's norm. The complex
centralizer is a torus, so conjugating the elements also conjugates their
Cartans. `twistedSquare_conj` checks that replacing $x$ by
$b^{-1}x\sigma(b)$ conjugates the product by $b^{-1}$, proving
`isNorm_twistedConj`.

`ClozelRegularIdentity d C D S` is the pointwise input for specified
densities. It includes the weight match with `d`, existence of a real norm
representative for every twisted regular $x$, and, for **every** such
representative $y$,

$$D(C.A,x)=\epsilon\sum_{i\in\mathrm{Occ}}S_i(y),\qquad
\epsilon=(-1)^{pq},\quad q=\lfloor N/2\rfloor,\quad p=N-q.$$

The real symmetric space has dimension $2pq$ and the centre is compact,
giving `clozelSign`. This sign multiplies the packet character independently
of the factor $c^{-1}$ in the operator. The finite nonempty index counts
packet occurrences once each. In the application $S_i$ is the regular
character of that occurrence and $D(C.A,-)$ is the twisted character with
$A_\sigma$ on the right of $\Pi(x)$. These are distribution densities.
There is no pointwise operator trace on an infinite-dimensional space in the
definition. The identification with the actual packet, the base change of
`d`, and their character densities must be supplied separately. Values of
$D$ at other operators play no role. The predicate records the formula of
Theorem 7.2 in the quasi-split case, without proving that theorem.

`normRep` chooses one representative where possible. `at_normRep` uses
the formula for all representatives, so the resulting sum on the regular
set is independent of this choice. Put $S=\sum_i S_i$. Given regularity
almost everywhere for the GL measure, `integrable` transfers integrability
of $fD(C.A,-)$ to $f(S\circ\mathrm{normRep})$ by almost everywhere equality
after multiplying by $\epsilon$, using $\epsilon^2=1$. This avoids a
measurability assumption on the choice itself. `integral` takes the constant
sign outside the integral.

For tests $f$ on GL and $h$ on the unitary group, `tested` assumes
integrable density formulas for the respective tested traces $T(C.A)$
and $t_i$. In the intended use the measures $\mu,\nu$ are the Haar measures
of the integrated actions, $T(C.A)$ traces $\Pi(f)A_\sigma$, and $t_i$
traces the action of $h$. A separate geometric hypothesis `hgeo` requires,
for the integrable pullback,

$$\int f(x)S(\mathrm{normRep}(x))\,d\mu(x)=\int h(y)S(y)\,d\nu(y).$$

Substitution and integration of the finite sum give
$T(C.A)=\epsilon\sum_i t_i$. The proof works for any measures satisfying
the hypotheses. Obtaining `hgeo` from orbital matching, including the
quotient measures, is a separate question. This is a conditional test
identity in the indicated convention. Neither agreement with Whittaker
normalization nor any change of geometric transfer is inferred here.

## Sources

* L. Clozel, *Changement de base pour les représentations tempérées des groupes réductifs réels* (1982), `clozel-1982-changement-base-temperees-reels`, SHA-256 `6d138d17889eb39fd8f5fbdd37f08d6dd58c8cfd36780711a68b37de613810f4`. See Ch. 2, pp. 53–57, Proposition 2.5(a), Definition 2.7, Propositions 2.8 and 2.10 and Theorem 2.13 for regularity, norm and stability. Ch. 6, pp. 92–93, Propositions 6.5–6.6 and p. 96, Proposition 6.10 give the weight and compact normalization. Ch. 7, pp. 102–104, Lemma 7.1 and Theorem 7.2 give the central law, operator, sign and regular identity. See also the Weyl formula and comparison on pp. 107–108. The alternant, signed matrix calculation and conditional integration are specializations and deductions here.
* N. Arancibia, C. Mœglin and D. Renard, *Paquets d'Arthur des groupes classiques et unitaires* (2018), `arancibia-moeglin-renard-2018-paquets`, SHA-256 `bcfeb179c68178b3dc107558cf6ee46535bda814f6eaf86928e5df0a90d3c296`, §11.5, p. 1088, note (2), on the distinction between minimal type and Whittaker normalization.
