# Signed Shapiro induction from the ordinary cocharacter formula

`Langlands.Endoscopy.Cover.signedInduction` proves `SignedInductionStatement`
from `Levi.StabilizerArtin`. The result deduces `CoverDatum.IsInductionCompatible`
for any signed datum over the finite Galois extension $K/F$. It applies in
arbitrary characteristic, with the field topologies of the statement.

The ordinary calculation comes from T. Kaletha, *On L-embeddings and double
covers of tori over local fields*, Amer. J. Math. 148 (2026), §2 p. 1235 and
the proof of Lemma 3.4.4 pp. 1244–1245, source `kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.
Kaletha constructs a parameter on the pair stabilizer from ζ-data. Here
`IsPairParameter` supplies that cocycle directly. We compute the induction
from the pair stabilizer and its pullback, using `IsOrbitNormalized` to
evaluate the character on the orbit torus.

## A torus for one signed orbit

Write $G=\operatorname{Gal}(K/F)$, $H=G_a$, $P=G_{\pm a}$ and
$W_B=q^{-1}(B)$ for a subgroup $B$ of $G$. Stabilizers refer to the
index $a$, even if the character $\bar a$ labelling it is zero or labels
several indices. Define
$$
 d(s)=[sa=a]-[sa=-a],\qquad b=(\bar a,d)\in X^*(T_K)\times\mathbb Z^G.
$$
The action on functions is $(g d)(s)=d(g^{-1}s)$. The integral span $N$ of
the translates of $b$ is a finite free lattice since the ambient lattice is
finite free. This construction uses functions on $G$ and works even if the
index set lives in a larger universe.

The lemma `cyclic` uses `torusGaloisLatticeRealization` to realize $N$ as
$X^*(J_K)$ for a torus $J$ split by $K$. Write $\beta$ for the character
corresponding to $b$. The first projection on $N$ is equivariant, so
`IsSplitTorus.existsUnique_hom_of_equivariant_characterMap` gives a morphism
$p:T\to J$ with $p^*\beta=\bar a$. For $g\in P$ both components of $b$
transform by the same sign $\epsilon(g)$, equal to $1$ on $H$ and $-1$
on $P\setminus H$. Indeed
$$
 d(g^{-1}s)=[sa=ga]-[sa=-ga].
$$
Thus $g\beta=\epsilon(g)\beta$.

By the perfect lattice pairing, evaluation of the function component at
$1$ gives a cocharacter $\nu$ of $J_K$. For $\chi$ corresponding to
$(\lambda,h)\in N$, Galois invariance gives
$$
 \langle\chi,s\nu\rangle=\langle s^{-1}\chi,\nu\rangle=h(s).
$$
Every translate of $d$ is right $H$-invariant, so this holds for every
function component in $N$. Consequently $H$ fixes $\nu$ and
$\langle\beta,s\nu\rangle=d(s)$. These are the properties used in `orbit`.

On $J(F)$ the value of $\beta$ alone determines a point. By Galois
equivariance, equality of this value implies equality on all translates,
then on their integral span by multiplicativity. The lemma `point_ext` uses
`EquivariantCharacterValueDescent.eq_of_characterValue_eq` over $K$ and
`GaloisPoint.extend_injective` to conclude equality over $F$.

## The cocycle and the identity pair coset

For the given right transversal $S$ of $W_P$ write $tw=u_t(w)r$ with
$r\in S$ and $u_t(w)\in W_P$. For $b'\in X^*(J_K)$ and $z\in\mathbb C^\times$
write $z^{b'}$ for the dual point taking $m$ to $z^{\langle b',m\rangle}$.
The lemma `shapiro` constructs
$$
 Z(w)=\prod_{t\in S} c(u_t(w))^{q(t)^{-1}\beta}.
$$
The subgroup $W_P$ is open since $G$ is finite discrete. The representative
of a coset is locally constant, hence each $u_t$ is continuous with image in
$W_P$. Continuity of $c$ there gives continuity of each cocharacter coordinate
of the finite product, which suffices for the analytic dual.

For the cocycle law use $u_t(ww')=u_t(w)u_r(w')$ and
$$
 q(w)q(r)^{-1}\beta=q(t)^{-1}q(u_t(w))\beta
 =\epsilon(q(u_t(w)))q(t)^{-1}\beta.
$$
The sign is exactly the action on $c(u_r(w'))$ in `IsPairParameter`.
Galois invariance of the pairing moves $q(w)$ to the tensor point. Since
$t\mapsto r$ permutes $S$ (`prod_cosetRep_mul`), multiplication gives
$Z(ww')=Z(w)\,q(w)Z(w')$, where $q(w)$ acts on the second factor.

For $v\in W_H$, evaluating $Z(v)$ at $\nu$ gives exponents $d(q(t))$.
Only the unique $t\in S\cap W_P$ contributes. Its representative after
multiplication by $v$ is again $t$, so $u_t(v)=tvt^{-1}$. Applying the
pair cocycle identity to $t(vt^{-1})$ and $tt^{-1}$ gives
$c(tvt^{-1})=c(v)^{\epsilon(q(t))}$. Raising this to $d(q(t))=\epsilon(q(t))$
gives $Z(v)(\nu)=c(v)$, even if $t$ exchanges the indices. This proves
`conjugate` and `evaluate` without requiring $1\in S$.

## Normalization and pullback

Let $x\in (K^H)^\times$ and $t_0\in T(F)$ satisfy
$\operatorname{orbitMap}_a(x)=\bar a(t_0)$. By `IsStabilizerSurjective`
choose $v\in W_H$ with $\operatorname{art}(W_H,v)=x$. The assumed restriction
of $c$ gives $c(v)=f(x)$. Apply `IsOrbitNormalized` to $J,\nu,v$ to obtain
$r_0\in J(F)$ with
$$
 \beta(r_0)=\prod_{s\in U}s(x)^{d(s)},\qquad (L_J Z)(r_0)=Z(v)(\nu),
$$
where $U$ is a left transversal for $G/H$. For each $g\in G$ the unique
$s\in U$ with $sa=ga$ satisfies $s^{-1}g\in H$, so $s(x)=g(x)$. Thus the
positive indicator selects $x$. The negative indicator contributes nothing
in the asymmetric case and selects $\tau(x)$ if $\tau a=-a$. The resulting
product is respectively $x$ or $x/\tau(x)$, exactly `orbitMap` (`select`
and `orbit_product`). This last ratio is the norm-one coordinate in the
symmetric case. Hence $\beta(r_0)=\beta(p(t_0))$ and $r_0=p(t_0)$.

Finally `ordinaryPull` precomposes $Z$ with $p_*$ on cocharacters. The lemma
`pull` uses compatibility of the pairing with composition and equivariance of
$p^*$ to replace $q(t)^{-1}\beta$ by the label of $q(t)^{-1}a$ in each
factor. This is the required product. Naturality gives
$$
 (L_T(p^*Z))(t_0)=(L_J Z)(p(t_0))=Z(v)(\nu)=c(v)=f(x).
$$

The implication keeps the full hypotheses of `SignedInductionStatement`.
Only the naturality part of `IsSplittingCorrespondence` is needed. Once the
pair parameter and its restriction are supplied, this argument also needs
no separate use of surjectivity of $q$ or the triviality of $f$ on pair-field
units. Existence of the assumed ordinary family is outside this implication.
