# The descent family of rational classes in a matching stable class

`Langlands.Endoscopy.Weighted.DescentParametrizationStatement` states that the
family $\phi(y,Z)=\exp(Z)\,y\eta y^{-1}$ of W4 §5.4, p. 152, satisfies the
conditions of `Langlands.Endoscopy.Weighted.DescentFamily`, the structure used
by the fibre count `Langlands.Endoscopy.Weighted.MatchingFibreStatement`, and
that this family meets every rational class of the matching locus. The
argument is the lemma of §3.8 of Waldspurger's *L'endoscopie tordue n'est pas
si tordue*. The file states the result and does not prove it.

## Definitions

Let $G$ be a group with an action of a group $\Gamma$ by automorphisms, and
let `B : TwistedSpace G X` be a twisted space with left translation
`B.left u p` $=u\,p$ and right conjugation `B.conj g p` $=g^{-1}pg$.

- `transportedClass Γ O y` is the set of $Z$ in a $G$-set $\mathfrak g$ that
  are fixed by $\Gamma$ and satisfy $y^{-1}\cdot Z\in O$: the rational points
  of the class $y\cdot O$.
- `descentPoint B exp η y Z` is $\exp(Z)\,y\eta y^{-1}$, written
  `B.left (exp Z) (B.conj y⁻¹ η)`.
- `rationalConjugate j A y`, for a homomorphism $j:R\to G$, is the image
  under $j$ of `rationalTwistSubgroup j A y`, that is,
  $j(R)\cap yAy^{-1}$.

## Hypotheses

The data are a twisted space `B`, a homomorphism `j : R →* G`, subgroups
$N\le I\le M$ of $G$, a base point $\eta\in\tilde G$, a map `t : Y → G`, a
$G$-set $\mathfrak g$ with an action of $\Gamma$, a map
$\exp:\mathfrak g\to G$, subsets $V,O\subseteq\mathfrak g$, sets
$S(y)\subseteq\mathfrak g$ for $y\in Y$, and a subset `locus` of $\tilde G$.
The statement assumes:

1. $j(R)$ is the group of $\Gamma$-fixed points of $G$, so $j(R)$ plays the
   role of the rational points.
2. $N\le I\le M$, $N$ is normal in $I$, and $I$ fixes $\eta$.
3. `TwistRepresentatives Γ M I t`: the values of `t` represent the double
   cosets $M(F)\backslash Y_\eta/I$, where
   $Y_\eta=$ `twistLocus Γ M I` $=\{y\in M : \sigma(y)^{-1}y\in I \text{ for
   all }\sigma\in\Gamma\}$.
4. The actions on $\mathfrak g$ are compatible:
   $\sigma(g\cdot Z)=\sigma(g)\cdot\sigma(Z)$.
5. $V$ is $G$-stable, $\exp(g\cdot Z)=g\exp(Z)g^{-1}$ for $Z\in V$, and
   $\exp$ is injective on $V$.
6. $O\subseteq V$, $O$ is a single $N$-orbit, and $I$ preserves $O$.
7. Strong regularity: for $Z\in O$, the centralizer of $\exp(Z)\eta$ in $M$
   lies in $I$, that is, `B.centralizer (B.left (exp Z) η) ⊓ M ≤ I`.
8. For each $y\in Y$, $S(y)$ is a set of representatives of the
   $\bigl(j(R)\cap t(y)Nt(y)^{-1}\bigr)$-orbits in
   `transportedClass Γ O (t y)`: it is contained in that set, meets every
   orbit, and two of its elements in the same orbit are equal.
9. The locus is the set of points $\exp(Z)\,y\eta y^{-1}$ with
   $y\in Y_\eta$ and $Z$ in `transportedClass Γ O y`.

## Conclusions

Let $\Xi$ be the set of pairs $q=(y,Z)$ with $Z\in S(y)$, and let
$\phi(y,Z)=\exp(Z)\,t(y)\eta t(y)^{-1}$. Write
$M(F)=j(j^{-1}(M))=j(R)\cap M$, $I_y(F)=j(R)\cap t(y)It(y)^{-1}$ and
$N_y(F)=j(R)\cap t(y)Nt(y)^{-1}$. The statement asserts:

1. `DescentFamily B M(F) Prod.fst ϕ I_y(F) N_y(F)`: two members conjugate
   under $M(F)$ have the same $y$ and are conjugate under $I_y(F)$; members
   with the same $y$ that are $N_y(F)$-conjugate are equal; every
   $I_y(F)$-conjugate of a member is $N_y(F)$-conjugate to a member with the
   same $y$; the centralizer of each member in $M(F)$ lies in $I_y(F)$; and
   $N_y(F)\le I_y(F)\le M(F)$ with $N_y(F)$ normal in $I_y(F)$.
2. For every $q=(y,Z)$, the elements of $N_y(F)$ that centralize $\phi(q)$
   are exactly those that fix $Z$.
3. Every member $\phi(q)$ lies in the locus.
4. Every point of the locus is conjugate under $M(F)$ to some member.

## Source and application

The source is J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), `waldspurger-2009-twisted-weighted-fl`,
SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`,
§5.4, p. 152. There $I_\eta=Z_M^\theta M_\eta$,
$Y_\eta=\{y\in M : \sigma(y)^{-1}y\in I_\eta \text{ for all }
\sigma\in\Gamma_F\}$, $\dot Y_\eta$ is a set of representatives of
$M(F)\backslash Y_\eta/I_\eta$, $\Xi[y]$ is a set of representatives of the
$M_{y\eta y^{-1}}(F)$-conjugacy classes in the stable class of
$\mathfrak m_{y\eta y^{-1},\mathrm{sc}}(F)$ corresponding to that of
$\bar Y$, and $\phi(y,X)=\exp(\bar\psi[y]^{-1}(X^*_Z+X))\,y\eta y^{-1}$. W4
cites [9] 3.8 and 5.9 for the fact that every element of the stable class
in $\tilde M(F)$ corresponding to that of $\gamma$ is $M(F)$-conjugate to a
member of the family, and notes that the family is not a system of
representatives.

The application takes $G$ the group of geometric points with its Galois
action, $\tilde G$ the twisted space of geometric points, $M$ the Levi
subgroup, $R$ the group of rational points, $N=M_\eta$, $I=I_\eta$,
`t` the representatives $\dot Y_\eta$, $\mathfrak g$ the Lie algebra with
the adjoint action, $V$ a neighbourhood of $0$ on which the exponential is
defined and injective, and $O$ the geometric class in $\mathfrak m_\eta$
that corresponds to the class of $X^*$. The set $S(y)$ is then the set of
elements $\bar\psi[y]^{-1}(X^*_Z+X)$, transported to
$\mathfrak m_{y\eta y^{-1}}$, for $X\in\Xi[y]$, and the locus is the stable
class in $\tilde M(F)$ that corresponds to that of $\gamma$.

The argument is that of J.-L. Waldspurger, *L'endoscopie tordue n'est pas
si tordue*, in the 2006 manuscript
`waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
`5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`, §3.8,
lemma, pp. 36–38. That lemma says that $\phi(X)=\exp(X)\,y\bar\eta y^{-1}$,
for $X$ in the rational stable classes $\bar C[y]$, takes values in the
stable class $\tilde C$ attached to $\gamma$ and induces a bijection between
the classes of $\bar C$ under $I_{y\bar\eta y^{-1}}(F)$ and the rational
classes in $\tilde C$. Conclusion 1 is the injectivity half of that proof
(p. 38): if $g\phi(X_1)g^{-1}=\phi(X_2)$, the element $y_2^{-1}gy_1$ times
an element of the connected centralizer fixes $\exp(y_1^{-1}X_1)\bar\eta$,
so it lies in $I_{\bar\eta}$ because $G_{\delta_1}=I_{\delta_1}\subseteq
I_{\bar\eta}$ for the strongly regular $\delta_1$ close to $\bar\eta$
([9] 3.1 (2)); hence $y_1=y_2$ and $g\in I_{y_1\bar\eta y_1^{-1}}(F)$. This
is hypothesis 7 here. The statement refines the source's equivalence under
$I_{y\eta y^{-1}}(F)$ to classes under $M_{y\eta y^{-1}}(F)$, as W4 does.

The geometric half of that lemma, that $\phi$ takes values in $\tilde C$
and that every point of $\tilde C$ is conjugate under $G(F)$ to some
$\exp(X)\,y\bar\eta y^{-1}$, uses diagrams ([9] 3.2, 3.4 and [KS] lemma
3.3.B) and is not proved here: it is hypothesis 9, which describes the
locus. Given it, conclusions 3 and 4 follow from the double coset
representatives. Conclusion 2 identifies the subgroup
$Z_G(\phi(y,Z))\cap N_y(F)$, which `MatchingFibreStatement` uses as the
connected centralizer, with the centralizer of $Z$ in $N_y(F)$.
