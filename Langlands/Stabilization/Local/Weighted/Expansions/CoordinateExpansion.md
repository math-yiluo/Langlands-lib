# From the inverse correction to integral lattice classes

`CoordinateExpansionStatement` gives the scalar regrouping needed to pass
from (3) to the lattice classes in (5) of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.3.2,
printed pp. 281–282. It uses the class relation of II.3.1, p. 276,
and the half spectral parameter of II.1.5, p. 194.

Let $T$ contain all nonzero restricted roots, with both signs. A root
$\alpha$ has integral split character coordinates $\chi_\alpha$. The
linear map $e$ from the real coordinate space to $a$ represents a
character $\beta$ by a vector $X_\beta$, with
$X_{\chi_\alpha}=\alpha$. Only this identity on $T$ is assumed.
Let $S=\chi(T)$, $n=\dim a-\dim\mathfrak a_{\tilde G}$, and put
$\rho_\beta=q(X_\beta)X_\beta$.

For an independent subset $B\subset S$ of size $n$, the weight is

$$
b(B)=2^{-n}\sqrt{\det(\langle\rho_\beta,\rho_\delta\rangle)_{\beta,\delta\in B}}
       \prod_{\beta\in B}\operatorname{sign}\langle X_\beta,\rho_\beta\rangle.
$$

For the correction family with coefficient vectors $q(\alpha)\alpha$
and bases $|\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F$, the assertion is

$$
(-1)^n r_a^G(t)
=\sum_{J\in\mathcal J}\ \sum_{\substack{B\text{ a basis}\\\mathbb Z B=J}}
  (-1)^n b(B)\prod_{\beta\in B}\log|\beta(t)-\beta(t)^{-1}|_F.
$$

Here $r_a^G$ denotes the regular value and $\mathcal J$ the set of
integral spans of the independent subsets just described. The equality
uses the totalized logarithm on both sides. In rank zero the empty
basis gives one.

Two conventions matter in using this identity. The factor $2^{-n}$
comes from the half parameter when summing all signed subsets. Under
equal weights for opposite roots their $2^n$ choices compensate for it.
The factor $(-1)^n$ comes from the inverse in (3). The statement uses
`inverseClassSum` to retain it, whereas the displayed definition in
(5) has no rank sign. It states a scalar identity and makes no
identification of the two conventions for distribution coefficients.
