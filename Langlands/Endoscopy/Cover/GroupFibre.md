# The prime factor on one group fibre

`groupPrimeAt` implements the fibrewise root formula of Kaletha,
*Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§4.3, pp. 63–64. Fix a torus point $t$, a torus map $d:S\to H$ and a
cartesian lift $a:X\to C$ between the torus and group double covers.
For $b\in C$ over $d(t)$, lift $(b,t)$ to $X$ using the cartesian square
and apply `primeOnTorus`. Set the value to zero on the other fibres. This
definition uses the root cover $R$, the pinning function and the relative
character $I$. It takes a scalar $\epsilon$ for the normalization.

`GroupFibreStatement` is a derived form of Proposition 4.5.1 and Remark
4.5.2 (pp. 65–68) at a `ComparesAtPosition` with two specified sign labels.
The position provides the classical value $\Delta$ without the discriminant
factor. The statement gives uniqueness and existence for the root character
with parameter $r$, the relative character satisfying the section-ratio law,
and the identification $e$ respecting the two root characters, kernel and
base. It gives `IsPrimeOnTorus` for the transported pinning at scalar one.

Suppose a genuine character $\mu$ of $C$ restricts to a character of $X$
with the prescribed parameter $u_0$. For every scalar $\epsilon$ the function
$\Delta_x$ on $C$ is anti-genuine. On any pair $(v,y)$ in the product of
$R$ and $X$ over $t$ it satisfies

$$
\Delta_x(a(y))=\epsilon\,\mathrm{pin}(e(v))^{-1}I(v,y).
$$

For every $b$ over $d(t)$ one has $\epsilon\Delta=\Delta_x(b)\mu(b)$.
For any auxiliary extension $P:D\to H$ and character $\nu$ on $D$ restricting
to $\lambda^{-1}$ on its kernel, $\mu_1(b,y_1)=\mu(b)\nu(y_1)$ is genuine
and restricts on the auxiliary kernel by $\lambda^{-1}$. On all compatible
lifts over $d(t)$,

$$
\epsilon\Delta\nu(y_1)=\Delta_x(b)\mu_1(b,y_1).
$$

Multiplying the auxiliary lift by a kernel element $k$ multiplies this value
by $\lambda(k)^{-1}$. The identity treats the split classical value twisted
by $\nu$ at this position. The choice of position, the group character, the
cartesian lift and the auxiliary twist enter as hypotheses.
