# Ordinary classes and the sign of the relative character

For the quasi-split member of a stable class, `OrdinaryVariationStatement`
compares the cochain formula of Waldspurger with the transporter used for
the positive character weight. It is a derived comparison. The weighting in
Waldspurger C §8.2 omits the absolute discriminant factor $\Delta_{IV}$.
Here we address the character part alone.

## The two classes

Work over a nonarchimedean local field $F$ with separable closure $K$,
absolute Galois group $\Gamma$ and torus $T/F$. Take compatible actions of
$\Gamma$ and $B$ on $X$, with $\Gamma$ acting by automorphisms on $B$ with
locally constant orbit maps. Identify the stabilizer of a fixed rational
point $x$ equivariantly with $A=T(K)$ by $e$. For the Lie application use
geometric Levi points acting by the adjoint action, with $x$ the fixed
regular semisimple base point and $T$ its centralizer.

Take $Z\in X$ and $c\in B$ with $cZ=x$. Let $m$ be a locally constant left
cocycle in $B$ satisfying $m_\sigma\sigma(Z)=Z$. In E §6.5 this is the
product $a_Z(\sigma)n_Z(\sigma)$ of the coroot evaluations over the
inversion set and the chosen Weyl lift. The general statement needs only
the cocycle and action conditions. For a [transporter](../StableOrbit.md)
$b$ from $x$ to a rational point, take $cg=b^{-1}$. Then $g$ sends that
point back to $Z$. `HasOrdinaryClass` specifies $\delta$ as the locally
constant class represented in the stabilizer by
$$
 u_g(\sigma)=c\,g\sigma(g)^{-1}m_\sigma^{-1}c^{-1}.
$$
This is E's formula with trivial inner cocycle, expressed at $x$ by
conjugation by $c$. Put $g_0=c^{-1}$ and denote its class by $\delta_0$.
The statement gives existence and uniqueness of both classes and identifies
$$
 \delta\delta_0^{-1}=e_*[b^{-1}\sigma(b)].
$$
Indeed $u_{g_0}$ is the inverse of the cocycle $c m_\sigma\sigma(c)^{-1}$
in the abelian stabilizer. Multiplying $u_g$ by $u_{g_0}^{-1}$ cancels
$m_\sigma$ and gives $b^{-1}\sigma(b)$. With $h=cg$ carrying the point
back to $x$, this is $h\sigma(h)^{-1}$, in agreement with the
[inverse transporter](../LocalDuality/KappaTransporter.md).

## Character and normalization

Let $d$ be any group isomorphism from continuous $H^1(F,T)$ to the
torsion of $X_*(T_K)_\Gamma$. Restrict a fixed dual point $\kappa$ to that
torsion to get $s$. The statement gives
$$
 \frac{s(d(\delta)^{-1})}{s(d(\delta_0)^{-1})}
 =\operatorname{transporterWeight}(d,\kappa^{-1},b).
$$
`transporterWeight` evaluates the indicated dual point **positively** on
$d(e_*[b^{-1}\sigma(b)])$ and takes the underlying complex number. It is
constant on rational classes. The inverse on the left comes from E §8.4(1).
Kottwitz (5.1) also has the inverse on the pairing with $h\sigma(h)^{-1}$.
Thus with identical class coordinates one uses inverse dual parameters to
compare this variation with the positive evaluation of HD Definition 16.1.
The statement includes existence and uniqueness of the [cup-normalized
class map](../LocalDuality/TorusDuality.md). When $d$ has that normalization
the character used on the right satisfies `IsKappaCharacter` in the identity
chart for $\kappa^{-1}$. Identifying a valuation map with that class map and
relating completed loop points to Galois classes are separate comparisons.

If there is a $C$ carrying $Z$ to $x$ with $C^{-1}\sigma(C)=m_\sigma$,
then $c C^{-1}$ stabilizes $x$ and $u_{g_0}$ is a coboundary. The statement
gives $\delta_0=1$ and base factor one, even if $c\ne C$. This is the
cohomological step of the Kostant normalization. Kottwitz Lemma 4.3 gives
the required lift for the pinned slice $\mathfrak b_0+X_-$ in characteristic
zero. This statement does not construct such a lift in either characteristic.
In particular the citation cannot by itself justify a positive-characteristic
application of the normalization in HD Proposition 16.3.

## Sources

* Waldspurger E, `waldspurger-endoscopie-changement-caracteristique-preprint`, §6.5 pp. 57–58, §8.2 p. 66 and §8.4(1) p. 69, SHA-256 `17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`.
* Waldspurger C, `waldspurger-2009-changement-integrales-ponderees`, §8.2 pp. 1813–1814, SHA-256 `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
* Kottwitz, `kottwitz-transfer-lie-1999-pdf`, Lemma 4.3 and §5.1 p. 135, (5.1) and Theorem 5.1 p. 137, SHA-256 `061b0afa0463613f86b5320cf657f635c466126df2c2d88daa15408f16f862f7`.
* Halleck-Dubé, `halleck-dube-2611-26750-v1`, §15.1 pp. 135–136, Definition 16.1 and Proposition 16.3 pp. 149–151, SHA-256 `c02813f2fa918d3256c7032d4e903f56e5612eaf16266b742e95334bff4b4aed`.
