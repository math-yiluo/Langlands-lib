# Conjugate self-duality and the classical sign table

Work with a homomorphism $\rho:\Gamma\to\mathrm{GL}_N(\mathbb C)$.
The algebra below applies before taking equivalence classes. It only uses the underlying group of the parameter domain. In particular it imposes no continuity, semisimplicity, algebraicity or boundedness conditions and makes no assertion about the image of an L-embedding.

## The lift

`ConjugationData` records an automorphism $c$ of $\Gamma$ and $d\in\Gamma$ with
$c(d)=d$ and $c^2(g)=d^{-1}gd$. For a quadratic field extension take $W_E$ normal in $W_F$ and $w\in W_F\setminus W_E$. Then $w^2\in W_E$ and `ofLift` gives
$$c(g)=w^{-1}gw,\qquad d=w^2.$$
The constructor works for any normal subgroup containing $w^2$. With $s=w^{-1}$ the formula $sgs^{-1}$ of AGIKMS agrees with Mok (2.2.3). Thus the square used below is $s^{-2}$. Replacing $w$ by $wa$ gives `changeLift` with $c'(g)=a^{-1}c(g)a$ and $d'=d\,c(a)a$ by multiplication in the ambient group.

`prodTrivial` extends the automorphism by the identity and the square by $1$. Apply it to the Deligne factor when present, then the Arthur factor for AGIKMS. The same construction accommodates Mok's compact $\mathrm{SU}(2)$ convention. For $E=F$, `untwisted` gives $c=\mathrm{id}$ and $d=1$ on the whole domain.

## Forms and matrices

`IsConjugateSelfDual` asks for an invertible intertwiner from $\rho$ to $(\rho\circ c)^\vee$, in the basis dual to the standard basis. Dualizing gives the equivalent orientation $\rho\circ c\simeq\rho^\vee$ of Mok. `IsInvariantPairing` requires a nondegenerate complex bilinear form on column vectors with
$$ B(\rho(c(g))x,\rho(g)y)=B(x,y). $$
`HasParity` requires $\varepsilon\in\{1,-1\}$ and such a form satisfying
$$ B(x,y)=\varepsilon B(y,\rho(d)x). $$
For ordinary self-duality this is symmetry or skew symmetry. Parity is existential for each sign. For example, on two trivial summands the identity matrix and the standard alternating matrix give the two different signs.

`HasMatrixParity` uses the same sign condition and asks for $A\in\mathrm{GL}_N(\mathbb C)$ satisfying
$$ \rho(c(g))^t A\rho(g)=A,\qquad A^t=\varepsilon A\rho(d). $$
These are the coordinate equations for $B(x,y)=x^t A y$, using the ordinary transpose throughout.

## Standard dimensions and restrictions

| Predicate | Group | $N$ | Parity | Determinant |
|---|---|---:|---:|---|
| `ForOddSO` | $\mathrm{SO}_{2n+1}$ | $2n$ | $-1$ | $1$ |
| `ForSp` | $\mathrm{Sp}_{2n}$ | $2n+1$ | $+1$ | $1$ |
| `ForEvenO` | $\mathrm O_{2n}^{\eta}$ | $2n$ | $+1$ | $\eta$ |
| `ForUnitary` | $\mathrm U_n$ | $n$ | $(-1)^{n-1}$ | unrestricted |

The first three rows use `untwisted`. Determinants are equalities of characters on the entire domain. In the full even orthogonal row the caller supplies the discriminant character inflated to that domain, trivial on the extra factors and possibly trivial everywhere. The predicate compares it to the determinant and does not construct the character or distinguish connected special orthogonal orbits. The last row takes the quadratic data and uses standard base change, before twisting by any $\chi_\kappa$. The formulas are defined on natural indices, with $n\ge1$ intended in the unitary row.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, `agikms-2410-13504-v3-pdf`, §1.5, printed pp. 19–20, conjugate representation, standard dimensions and the two displays for sign and determinant. PDF SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* Mok, `mok-1206-0882-v5`, §2.2, pp. 10–12, (2.2.1), (2.2.3)–(2.2.6) and the standard base change discussion. PDF SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
