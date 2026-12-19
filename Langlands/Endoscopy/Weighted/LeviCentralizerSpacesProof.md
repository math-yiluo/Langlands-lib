# The Levi section and the barred ellipticity test

`Langlands.Endoscopy.Weighted.leviCentralizerSpaces` proves
[`LeviCentralizerSpacesStatement`](LeviCentralizerSpaces.md), the linear
formulation of the centralizer argument of J.-L. Waldspurger, *À propos du
lemme fondamental pondéré tordu*, §6.3 (4)–(8), (10), pp. 161–163
(`waldspurger-2009-twisted-weighted-fl`, SHA-256
`dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`).
The proof uses only the data of `LeviCentralizerSpaces` and, for the
ellipticity test, the last clause of `realDualTorus`
([RealDualTorusProof](RealDualTorusProof.md)), which proves
[`RealDualTorusStatement`](RealDualTorus.md).

## The centralizer operation

Write $C_\Phi(U)$ for `centralizerSpace B a R Φ U`: the vectors $x\in R$ with
$a(x)(y)=0$ for every $y\in\Phi$ such that $a(u)(y)=0$ for all $u\in U$.
The module proves the following elementary facts.

* `centralizerSpace_le`: $C_\Phi(U)\subseteq R$.
* `centralizerSpace_anti`: if $\Phi\subseteq\Psi$ then
  $C_\Psi(U)\subseteq C_\Phi(U)$, since more equations are imposed.
* `inf_le_centralizerSpace`: $U\cap R\subseteq C_\Phi(U)$, since a vector of
  $U$ satisfies every equation vanishing on $U$.
* `inf_ker_le_centralizerSpace`: $R\cap\ker a\subseteq C_\Phi(U)$, since
  $a(x)=0$ satisfies every equation.
* `centralizerSpace_congr`: $C_\Phi(U)$ depends on $U$ only through the set
  $\Phi_U=\{y\in\Phi : a(u)(y)=0 \text{ for all } u\in U\}$.
* `finite_of_centralizerSpace_eq`: let $\Phi$ be finite and let $f$ be an
  injective family of subspaces with $C_\Phi(f(i))=f(i)$ for every $i$.
  Then $i\mapsto\Phi_{f(i)}$ is an injection into the finite set of subsets of
  $\Phi$, because $f(i)=C_\Phi(f(i))$ is recovered from $\Phi_{f(i)}$. Hence
  the index type is finite.

`le_of_map_le_of_inf_ker_le` reflects inclusions along a linear map $f$.
Let $U,V\subseteq R$ with $R\cap\ker f\subseteq V$ and $f(U)\subseteq f(V)$.
For $x\in U$ choose $v\in V$ with $f(v)=f(x)$. Then $x-v\in R\cap\ker f$ lies
in $V$, so $x\in V$.

## The conclusions

Let $\Phi$ be the set of coroots of `B`, which is finite because the index
type of a `BasedDatum` is finite. Let $\Phi_q$ be `roots q`, contained in
$\Phi$ by `subsystem`. Write $\mathfrak a_L$ for `X.aL L` and
$\mathfrak a_\epsilon$ for `X.aε q L`.

* **Finiteness.** `finite_of_centralizerSpace_eq` applies to `aL` with
  $\Phi$ (by `uniqueBar` and `bar`). It applies to `aε q` with the finite set
  $\Phi_q$ (by `uniqueEps` and `eps`).
* **Inclusion in `aR`.** Both families consist of fixed points of a
  centralizer operation, and such spaces lie in $R$.
* **Inclusion (6).** By `bar`, `centralizerSpace_anti` and `forward`,
  $\mathfrak a_L=C_\Phi(\mathfrak a_L)\subseteq C_{\Phi_q}(\mathfrak a_L)
  =\mathfrak a_{\epsilon}(\mathrm{forward}\,q\,L)$.
* **Equality (8).** By `backward`,
  $\mathfrak a_L(\mathrm{backward}\,q\,L)=C_\Phi(\mathfrak a_\epsilon)$.
  This contains $\mathfrak a_\epsilon\cap R=\mathfrak a_\epsilon$ and is
  contained in $C_{\Phi_q}(\mathfrak a_\epsilon)=\mathfrak a_\epsilon$ by `eps`.
* **Section.** By `forward`, equality (8) and `eps`, the space of
  $\mathrm{forward}\,q\,(\mathrm{backward}\,q\,L)$ is
  $C_{\Phi_q}(\mathfrak a_L(\mathrm{backward}\,q\,L))
  =C_{\Phi_q}(\mathfrak a_\epsilon)=\mathfrak a_\epsilon$.
  Injectivity `uniqueEps` gives $\mathrm{forward}\,q\,(\mathrm{backward}\,q\,L)=L$.
* **Ellipticity (10).** Here `centerIndex G H` is `G.relIndex H`, where $G$
  is the subgroup `(X.barred L).G` and $H$ is the induced centre
  `(X.barred L).induced ((X.proj L).project q)`. Both are cut out by
  characters (`diagonal`, `diagonalInduced`). The last clause of
  `realDualTorus B B` therefore says that the index is finite exactly when the
  real directions of $H$ lie in those of $G$. By `induced` and `ambient` this
  is $a(\mathfrak a_\epsilon(\mathrm{forward}\,q\,L))\subseteq a(\mathfrak a_L)$.
  Equality of the two spaces gives this inclusion. Conversely, both spaces lie
  in $R$, and $\mathfrak a_L=C_\Phi(\mathfrak a_L)$ contains $R\cap\ker a$.
  Thus `le_of_map_le_of_inf_ker_le` gives
  $\mathfrak a_\epsilon(\mathrm{forward}\,q\,L)\subseteq\mathfrak a_L$, and
  (6) gives equality.

The kernel step is needed because the coordinate map $a$ need not be
injective, for instance when passing to an adjoint quotient. The second
datum argument of `RealDualTorusStatement` plays no role in its last clause.
The proof takes it equal to `B`.
