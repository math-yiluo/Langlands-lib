# The algebraic χ-character and the sign torsor on fibres

`Langlands.Endoscopy.Cover.verticalCharacter` proves `VerticalCharacterStatement`
of the module `Langlands.Endoscopy.Cover.VerticalCharacter`. Let $D$ be a
`CoverDatum` over $K/F$ and let $\chi$ satisfy `D.IsChi χ`. No topology on $F$, $K$
or `D.DoubleCover` enters the proof. It uses two results of
`Langlands.Endoscopy.Cover.AdmissibleCharacterProof`:

- `CoverDatum.orbitHom` is the homomorphism $p\mapsto\prod_O\chi_{\alpha_O}(p_O)$
  on `D.lifts`, the product taken over one representative of each signed orbit;
- `CoverDatum.IsChi.vertical` says that on a lift $p$ above $1$ this product
  equals the product `D.orbitProduct D.normSign p` of the quadratic norm signs.

## The character

Let $f$ be the homomorphism on `D.SignedLift` sending $(e,p)$ to
$e\cdot\prod_O\chi_{\alpha_O}(p_O)$. A generator of `D.relations` is a signed
lift $(e,p)$ satisfying `TrivialLift`: $p$ lies above $1$ and $e$ times the
product of the norm signs of $p$ is $1$. By `IsChi.vertical`, $f(e,p)$ is
exactly this product, so the generators, and with them `D.relations`, lie in
the kernel of $f$. Hence $f$ descends to a homomorphism $\theta$ on
`D.DoubleCover`. It satisfies the product formula on every class
`D.toCover p` by construction, and it sends `D.inl e` to $e$ because the orbit
homomorphism sends the trivial lift to $1$. Every element of the quotient is a
class `D.toCover p`, so the product formula determines any character with these
properties, which gives uniqueness.

## Injectivity and the kernel

If `D.inl e = D.inl e'`, applying $\theta$ gives $e=e'$ in $\mathbb C^\times$,
hence in $\mu_2(\mathbb C)$.

If `D.toCover p = 1`, applying `D.projection` shows that $p$ lies above $1$,
and applying $\theta$ shows that the sign of $p$ times the $\chi$-product
is $1$. `IsChi.vertical` replaces the $\chi$-product by the product of norm
signs, which is the condition `TrivialLift p`. Conversely a signed lift
satisfying `TrivialLift` belongs to the generating set of `D.relations`, so
its class is trivial.

## Fibres

Let $x,y$ be classes with the same projection and represent $y/x$ by a signed
lift $(a,p)$; then $p$ lies above $1$. Each norm sign is $\pm1$, so their
product $e$ squares to $1$ (the private lemma `normSign_sq`) and lies in
$\mu_2(\mathbb C)$. The quotient of $(a,p)$ by $(ae,1)$ is $(e^{-1},p)$, which
satisfies `TrivialLift` since $e^{-1}e=1$. By the kernel description the class
of $(a,p)$ is `D.inl (a * e)`, so $y$ is the translate of $x$ by the sign $ae$.
The sign is unique because `D.inl` is injective. Conversely `D.inl z` lies above
$1$, so the projection of a sign translate of $x$ is that of $x$.
