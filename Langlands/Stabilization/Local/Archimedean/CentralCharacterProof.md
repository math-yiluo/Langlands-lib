# The central-character variant of Arthur's symbol: proof

The theorem `centralCharacterVariant` proves
`CentralCharacterVariantStatement` of
`Langlands/Stabilization/Local/Archimedean/CentralCharacter.lean`, the
central-character variant of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, IX.1.8, printed pp. 997–1000 (source
`moeglin-waldspurger-2016-twisted-stabilization-2`), at the level of Lie
algebras, for the symbol
$\mathrm{symb}(a)=\sum_{k,l}c^G_M(Y_k)\,a(k,l)\,B_l$ of Arthur's formula
IX.1.6 (1) (`RealLeviDatum.arthurSymbol`). Its three parts are
`arthurSymbol_central_mul` (`CentralSymbolStatement`),
`arthurSymbol_sub_mem_centralCharacterIdeal` (`CentralCharacterStatement`) and
`arthurSymbol_characterShift` (`CharacterShiftStatement`).

All three results and Harish-Chandra's isomorphism (MW IX.1.5) assume that
$\mathfrak g$ is a finite-dimensional complex Lie algebra. Let $\mathfrak h$
be a split Cartan subalgebra and $\sigma$ a regular twist. The theorem
`harishChandraMap_isomorphism` of
`Langlands.Stabilization.Local.Archimedean.HarishChandraMapProof` proves
`HarishChandraMapStatement`. In particular, $\sigma$ preserves the sum
$\mathfrak q$ of the nonzero weight spaces (`rootSubmodule H`) and
$\Gamma_\sigma:\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)\to
U(\mathfrak g)$ (`symmetricHarishChandraMap`) is bijective. The proof of the
isomorphism uses finite dimensionality to deduce surjectivity of
$\sigma-1$ on $\mathfrak q$ from injectivity. We also use that
$\mathfrak h$ is abelian (the field `isLieAbelian` of
`Langlands.Algebra.HarishChandra.IsSplitCartan`).

Throughout, $U=U(\mathfrak g)$, $Y$ is
a basis of $\mathrm{Sym}(\mathfrak q)$ (`symmetricTensors`) and $B$ a basis of
$\mathrm{Sym}(\mathfrak h)$. The auxiliary declarations are in the namespace
`Langlands.Stabilization.Local.Archimedean.CentralCharacterVariant`.

## Step 0: uniqueness of expansions and linearity of the symbol

Section `Symbol`.

- `arthurForm D ν Y` is the linear form on $\mathrm{Sym}(\mathfrak q)$ with
  $Y_k\mapsto c^G_M(Y_k)$, where
  $c^G_M(Y_k)$ is `D.arthurConstant ν (rootTensorEnveloping H Y_k)` as in
  `RealLeviDatum.arthurSymbol` (`Module.Basis.constr`).
- `arthurContraction D ν Y` is the linear map
  $\Phi:\mathrm{Sym}(\mathfrak q)\otimes\mathrm{Sym}(\mathfrak h)\to
  \mathrm{Sym}(\mathfrak h)$, $y\otimes S\mapsto c^G_M(y)\,S$
  (`arthurContraction_tmul`). For every linear endomorphism $f$ of
  $\mathrm{Sym}(\mathfrak h)$, $\Phi\circ(1\otimes f)=f\circ\Phi$
  (`arthurContraction_comp_map`, checked on pure tensors).
- With the tensor-product basis $\mathfrak b=Y\otimes B$
  (`Module.Basis.tensorProduct`, $\mathfrak b(k,l)=Y_k\otimes B_l$), the symbol
  of $a$ is $\Phi(\mathfrak b^{-1}a)$, where $\mathfrak b^{-1}a=\sum
  a(k,l)\,Y_k\otimes B_l$ is the element with coordinates $a$
  (`arthurSymbol_eq`), and $a$ is an expansion of $V$ exactly when
  $\Gamma_\sigma(\mathfrak b^{-1}a)=V$ (`isHarishChandraExpansion_iff`).
- `arthurSymbol_eq_of_intertwine`: let $\Gamma_\sigma$ be injective, and let
  $g:U\to U$ and $f:\mathrm{Sym}(\mathfrak h)\to\mathrm{Sym}(\mathfrak h)$ be
  linear with $g\circ\Gamma_\sigma=\Gamma_\sigma\circ(1\otimes f)$. If $a$ is an
  expansion of $V$ and $a'$ an expansion of $g(V)$, then
  $\mathrm{symb}(a')=f(\mathrm{symb}(a))$. Indeed
  $\Gamma_\sigma(\mathfrak b^{-1}a')=g(V)=\Gamma_\sigma((1\otimes
  f)\mathfrak b^{-1}a)$, so $\mathfrak b^{-1}a'=(1\otimes f)\mathfrak b^{-1}a$
  by injectivity, and $\Phi\circ(1\otimes f)=f\circ\Phi$.

## The symmetrization on an abelian $\mathfrak h$

The maps `cartanEnveloping H` and `abelianEnveloping H` are definitionally
equal. Both extend the inclusion of $\mathfrak h$ into $\mathfrak g$ to
symmetric algebras and then symmetrize into $U$. Because $\mathfrak h$ is
abelian, its elements commute in $U$. Every term of the normalized
permutation sum for a monomial $h_1\cdots h_n$ therefore gives the same
product. This is `abelianEnveloping_list_prod` in `ArthurCoefficientEnveloping`.

In `central_intertwine` and `characterShift_cartanEnveloping` we rewrite
`cartanEnveloping H` as `abelianEnveloping H` and use three consequences
from that module. The map preserves multiplication (`abelianEnveloping_mul`),
sends each generator $h$ to its image in $U$ (`abelianEnveloping_ι`) and
preserves scalars (`abelianEnveloping_algebraMap`).

## Intertwining $\Gamma_\sigma$

Section `Intertwining`. `twistedCommutatorAlgebra_comm`: a linear map
$g:U\to U$ that commutes with every operator $R_{\sigma X}-L_X$, $X\in\mathfrak
q$, commutes with the operator of every element of $T(\mathfrak q)$, by
induction in the tensor algebra (scalars, generators, products, sums).
`symmetricHarishChandraMap_intertwine`: if moreover $g(\mathrm{sym}(S))=
\mathrm{sym}(f(S))$ for all $S\in\mathrm{Sym}(\mathfrak h)$, then
$g\circ\Gamma_\sigma=\Gamma_\sigma\circ(1\otimes f)$, since
$\Gamma_\sigma(y\otimes S)$ is the operator of $y$ applied to
$\mathrm{sym}(S)$ (`symmetricHarishChandraMap_tmul'`).

## Part 1: central elements

`central_intertwine`: let $c\in\mathfrak h$ be central in $\mathfrak g$,
$t\in\mathbb C$ and $w=c+t\in U$. Then $w$ commutes with every $X\in\mathfrak
g$ in $U$ (as $[X,c]=0$), so left multiplication by $w$ commutes with
$u\mapsto u\,\sigma(X)-X\,u$. By multiplicativity of the symmetrization,
$w\cdot\mathrm{sym}(S)=\mathrm{sym}((c+t)S)$. Hence left multiplication by $w$
on $U$ and by $c+t$ on $\mathrm{Sym}(\mathfrak h)$ intertwine
$\Gamma_\sigma$, and `arthurSymbol_central_mul` is
`arthurSymbol_eq_of_intertwine` with $g=w\,\cdot$ and $f=(c+t)\,\cdot$, using
the injectivity of $\Gamma_\sigma$.

## Part 2: the ideals

`arthurSymbol_sub_mem_centralCharacterIdeal`. Let $e$ be $\Gamma_\sigma$ as a
linear equivalence (`LinearEquiv.ofBijective`). By step 0, the symbol of any
expansion of $V$ is $\Phi(e^{-1}V)$, so the difference of the symbols is
$\Phi(e^{-1}(V_1-V_2))$. It remains to show $\Phi(e^{-1}v)\in I_\mu$ for every
$v$ in the span $J_\mu$ (`envelopingCharacterIdeal`), by
`Submodule.span_induction`. For a generator $v=(c+\mu(c))\,u$,
`central_intertwine` gives $e^{-1}v=(1\otimes(c+\mu(c)))\,e^{-1}u$, so
$\Phi(e^{-1}v)=(c+\mu(c))\,\Phi(e^{-1}u)$, which lies in the ideal $I_\mu$
(`centralCharacterIdeal`) generated by the $c+\mu(c)$. Zero, sums and scalar
multiples are handled by linearity and the closure of $I_\mu$.

## Part 3: characters

Section `Character`.

- `character_eq_zero_of_mem_rootSubmodule`: a Lie algebra homomorphism
  $\kappa:\mathfrak g\to\mathbb C$ vanishes on $\mathfrak q$. For $y$ in the
  weight space of a weight $\chi\ne0$ pick $H$ with $\chi(H)\ne0$; then
  $[H,y]=\chi(H)\,y$ and $\kappa([H,y])=[\kappa H,\kappa y]=0$ in the abelian
  $\mathbb C$, so $\kappa(y)=0$. The kernel of $\kappa$ thus contains every
  weight space of a nonzero weight, hence their sum.
- `characterShift_cartanEnveloping`: with $s=$ `characterShift κ` and
  $t=$ `cartanShift H κ`, $s(\mathrm{sym}(S))=\mathrm{sym}(t(S))$. Both sides
  preserve scalars, sums and products by the symmetrization laws above.
  Thus `SymmetricAlgebra.induction` reduces the identity to generators, where
  both sides give $H+\kappa(H)$ (`characterShift_ι`, `cartanShift_ι`).
- `characterShift_intertwine`: for $X\in\mathfrak q$, also $\sigma X\in
  \mathfrak q$, so $\kappa(X)=\kappa(\sigma X)=0$ and
  $s(u\,\sigma(X)-X\,u)=s(u)\,\sigma(X)-X\,s(u)$; with the previous item,
  `symmetricHarishChandraMap_intertwine` gives $s\circ\Gamma_\sigma=
  \Gamma_\sigma\circ(1\otimes t)$.
- `arthurSymbol_characterShift` is `arthurSymbol_eq_of_intertwine` with $g=s$
  and $f=t$; the hypothesis that $\sigma$ preserves $\mathfrak q$ is the first
  assertion of `HarishChandraMapStatement`.

## Relation to the source

The proof simplifies the argument sketched in the section "Why they hold" of
`Langlands/Stabilization/Local/Archimedean/CentralCharacter.md`. Because
$\mathfrak h$ is abelian, the symmetrization $\mathrm{Sym}(\mathfrak h)\to U$
is the product map. Its multiplicativity gives compatibility with central
multiplication and with $H\mapsto H+\kappa(H)$ without a subset expansion.

MW derive the dependence on the class modulo the ideals from IX.1.8 (2).
Immediately after IX.1.8 (4) on printed p. 1000, they call the compatibility
of the operators with the isomorphisms (3) and (4) formal
("Il est formel de vérifier"). The Lean proof uses Arthur's formula IX.1.6 (1) and the
uniqueness of the expansion given by Harish-Chandra's isomorphism.
