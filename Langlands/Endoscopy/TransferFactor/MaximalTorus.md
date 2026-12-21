# Toral data of Langlands–Shelstad for actual maximal tori

This module applies the lattice-level definitions of
`Langlands.Endoscopy.TransferFactor.Toral` to actual tori and reductive group
schemes over a field $F$. It follows Langlands–Shelstad, *On the definition of
transfer factors* (Math. Ann. 278, 1987), §§1.3, 2.1, 3.3 and 3.6. Throughout,
$K/F$ is a field extension and $\Gamma=$ `K ≃ₐ[F] K`. Subscripts $K$ denote base
change along `algebraBaseMap F K`.

## Characters and points

- `splitCharacters F K T` is the character lattice $X^*(T_K)$ of the base change
  of a commutative group scheme $T$ over $F$. Its $\Gamma$-action is the Library's
  `characterLattice.galoisRepresentation F K T`, the representation used by the
  module `Toral`.
- `pointValues F K T γ`, for an $F$-point $\gamma$ of $T$ (`Lie.AffinePoints T.toGrp F`),
  is the homomorphism $\chi\mapsto\chi(\gamma)\in K^\times$ on $X^*(T_K)$. The
  value is `Lie.characterValue` at the $K$-point `rationalBaseChangePoint F K T γ`.
  Multiplicativity is `IndependentWeightProduct.characterValue_add`.
- `isRationalPoint_pointValues`: $(\sigma\chi)(\gamma)=\sigma(\chi(\gamma))$, so
  `pointValues F K T γ` satisfies `IsRationalPoint`. The proof is the Library's
  `characterValue_galoisRepresentation_rationalBaseChangePoint`.

## Roots

For a homomorphism $i\colon T\to G$ of group schemes over $F$, with $G$ affine:

- `rootSet K i` is the set `roots` of $T_K$ in $G_K$: the nonzero characters
  of $T_K$ with a nonzero weight space on the Lie algebra of $G_K$.
- `rootFinset K i` is the same set as a `Finset` when it is finite, and empty
  otherwise. `mem_rootFinset` identifies it with `rootSet K i` under finiteness.
- `roots_baseChange_finite`: if $G$ is connected reductive and $T_K$ is split,
  `rootSet K i` is finite. The roots lie in the finite weight support of the split
  torus $T_K$ on the Lie algebra (`IsSplitTorus.finite_weightSupport`).
- `neg_mem_roots_baseChange`: if moreover $i$ is a maximal torus, the roots are
  stable under negation. The base change $i_K$ is a maximal torus by
  `maximalTorusBaseChange` (Milne, Theorem 17.82), and $G_K$ is connected reductive
  by `IsConnectedReductive.baseChange_fieldPoint`. Then
  `neg_mem_roots_of_split_maximalTorus` applies.
- `rootFinset_isGaloisRootSet`: for a maximal torus of a connected reductive
  group that splits over $K$, `rootFinset K i` is a Galois root set
  (`IsGaloisRootSet`): stable under $\Gamma$ (`mem_roots_galois_iff`) and under
  negation, and not containing $0$. This is the set $R(G,T)$ with the $\Gamma$-action
  used in LS §2.1 and in the definitions of `a`-data and `χ`-data.

## Roots coming from the endoscopic group

LS §1.3: an admissible embedding $T_H\to T$ of a maximal torus of $H$ into
$G^*$ carries the roots of $T_H$ in $H$ to a subset of the roots of $T$ in $G^*$.
For tori $j\colon T_H\to H$, $i\colon T\to G$ and a homomorphism $f\colon T_H\to T$:

- `rootFinsetFrom K i j f` is the set of roots $\alpha$ of $T_K$ in $G_K$ whose
  pullback $\alpha\circ f_K$ is a root of $T_{H,K}$ in $H_K$. When $f$ is an
  isomorphism this is the image of the roots of $T_H$, the roots "from $H$" of
  LS §3.3.
- `rootFinsetFrom_galois`: this set is stable under $\Gamma$. The pullback along
  $f_K$ commutes with the Galois actions
  (`characterLattice.galoisRepresentation_precompose`).
- `rootFinsetFrom_neg`: it is stable under negation when the two root sets are.
- `pointImage f γH` is the $F$-point $f(\gamma_H)$ of $T$.

The module does not define admissibility. The definitions below take any
homomorphism $f$; LS evaluate them at an admissible embedding.

## The factors for actual tori

- `deltaIIOf K i j f a χ γH` is `deltaII` of LS (3.3) for the roots
  `rootFinset K i`, the roots from $H$ `rootFinsetFrom K i j f`, `a`-data `a`,
  `χ`-data `χ` and the point $\gamma=f(\gamma_H)$:
  $$\Delta_{II}(\gamma_H,\gamma_G)=\prod_\alpha\chi_\alpha\Big(\frac{\alpha(\gamma)-1}{a_\alpha}\Big),$$
  the product over representatives of the $\Gamma$-orbits of roots of $T$ outside $H$.
- `deltaIVOf K v i j f γH` is LS (3.6),
  $$\Delta_{IV}(\gamma_H,\gamma_G)=D_{G^*}(\gamma)\,D_H(\gamma_H)^{-1},\qquad
  D_{G^*}(\gamma)=\Big|\prod_{\alpha\in R(G^*,T)}(\alpha(\gamma)-1)\Big|^{1/2}.$$
  Here $D_H(\gamma_H)$ is computed from the roots of $T_H$ in $H$ at $\gamma_H$
  itself, with `weylDiscriminant` and the absolute value `v` of $F$. LS use the
  normalized absolute value of $F$.
