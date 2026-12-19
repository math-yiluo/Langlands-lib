# Proof that the Levi Lie algebra normalizes the opposite unipotent Lie algebras

The module `Langlands.Endoscopy.Weighted.LeviBracketProof` proves
`LeviBracketStatement` from [the statement page](LeviBracket.md) as the theorem
`Langlands.Endoscopy.Weighted.leviBracket : LeviBracketStatement.{u}`. The only
axioms used are `propext`, `Classical.choice` and `Quot.sound`.

Let \(G\) be connected reductive over a field \(F\), \(\nu\) a cocharacter and
\(\mu = \nu^{-1}\) the opposite cocharacter `Dynamic.oppositeCocharacter ν`.
The proof follows the weight-space route of the statement page:
\(\operatorname{Lie} Z_G(\nu)\) is the weight space \(\mathfrak g_0\) of
\(\mathrm{Ad}\circ\nu\), \(\operatorname{Lie} U_G(\nu)\) is
\(\bigoplus_{n>0}\mathfrak g_n\), and the bracket adds weights. Of the hypothesis
that \(G\) is connected reductive, only smoothness is used, to make \(G\)
locally of finite type.

## Tangent vectors of subgroup functors

For a subgroup functor \(H\) of \(G\), `SubgroupFunctor.lie H F` is the
\(F\)-submodule of \(\mathfrak g = \)`Additive (lieKernel G F)` of the
dual-number points of \(G\) that lie in \(H\) over \(F[\varepsilon]\).
When a closed subgroup scheme \(i\colon H' \to G\) represents \(H\), the
Library's `SubgroupFunctor.lie_eq_range` identifies this submodule with the
range of the differential `Lie.targetMapLinear i F`. The proof applies it to
the chosen representatives `Dynamic.Affine.centralizerHom ν`,
`Dynamic.Affine.unipotentHom ν` and `Dynamic.Affine.unipotentHom μ` of the
dynamic subgroup functors `Dynamic.centralizer ν`, `Dynamic.unipotent ν` and
`Dynamic.unipotent μ` (`Dynamic.Affine.isRepresentedBy_centralizerHom`,
`Dynamic.Affine.isRepresentedBy_unipotentHom`). So:

- \(e\,z\), the image of \(z\) under `Lie.targetMapLieHom (centralizerHom ν) F`,
  lies in `(Dynamic.centralizer ν).lie F`, being in the range of the same map;
- the two ranges \(\mathfrak u\) and \(\bar{\mathfrak u}\) of the statement are
  rewritten as `(Dynamic.unipotent ν).lie F` and
  `(Dynamic.unipotent μ).lie F`.

## The bracket lemma

`LeviBracketProof.lie_mem_unipotent_lie` states: for an affine group \(G\)
locally of finite type over a field \(k\), a cocharacter \(\chi\) and
\(x, y \in \operatorname{Lie}(G)(k)\) with \(x\) a tangent vector of
`Dynamic.centralizer χ` and \(y\) a tangent vector of `Dynamic.unipotent χ`,
the bracket \([x, y]\) is a tangent vector of `Dynamic.unipotent χ`.

Write \(\mathfrak g_n\) for `weightSpace χ (Gm.powerHom _ n)`. The Library's
`dynamicLie` (the proof of `DynamicLieStatement`, Conrad–Gabber–Prasad,
*Pseudo-reductive groups*, 2nd ed., Proposition 2.1.8(1)) gives
\(x \in \mathfrak g_0\) and \(y \in \bigoplus_{n \ge 0} \mathfrak g_{n+1}\)
(as `⨆ n : ℕ, weightSpace χ (Gm.powerHom _ (n + 1))`), and reduces the claim to
\([x, y] \in \bigoplus_{n \ge 0} \mathfrak g_{n+1}\). The proof is by
`Submodule.iSup_induction` on \(y\), with motive
\(y \mapsto [x, y] \in \bigoplus_{n\ge0}\mathfrak g_{n+1}\):

- for \(y \in \mathfrak g_{n+1}\), the Library's `Lie.lie_mem_weightSpace_add`
  gives \([x, y] \in \mathfrak g_{0 + (n+1)}\); since `Gm.powerHom _` is
  additive, `Gm.powerHom _ 0 + Gm.powerHom _ (n + 1) = Gm.powerHom _ (n + 1)`;
- for \(y = 0\) and for sums, `lie_zero` and `lie_add`.

The brackets are those of the scoped instances of
`Langlands.GroupScheme.Lie.FieldLie`, which are also the brackets of
`RationalLie.Space G` in the statement.

## Assembly

`leviBracket` introduces the data of the statement, obtains `Smooth G.X.hom`
from `IsConnectedReductive.smooth` (so that `LocallyOfFiniteType G.X.hom` is
found by instance search) and substitutes \(\mu =\) `oppositeCocharacter ν`.

- For \(\mathfrak u\): after the rewriting of the first section and
  `LieAlgebra.ad_apply`, this is `lie_mem_unipotent_lie ν`.
- For \(\bar{\mathfrak u}\): `oppositeCocharacter ν` is by definition
  `CommGroupScheme.groupHom (Gm.powerHom _ (-1)) ≫ ν`, so the Library's
  `Dynamic.centralizer_le_precomp` gives
  `Dynamic.centralizer ν ≤ Dynamic.centralizer (oppositeCocharacter ν)`, and
  `SubgroupFunctor.lie_mono` makes \(e\,z\) a tangent vector of the latter.
  Then `lie_mem_unipotent_lie (oppositeCocharacter ν)` applies.

## Relation to the literature

Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.4, p. 146, uses without comment that \(\mathrm{ad}\,Z\) preserves
\(\mathfrak u\) and \(\bar{\mathfrak u}\) for \(Z\) in the Levi Lie algebra.
The proof here is the weight argument given on the statement page; the other
route mentioned there, differentiating the conjugation action of \(Z_G(\nu)\)
on \(U_G(\nu)\) and \(U_G(\mu)\), is not used.
