# Weyl twists of characters of the centre of the covered torus

Module `Langlands.Covering.KazhdanPatterson.TorusWeylTwist`, namespace
`Langlands.KazhdanPatterson`.

Let \(\widetilde G\) be a central extension of
\(G=\mathrm{GL}_r(F)\) and \(\widetilde H\) the preimage of the diagonal
torus. Permutation matrices normalize the diagonal torus, so a lift of
a permutation matrix acts on \(\widetilde H\) by conjugation. This
module defines that action and the resulting twist
\(\omega\mapsto{}^w\omega\) of characters of the centre of
\(\widetilde H\). It also defines the regularity of such characters in
the sense of Kazhdan and Patterson, *Metaplectic forms*, §I.1, printed
p. 59 (PDF p. 26), and §I.2, printed p. 61 (PDF p. 28). Besides the
definitions, it proves that the lifts normalize \(\widetilde H\), that
the action and the twist do not depend on the chosen lift, and that
the trivial permutation acts trivially. When the cover is a
topological group, it also proves that the twist is the Library's
central character of a normalizer conjugate.

## Parameters

The module's parameters, in the names of the Lean binders, are:

- `F : Type*` with `[Field F]`: any field; no topology on `F` is
  used, and only the comparison lemma
  `kpWeylTwist_eq_normalizerConjugateCentralCharacter` takes a
  topology on the cover;
- `A : Type*` with `[CommGroup A]`: a commutative coefficient group;
- `r : ℕ` and `σ : CentralTwoCocycle (GeneralLinear r F) A`: a central
  normalized two-cocycle on \(\mathrm{GL}_r(F)\) with values in \(A\),
  for the trivial action (the local instance
  `trivialCoefficientAction`). It defines the cover
  \(\widetilde G=\)`σ.Extension`, with projection
  `NormalizedTwoCocycle.Extension.projection σ` onto
  \(\mathrm{GL}_r(F)\).

The covered torus \(\widetilde H\) is
`leviPreimage (BlockShape.singletons r) σ` (module
`Langlands.Covering.KazhdanPatterson.LeviCoverComparison`): the full
preimage under the projection of the standard Levi subgroup of shape
\((1,\dots,1)\), the diagonal torus. For a permutation
`w : Equiv.Perm (Fin r)`, `GeneralLinear.permutation r F w` (module
`Langlands.Group.GL.Maps`) is the permutation matrix \(P_w\) sending
the standard basis vector \(e_j\) to \(e_{w(j)}\). The map
\(w\mapsto P_w\) is a group homomorphism. Every declaration below
concerning a Weyl element takes a lift `g : σ.Extension` together with
a proof `hg : projection σ g = GeneralLinear.permutation r F w`.

## Conjugation by lifts of permutation matrices

- `conj_mem_leviPreimage_singletons σ hg hx`: if `x` lies in
  \(\widetilde H\), so does `g * x * g⁻¹`. The projection of `x` is a
  diagonal matrix \(\operatorname{diag}(t_1,\dots,t_r)\). By the
  Library's `GeneralLinear.BlockShape.permutation_conj_singletons_blockScalar`
  (module `Langlands.Group.GL.DiagonalLevi`),
  \(P_w\operatorname{diag}(t)P_w^{-1}=
  \operatorname{diag}(t_{w^{-1}(1)},\dots,t_{w^{-1}(r)})\), and this
  is the projection of `g * x * g⁻¹`.
- `conj_inv_mem_leviPreimage_singletons σ hg hx`: if `x` lies in
  \(\widetilde H\), so does `g⁻¹ * x * g`. This is the previous lemma
  for `g⁻¹`, which lifts \(P_w^{-1}=P_{w^{-1}}\)
  (`GeneralLinear.permutation_inv`).
- `mem_normalizer_leviPreimage_singletons σ hg`: `g` lies in
  `Subgroup.normalizer` of \(\widetilde H\), in Mathlib's form
  `x ∈ H ↔ g⁻¹ * x * g ∈ H` for all `x`
  (`Subgroup.mem_normalizer_iff''`). The forward direction is the
  previous lemma. For the converse, the first lemma applied to
  \(g^{-1}xg\) gives \(x\in\widetilde H\).
- `torusPermutationConj σ hg : leviPreimage (singletons r) σ ≃*
  leviPreimage (singletons r) σ`: the automorphism
  \(x\mapsto g^{-1}xg\) of \(\widetilde H\), with inverse
  \(x\mapsto gxg^{-1}\). The simp lemma
  `torusPermutationConj_apply_coe` gives its value in the cover.
- `torusPermutationConj_eq σ hg hg'`: two lifts `g`, `g'` of the same
  permutation matrix define the same automorphism. The element
  \(k=g^{-1}g'\) projects to the identity, so it is central by the
  Library's `CentralTwoCocycle.ker_projection_le_center` (module
  `Langlands.Covering.KazhdanPatterson.SteinbergPushout`). Hence
  \(g'^{-1}xg'=k^{-1}(g^{-1}xg)k=g^{-1}xg\).

## The Weyl twist and regularity

The characters twisted here are group homomorphisms
`ω : Subgroup.center (leviPreimage (singletons r) σ) →* ℂˣ` from the
centre \(Z(\widetilde H)\) of the covered torus. No continuity is
required.

- `kpWeylTwist σ hg ω`: the character \({}^w\omega\) of
  \(Z(\widetilde H)\) given by
  \({}^w\omega(z)=\omega(g^{-1}zg)\). In Lean it is the composite of
  `ω` with `Subgroup.centerCongr (torusPermutationConj σ hg)`, the
  restriction of the automorphism to the centre (Mathlib's
  `Subgroup.centerCongr`: an isomorphism of groups maps centre onto
  centre). `kpWeylTwist_apply` unfolds the definition.
- `kpWeylTwist_eq σ hg hg' ω`: the twist depends only on `w`, not on
  the lift, by `torusPermutationConj_eq`.
- `kpWeylTwist_one σ hg ω`: for the trivial permutation the twist is
  `ω`. By `kpWeylTwist_eq` one may take the lift \(g=1\), for which
  the conjugation is the identity.
- `kpWeylTwist_eq_normalizerConjugateCentralCharacter σ hg ω`: if
  `σ.Extension` carries a topology making it a topological group
  (`[TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]`,
  for instance `D.topology` for a local splitting `D`), then
  `kpWeylTwist σ hg ω` equals
  `Aubert.General.normalizerConjugateCentralCharacter ⟨g, _⟩ ω`, with
  the normalizer membership given by
  `mem_normalizer_leviPreimage_singletons`. That Library definition
  (module `Langlands.Representation.Aubert.General.NormalizerRegularity`)
  composes a character of the centre of a subgroup \(M\) with the
  conjugation \(x\mapsto g^{-1}xg\) by an element \(g\) of the
  normalizer of \(M\), as a topological isomorphism. Both sides are
  the same map, and the proof is `rfl`. `kpWeylTwist` is kept as a
  separate definition because it needs no topology on the cover.
- `IsKPRegular σ ω`: for every permutation `w ≠ 1` and every lift `g`
  of its permutation matrix, `kpWeylTwist σ hg ω ≠ ω`.

If \(z\in Z(\widetilde H)\) lies over
\(\operatorname{diag}(t_1,\dots,t_r)\), then \(g^{-1}zg\) lies over
\(P_w^{-1}\operatorname{diag}(t)P_w=
\operatorname{diag}(t_{w(1)},\dots,t_{w(r)})\).

## Relation to Kazhdan and Patterson

Kazhdan and Patterson, §I.1, printed p. 57 (PDF p. 24), note that
\(\widetilde H_n\widetilde Z\) is the centre of \(\widetilde H\) for
their covers. On printed p. 59 (PDF p. 26) they define, for a
quasicharacter \(\omega\) of \(\widetilde H_n\widetilde Z\) and
\(w\in W\), the quasicharacter \({}^w\omega\) by
\(({}^w\omega)(h)=\omega(h^w)\). On the same page they name the
element \(w_0=(\delta_{i,r+1-j})\) of \(W\), so the elements of
their \(W\) are permutation matrices. `kpWeylTwist` is this
definition, with \(Z(\widetilde H)\) in place of
\(\widetilde H_n\widetilde Z\). It reads \(h^w\) as \(w^{-1}hw\),
computed with a lift of \(w\) to the cover. This reading agrees with
their Proposition I.2.1, printed p. 61 (PDF p. 28). There
\({}^w\omega'\) is a quasicharacter of
\(w\widetilde H_*w^{-1}\) for a quasicharacter \(\omega'\) of
\(\widetilde H_*\), which requires \(h^w\in\widetilde H_*\) for
\(h\in w\widetilde H_*w^{-1}\). The other reading,
\(h^w=whw^{-1}\), would replace each \({}^w\omega\) by
\({}^{w^{-1}}\omega\). The conditions in which the twist is used,
regularity and the existence of some \(w\) with
\({}^w\omega_1=\omega_2\), quantify over all of \(W\), so they are the
same under either reading.

On printed p. 61 (PDF p. 28) Kazhdan and Patterson call \(\omega\)
regular if \({}^w\omega\ne\omega\) for all \(w\in W\), \(w\ne1\).
`IsKPRegular` is this condition. It quantifies over all lifts, but by
`kpWeylTwist_eq` the condition does not depend on the lift.

Kazhdan and Patterson work with their covers of
\(\mathrm{GL}_r(F)\) by \(\mu_n(F)\) over a local field. The module
takes any field, any commutative coefficient group and any central
cocycle, because the definitions use only that the kernel of the
projection is central. Conjugation of \(\widetilde H\) by a lift of a
permutation matrix is then well defined.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), 35–142, §I.1, printed pp. 57 and 59 (PDF pp. 24
and 26), and §I.2, printed p. 61 (PDF p. 28).
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
