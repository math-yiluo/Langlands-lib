# Coset sums of subgroup-equivariant endomorphisms on invariant tensors

The module `Langlands.Cohomology.Tate.CosetBlocks` (namespace `Langlands.Tate`) relates coset
sums of endomorphisms to the coset norm `cosetNorm`, which computes corestriction in degree zero
of Tate cohomology (`corestrictionZero_zeroClass`).

Let $G$ be a finite group, $H$ a subgroup, $M$ and $X$ representations of $G$ and
$Q\colon M\to M$ a linear map. For `cosetConj_tensor` Lean uses `Fintype`
instances for $G$, $H$ and $G/H$.

- `cosetConj M H Q` is $\sum_{r\in G/H} r\circ Q\circ r^{-1}$, with Lean's chosen coset
  representatives `Quotient.out` (`cosetConj_apply`).
- `tensorLeftMap Q` is $Q\otimes 1$ on the underlying module of $M\otimes X$;
  `tensorLeftMap_conj` computes it for a conjugate $g\circ Q\circ g^{-1}$ and
  `tensorLeftMap_comm` shows that it commutes with $g$ when $Q$ does.
- `tensorInvariant Q hQ t`: if $Q$ commutes with $H$ and $t$ is a $G$-invariant of $M\otimes X$,
  then $(Q\otimes1)(t)$ is an $H$-invariant.
- **`cosetConj_tensor`**: for such $Q$ and $t$,
  $$(\mathrm{cosetConj}(Q)\otimes1)(t)=\mathrm{cosetNorm}_H\bigl((Q\otimes 1)(t)\bigr),$$
  since $(rQr^{-1}\otimes1)(t)=r\cdot(Q\otimes1)(t)$ for invariant $t$.

For a homomorphism $\varphi\colon H'\to G$ with image of finite index, a
representation $A$ of $H'$ and a representation $B$ of $G$, Mathlib's adjunction gives
`Rep.resCoindToHom φ B A π : B → Coind_φ A` for $\pi\colon \operatorname{Res}_\varphi B\to A$,
and the Library's `Shapiro.coindSum φ ι : Coind_φ A → B` is the coset sum of
$\iota\colon A\to \operatorname{Res}_\varphi B$.

- `coindSum_comp_hom`: the composite $\mathrm{coindSum}(\iota)\circ
  \mathrm{resCoindToHom}(\pi)$ is `cosetConj B φ.range (ι ∘ π)`.
- `localComposite_comm`: $\iota\circ\pi$ commutes with the elements of $\varphi(H')$.

For finite $G$, the block part
$(\mathrm{coindSum}(\iota)\circ\mathrm{resCoindToHom}(\pi))\otimes 1$ of
an invariant tensor is a coset norm from $\varphi(H')$, so its Tate class lies in the image of
corestriction.

## Mathematical origin

In degree zero, corestriction from a subgroup of a finite group is induced by the relative norm
$\sum_{r\in G/H} r$ on invariants (the Library's `cosetNorm` and
`corestrictionZero_zeroClass`). The identities of this module express block parts of invariant
tensors in that form. They are internal computations with explicit coset representatives.
