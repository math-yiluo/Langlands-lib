# Existence and continuity of unipotent lifts on covers of the adelic general linear group

The module `Langlands.Covering.GenuineUnipotentLifts` shows that the lifts required by a
`UnipotentLiftFamily` (module `Langlands.Covering.GenuineConstantTerms`) exist and are continuous
for every cover of `GL_r(𝔸_K)` that is a surjective local homeomorphism with central kernel of
finite exponent. Here `K` is a number field (`[NumberField K]`). All declarations are in the
namespace `Langlands.Covering.GenuineAutomorphic`.

## Continuity of homomorphic lifts

`continuous_lift_of_isLocalHomeomorph` is a statement about general groups. Let `E` and `H` be
topological groups and `G` a group with a topology. Let `π : E →* G` be a local homeomorphism
whose kernel lies in the center of `E` and is killed by `e`. Assume that the `e`-th power map
of `H` sends the identity neighbourhood filter onto itself (the Library's
`PowerMapOpenAtOne H e`). Let `j : H →* G` be continuous and `s : H →* E` a homomorphism with
`π (s u) = j u` for all `u`. Then `s` is continuous.

The proof takes a chart `c` of `π` around the identity and the map `t = c.symm ∘ j`, which is
continuous at the identity. For `u` near the identity, `s u` and `t u` have the same image under
`π`, so their `e`-th powers agree (the Library's `Langlands.pow_eq_of_map_eq_of_central_kernel`).
Moreover `t u ^ e = t (u ^ e)`, because both lie in the source of the chart and have the same
image `j (u ^ e)`. Hence `s` and `t` agree at all `e`-th powers of elements near the identity.
By `PowerMapOpenAtOne` these powers fill a neighbourhood of the identity, so `s` agrees with `t`
near the identity and is continuous at the identity. A homomorphism of topological groups that
is continuous at the identity is continuous.

## The unipotent radicals

For `a`, `b` and `0 < n`:

- `adelicBlockUnipotentPowerHomeomorph K a b hn`: the `n`-th power map of
  `AdelicBlockUnipotent K a b` is a homeomorphism. In additive notation it is multiplication by
  `n`, and its inverse is multiplication by the image of `(n : K)⁻¹` in `Adeles K`.
- `powerMapOpenAtOne_adelicBlockUnipotent`: consequently `PowerMapOpenAtOne` holds for this
  group and `n`.

For `h : a + b = r`, the block unipotent homomorphism `adelicBlockUnipotentHom K r h` from
`Langlands.Covering.GenuineConstantTerms` is injective (`adelicBlockUnipotentHom_injective`),
since the matrix `X` is read off from the upper right block. `adelicBlockUnipotentRangeEquiv`
identifies `AdelicBlockUnipotent K a b` with the range of this homomorphism, the unipotent radical
of the standard `(a, b)` block parabolic subgroup of `GL_r(𝔸_K)`. Through this isomorphism the
radical is nilpotent, being commutative (instance `adelicBlockUnipotentRange_isNilpotent`), and
its `n`-th power map is bijective (`adelicBlockUnipotentRange_pow_bijective`).

## The lifts

Let `p : E →* AdelicGL K r` be surjective (`hsurj`), with kernel central (`hcent`) and killed by
`n` (`hker`, with `hn : 0 < n`). `ker_le_center_of_central` restates `hcent` as the inclusion of
the kernel of `p` in the center of `E`.

- `unipotentLift p hsurj hcent hn hker h` is the homomorphism from `AdelicBlockUnipotent K a b`
  to `E` obtained from the Library's `Langlands.KazhdanPatterson.subgroupPowerSplitting`, the
  unique homomorphic lift of a nilpotent subgroup with bijective `n`-th powers. That lift is
  applied to the radical and composed with `adelicBlockUnipotentRangeEquiv`.
- `isUnipotentLift_unipotentLift`: it lifts `blockUnipotent h` through `p`, that is,
  `IsUnipotentLift p h (unipotentLift p hsurj hcent hn hker h)`. By
  `IsUnipotentLift.unique` it is the only such lift.
- `continuous_unipotentLift`: if moreover `E` is a topological group and `p` is a local
  homeomorphism (`hp : IsLocalHomeomorph p`, for the Library's topology on `AdelicGL K r`), the
  lift is continuous. This applies `continuous_lift_of_isLocalHomeomorph` with
  `j = adelicBlockUnipotentHom K r h` and `e = n`.
- `UnipotentLiftFamily.ofLocalHomeomorph s hs hp`: for a homomorphism `s : RationalGL K r →* E`
  with `p (s γ) = AdelicGL.rational K r γ` for all `γ`, these lifts form a
  `UnipotentLiftFamily p s`. It is built by `UnipotentLiftFamily.ofCentralKernel`, which supplies
  the agreement with `s` on rational unipotent matrices.

So, for such covers, the constant terms and cuspidality of
`Langlands.Covering.GenuineConstantTerms` are available with this family. By
`constantTerm_congr` they do not depend on the choice of family.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
  registered source `kazhdan-patterson-1984-metaplectic-forms`, §0.1, printed p. 43
  (PDF p. 10). For the local metaplectic cover, the map `n ↦ s(n)` on the upper unipotent group
  is a homomorphism and a continuous section of the projection, and as such it is unique.
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
- S. Takeda, “Remarks on metaplectic tensor products for covers of GL_r,” Pacific J. Math. 290
  (2017), 199–230, registered source `takeda-2017-remarks-metaplectic-tensor-products`:
  - §2, the global metaplectic cover, printed p. 203 (PDF p. 6): the rational points `GL_r(F)`
    and the unipotent radical `N_B(𝔸)` of the Borel subgroup split in the global cover;
  - proof of Proposition 3.14, printed p. 214 (PDF p. 17): the unipotent radical `N(𝔸)` of a
    parabolic subgroup is viewed in the cover through its splitting.

PDF page numbers count from one. The construction here is derived. Existence comes from the
nilpotent power section in the Library, uniqueness from the divisibility argument of
`Langlands.Covering.GenuineConstantTerms`, and continuity from the local homeomorphism together
with the power-map property of the adelic radical. The power-map comparison is the one used for
splitting germs in `Langlands.Covering.KazhdanPatterson.SplittingGerms`.
