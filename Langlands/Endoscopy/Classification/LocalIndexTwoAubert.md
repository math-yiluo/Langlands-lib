# The index-two Aubert calculation on the local packet models

This file builds `LocalGroup.AubertModels` (from
[LocalAubertModels](LocalAubertModels.md)) for a local group `L` whose distinguished open
subgroup `L.identity` has index two, and proves `AubertModels.Computes` for every
admissible irreducible class. It is the disconnected counterpart of
[LocalConnectedAubert](LocalConnectedAubert.md), and it follows Atobe–Gan–Ichino–Kaletha–
Mínguez–Shin, *Local intertwining relations and co-tempered A-packets of classical groups*
(arXiv:2410.13504), Appendix B, §§B.4–B.5, with the sign normalization of §4.4. There
\(\tilde G = G\rtimes\langle\theta\rangle\) with `L.X` \(=\tilde G\), `L.identity` \(=G\)
and `ε` \(=\theta\).

The connected inputs (exactness of the induction–Jacquet complex of the restriction to
`L.identity`, the terminal degree, irreducibility and separation of terminal cokernels for
the connected group) are fields of `ExtensionSystem`. This file does not prove them.

## Identity subgroup

- `identity_locallyCompactSpace`: the open subgroup `L.identity` is locally compact.
- `identityHaar L`: the Haar measure `L.haar.comap Subtype.val` on `L.identity`
  (`identityHaar_isHaarMeasure`).
- `restrictIdentity L π`: the restriction of the model of `π` to `L.identity`.

## `ExtensionData L ι`

Standard parabolic data `P, M, U : Finset ι → Subgroup L.identity` (with `P` antitone and
`U` monotone, so that the index `s` of a term is the set of removed simple roots), with
semidirect decompositions, closed unimodular unipotent radicals, an `IndexTwo` structure
`D` (the involution `ε ∉ L.identity`), a `FamilyTwist F` whose automorphism `F.θ` is
conjugation by `ε` and whose permutation `F.a` of `ι` is an involution, and two natural
numbers: `z`, the dimension of the split centre of \(G\), and `zε`, the dimension of its
`ε`-fixed part.

- `epsilon π` is the operator of `ε` on the restriction of `π`; `epsilon_spec` and
  `epsilon_epsilon` show that it intertwines `g` with `ε g ε⁻¹` and squares to the
  identity.
- `extension_eq`: the representation of `L.X` rebuilt from the restriction and `ε` (the
  module [IndexTwoTerminal](../../Representation/Aubert/Twisted/IndexTwoTerminal.md)) is
  the model of `π`.
- `terminalRep π k` is the representation of `L.X` on the terminal cokernel in degree `k`
  of the restriction of `π` (the module
  [Extension](../../Representation/Aubert/Twisted/Extension.md)).
- `isOpen_ker n`: the `n`-th power of the quotient character `D.character` has open
  kernel.

## `ExtensionSystem L ι S`

For each `π : L.Irr`, the fields give a set `support π` with terminal degree
`card ι − |support π|` (the number of simple roots of the cuspidal support Levi subtracted
from the total, as in §B.4); admissibility of every degree of the complex of the
restriction; exactness below the terminal degree and vanishing of the terms above it;
admissibility of the terminal cokernel under `L.identity`; equality of supports when two
terminal cokernels admit a nonzero `L.identity`-map (`degree_eq`); an irreducible
subrepresentation `W π` of the restriction with a nonzero inclusion `j π`; and, for `W π`,
irreducibility of its terminal cokernel (`simple`), the conjugation statement `conj`, and
the separation statements `sep` (equivariant) and `sep'` (twisted by `ε`) of
[IndexTwoSeparation](../../Representation/Aubert/Twisted/IndexTwoSeparation.md).

## The models

- `deg π = card ι − |support π|`, `cokernel π = terminalRep π (deg π)` and `terminal π`,
  the corresponding smooth representation of `L.X`.
- `terminal_irreducible`: irreducibility, by `terminalExtension_isIrreducible`;
  `cokernel_admissible`: admissibility, from admissibility on the open subgroup.
- `sharp π` is `terminal π` twisted by `D.character ^ (z + zε)`. By §4.4 the Aubert dual
  of `π` is `(-1)^(z + m)` times the alternating sum over the `ε`-stable standard
  parabolics, signed by the dimension `zε + (number of F.a-orbits on s)` of the
  `ε`-fixed split centre, where `m = deg π`. On the outer coset this sum equals
  `(-1)^(zε + m)` times the twisted character of the terminal cokernel, so the dual is the
  terminal cokernel twisted by the quotient character exactly when `z + zε` is odd.
- `sharp_irreducible`, `sharp_admissible`.
- `separates`: an isomorphism of terminal models untwists to an `L.X`-isomorphism of the
  terminal cokernels. Its restriction to `L.identity` is a nonzero equivariant map, so the
  degrees agree by `degree_eq`, and `terminalExtension_separation` then gives an
  isomorphism of the models of `π` and `σ` (`separates_aux`).
- `rank π = z + deg π`. Mathematically this is the dimension of the split centre of the
  standard Levi subgroup of the cuspidal support: `z` for the centre of \(G\), plus one
  for each simple root outside `support π`.
- `inner π` is \((-1)^z\sum_{s}(-1)^{|s|}\,\Theta^{G}_{\mathrm{Term}(s)}(f|_G)\): the sum
  over all `s`, with the character of `L.identity` on the term of index `s` evaluated at
  the restriction `innerRestriction` of the test function (`inner_apply`).
- `outer π` is
  \((-1)^{z_\varepsilon}\sum_{F.a(s)=s}(-1)^{\#\text{orbits}(F.a,\,s)}\,
  \mathrm{tr}_{\mathrm{nat}}(s)(g\mapsto f(\varepsilon g))\): the sum over the
  `F.a`-stable `s` of the twisted traces `naturalTrace` of the natural transports,
  evaluated at `outerRestriction` (`outer_apply`).
- `models` collects these into `AubertModels L`.

## `computes`

`(I.models).Computes π` holds for every `π`:

- On tests vanishing off `L.identity`, `terminalExtension_inner` turns the sum into
  `(-1)^m` times the character of `cokernel π`, and `character_twist_of_vanish_off` shows
  that the twist by the quotient character does not change it; the sign is
  `(-1)^(z + m)`.
- On tests vanishing on `L.identity`, `terminalExtension_outer` gives
  `(-1)^(zε + m)` times the character of `cokernel π`, and
  `character_twist_of_vanish_on` multiplies the character of the twist by
  `(-1)^(z + zε)`. As `(-1)^(2z) = 1`, the outer sum is `(-1)^(z + m)` times the
  character of `sharp π`.
