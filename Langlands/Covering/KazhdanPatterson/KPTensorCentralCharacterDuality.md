# Central compatibility under smooth duality and real twists

The Library's compatibility condition `CentralCharacterCompatible` asks
that elements of the ambient centre lying in the determinant-power
subgroup of the covered Levi act on the block tensor through a prescribed
character. This module shows that the condition is unchanged when the
blocks are replaced by their smooth duals and the character by its
inverse. It is also unchanged under real determinant twists of the blocks
whose size-weighted exponents sum to zero.

## Setting

The general results take the inputs of the module
`GenuineMetaplecticTensorProduct`. Here \(F\) is a nonarchimedean local
field and \(A\) a commutative group. `B : BlockShape r` has block sizes
\(r_i\), and `e : ℕ` comes with `he : (e : F) ≠ 0` and
`hexp : ∀ a : A, a ^ e = 1`. The cocycle `σ` on \(\mathrm{GL}_r(F)\) has an
open local splitting `D`, and `ε` is a faithful character of \(A\). The
block cocycles are `κ i`, with `H` and `c`, and the twisted block covers
`twistedBlockCocycle B κ H c i` have open local splittings `Dᵢ i`. `m`
compares cocycles on the Levi, and `hB : 0 < B.length`.

Write \(Z\) for `coveredLeviAmbientCenter B σ`, the ambient centre as a
subgroup of the covered Levi `leviPreimage B σ`, and \(N\) for
`coveredLeviPowerSubgroup B e σ`. For a family `π` of genuine smooth block
representations, `coveredLeviBlockPowerTensor … π` is the tensor of their
restrictions to the determinant-power preimages, a representation of
\(N\). For a character \(\omega\) of the centre of the ambient cover,
`coveredLeviCenterCharacter B σ ω` is the corresponding character of
\(Z\). For a subgroup \(N\), a character \(\omega\) of \(Z\) and a
representation \(\rho\) of \(N\), `CentralCharacterCompatible Z N ω ρ` says
that \(\rho(z)v=\omega(z)v\) for every \(z\in Z\cap N\) and every vector
\(v\).

## Results

- `CentralCharacterCompatible.of_equiv`: the condition transfers along an
  equivalence of representations of \(N\).
- `coveredLeviBlockPowerTensor_contragredient_compatible_iff`: suppose every
  `π i` is admissible. Then the tensor of the smooth duals
  (`kpBlockContragredient B ε κ H c Dᵢ π`, genuine for
  \(\varepsilon^{-1}\)) is compatible with \(\omega^{-1}\) if and only if
  the tensor of the `π i` is compatible with \(\omega\).
- `coveredLeviBlockPowerTensor_realPowerTwist_compatible_iff`: let
  \(a_i\) be real numbers with \(\sum_i r_i a_i=0\). The tensor of the
  twists `kpBlockRealPowerTwist B ε κ H c Dᵢ π a`, in which the \(i\)-th
  block is multiplied by \(|\det|^{a_i}\), is compatible with \(\omega\) if
  and only if the tensor of the `π i` is.

## Proof

**Equivalence.** Every vector is the image of a vector of the source, and
the equivalence intertwines the actions and is linear.

**Duality.** For admissible blocks, the Library isomorphism
`coveredLeviBlockPowerTensorContragredientIso` identifies the tensor of the
duals with the smooth dual of the tensor. It remains to compare a smooth
representation \(\rho\) of \(N\) with its smooth dual. The group \(N\) is a
closed subgroup (`coveredLeviPowerOpenSubgroup` is open, hence closed) of
a locally compact, totally disconnected group, so it has a cofinal family of
compact open subgroups. If \(z\) acts on \(\rho\) by \(\omega(z)\), then on the
dual it acts by \(\ell\mapsto\ell\circ\rho(z^{-1})=\omega(z)^{-1}\ell\).
Conversely, suppose the dual is compatible with \(\omega^{-1}\) and
\(\rho(z)v\ne\omega(z)v\). By
`exists_smoothDual_apply_ne_zero_of_compact_cofinal` a smooth functional
\(\ell\) separates \(\rho(z)v-\omega(z)v\) from \(0\). Evaluating the
compatibility of \(\ell\) at \(z^{-1}\) on \(v\) gives a contradiction.

**Real twists.** As in the module `KPFiniteTwistTensor`, write an element of
\(N\) as the image of a tuple \(y\) of block elements under the surjective
presentation `localAmbientPowerPresentation`. By
`coveredLeviPowerTensor_projection` and multilinearity of the tensor
product, it acts on the tensor of the twisted blocks by the product of
the scalars \(|\det y_i|^{a_i}\) times its action on the original tensor.
That product is `coveredLeviBlockRealPowerCharacter B σ a`. On the ambient
centre, which consists of lifts of scalar matrices \(\lambda I_r\), it equals
\(|\lambda|^{\sum_i r_i a_i}=1\)
(`coveredLeviBlockRealPowerCharacter_eq_one_onCenter_of_weighted_sum_zero`).
So both tensors have the same action of \(Z\cap N\).

## Source

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean
local field*, Represent. Theory 27 (2023), 1041–1087,
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659), registered as
`kaplan-lapid-zou-2023-classification` (SHA-256
`5441db142174fa200d1f75497283923a5f3121b9f900e537d18e4867d760c9d6`).
Remark 4.8 and (4.7), p. 1065 (PDF p. 25), define a compatible character
\(\omega\) of \(Z(G_r)\) by its restriction to \(Z_{r,\mathrm{sml}}\).
Corollary 4.7 on the same page says that the equivalence \(T^{\omega}_{\gamma,\beta,\omega_\beta}\)
respects the contragredient. On p. 1066 (PDF p. 26) they note that the
tensor product commutes with the contragredient in the admissible case.
The two equivalences of this module are the compatibility statements
behind those remarks: duals at inverse characters, and invariance under
the real twists \(\nu^{a_i}\) on the blocks that are trivial on the centre.
They are derived here and are not stated separately in the paper.
