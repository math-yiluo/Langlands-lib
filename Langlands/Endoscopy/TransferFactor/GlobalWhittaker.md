# Quasi-split Whittaker normalization over a number field

`Langlands.Endoscopy.TransferFactor.Global.IsWhittakerFamily` describes
the normalized local factors at a fixed rational endoscopic element, on
the strongly regular adelic image locus. It uses the standard, untwisted
Langlands–Shelstad convention of `TransferFactor.Whittaker`.

## Splittings and additive character

For $G$ quasi-split we use $G$ itself as the quasi-split form.
`WhittakerData` requires trivial covering cochain and the usual diagonal
extension on rational points. It includes rational splittings for the
pinnings in `TransferData`, a rational splitting on the simply connected
cover, and a continuous nontrivial unitary additive character $\psi$ of
$\mathbb A_F$ trivial on $F$. The character type comes from
`HarmonicAnalysis.Basic`. The splitting and $\psi$ specify the Whittaker
normalization as in Kottwitz–Shelstad, *Foundations of twisted endoscopy*,
§5.3, pp. 62–65. `usesSplitting` requires that the first term come from
the global splitting on the cover, by localization of its splitting class.

For the tori in the two splittings put
$$V=(X^*(T_G)\otimes\mathbb C)-(X^*(T_H)\otimes\mathbb C).$$
The local Langlands root number of this virtual representation is the
quotient of the two root numbers. This is `WhittakerData.epsilon`, in
numerator order $G,H$. In line with the local module, the root numbers
are inputs. `TorusRootNumbers` indexes them by the torus, the global
additive character and the place. `HasArtinProduct` states the arithmetic
input separately for each complexified torus character lattice, which is
defined over $\mathbb Q$. For the given global character the root numbers
are one almost everywhere and their product is one. This uses the root
number normalization with self-dual measures. The application to $V$ is
the epsilon calculation in Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §4.4, proof of
Proposition 4.4.1, PDF p. 66. No construction or characterization of the
individual Artin root numbers is asserted here.

## Local comparison

Use $A_v=\Delta_I\Delta_{II}\Delta_2\Delta_{IV}$ from `GlobalProduct`
and let $z_v$ be the local pairing for the single-torus class. Then
$$\Delta_\lambda^{(v)}=\epsilon_L(V_v,\psi_v)\, A_v/z_v.$$
Indeed `IsDeltaIIIOneValue` in `TransferFactor.Invariant` uses the
inverse pairing for $\Delta_{III_1}$. The scalar is $\epsilon_L$ itself
(Kottwitz–Shelstad, §5.3, p. 65, and the sign discussion in *On splitting
invariants and sign conventions in endoscopic transfer*, §5.5, p. 15).
This is the standard `IsWhittakerNormalized` convention. The variants
$\Delta_D$ and $\Delta'$ have separate local predicates.

At finite places `IsFiniteWhittaker` uses the localization of the global
endoscopic datum and the actual point of the base-changed group.
`HasWhittakerPieces` requires a single admissible choice for the two
pieces and a normalized local function at the given arguments.
`whittaker_of_pieces` and `finite_whittaker_eq` give the displayed equality
by rearranging `deltaZero`. At infinity the equality is imposed directly,
with the archimedean convention of `GlobalProduct` and `TorusLocalization`.

The comparison hypotheses are on values. `IsAssembled` and `PairsAt` link
the single-torus class to the local pairings, and the rational part is
computed from `PairData`. These conditions express the needed agreements
without asserting a construction of compatible local splittings, admissible
choices or Artin factors from global ones.
