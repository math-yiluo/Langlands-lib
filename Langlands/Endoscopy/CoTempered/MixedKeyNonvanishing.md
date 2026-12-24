# Nonvanishing of the packet sums at the positive keys

The module `Langlands.Endoscopy.CoTempered.MixedKeyNonvanishing` states
`PacketNonvanishingStatement`: the packet sum of ECR1 is not identically zero. From this
statement it derives the hypothesis `MixedFactorSign.Nonvanishing` at the positive keys
of the ambient comparison. The module states the statement and does not prove it. The
other declarations are proved from it and from results in the Library.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3 (cited as AGIKMS). In the
scalar part of Lemma 4.4.4 (1) (module `MixedFactorSign`, `MixedFactorSign.beta_eq`), the
sign of a factor comparison is read off from one principal matching pair `(f, t)` with
nonzero packet sum. This is the hypothesis `MixedFactorSign.Nonvanishing D b`. §7.6
case (c) applies Lemma 4.4.4 to the pair of ambient parameters, and the factor inputs of
`MixedBranch.Factors` need this hypothesis at the positive keys of `x` at the labels
`move 0` and `move s₁`.

Mathematically, the packet sum at `s_ψ` is `Σ_π ⟨s_ψ, π⟩ Θ_π` over the packet. It is a
nonzero distribution on the identity component `G°` for the following reasons:

- the characters `Θ_π` are linearly independent;
- every coefficient is a value of a character, so it is not zero;
- the packet has multiplicity one.

For the even orthogonal group, a test on `G` is the sum of its restrictions to `G°` and
to the other component. Twisting by the determinant multiplies the characters on the
other component by `-1`. It keeps the coefficients, because the determinant of `s_ψ` is
trivial (`ECR.Parameter.det_sArthur`). So a combination that vanishes on `G°` also
vanishes on the other component, and then on all of `G`.

## The statement

`PacketNonvanishingStatement`: let `S : ECR.Spectrum C` be a spectrum, `P` a parameter
and `L : S.PacketAt P` a packet with the following properties:

- the characters `S.theta P.group` are linearly independent;
- `L.MultiplicityFree`: the label map is injective;
- `L.Occ` is nonempty;
- if `C.kind P.group = .evenO`, then `S.ComponentTests P.group` holds and some
  determinant twist `d : S.DetTwist P.group` has a packet action `d.PacketAction L`.

Then some test `f : S.ConnectedTest P.group`, supported on the identity component, has
`S.connectedValue P L f ≠ 0`.

## Derived results

Throughout, `D : PacketTable.Transfers B` is a family of transfers for a packet table `B`.

- `MixedKeyNonvanishing.nonempty_occ`: if the pairing of the packet at `x` is a bijection
  onto the characters (`B.PairingBijection x`), the packet has an occurrence. The
  occurrence is the one whose pairing is the trivial character.
- `MixedKeyNonvanishing.nonvanishing_of_onto`: suppose every connected test at `b` has a
  principal matching partner and some connected test has nonzero packet sum. Then
  `MixedFactorSign.Nonvanishing D b`.
- `MixedKeyNonvanishing.onto_of_keyChange`: assume `TransportMatchingStatement` and let
  `X : KeyChange D H a b β`. Suppose every connected test at `b` is equal (`HEq`) to a
  connected test at `a` with a principal matching partner. Then every connected test at
  `b` has a principal matching partner (by `MixedComparisonKeys.KeyChange.key`).
- `MixedKeyNonvanishing.onto_pos`: the hypothesis `matching` of
  `MixedAmbientComparisonStatement` at the labels `s` of `y` and `s'` of `x` gives the
  hypothesis of `onto_of_keyChange` for the positive keys `(D.choice y s).pos.key` and
  `(D.choice x s').pos.key`.
- `MixedKeyNonvanishing.nonvanishing_pos`: assume `PacketNonvanishingStatement` and
  `TransportMatchingStatement`. Then the following give
  `MixedFactorSign.Nonvanishing D (D.choice x s').pos.key`:
  - a key change from `(D.choice y s).pos.key` to `(D.choice x s').pos.key`;
  - the hypotheses `hp` and `matching` at `s`;
  - multiplicity one and an occurrence at the positive key of `x`;
  - `B.HasDetAction` at that key.

  Character independence comes from `localIndependence` and the restriction of tests from
  `PacketTable.splitComponentTests`; both hold at every key.

For the ambient comparison of case (c), `nonvanishing_pos` with `s := 0`, `s' := move 0`
gives the input `nonvanishing` of `MixedBranchRows.AmbientInputs`. With
`s := s₁ = move.symm (p.component p.flipAll)` and `s' := move s₁` it gives the input
`nonvanishing'`. In both cases the key change is `keys s`, of sign `(rows s).β`.

## Lean notes

`PacketNonvanishingStatement` has the universe parameters `u v w i g r o` of the
catalog, the spectrum, the parameter and the packet. At a packet table
`B : PacketTable.{t,v,k,i,g,r,o} K` it is used as
`PacketNonvanishingStatement.{t,v,k,i,g,max g (r+1),o}`, because the irreducible classes
of `B.S` live in `max g (r+1)`.
