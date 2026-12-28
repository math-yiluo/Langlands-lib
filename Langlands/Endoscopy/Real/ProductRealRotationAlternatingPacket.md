# The paired family at the alternating origin

Fix a Cartan frame, an orthogonal section of degree $2(m+1)$, a real chart $e$ with signs $z$, a measure on `R.zeroGroup` and orthogonal blocks indexed by a finite ordinal. `Frame.alternatingPacket` is a `PairedPacket` over the special occurrence quotient $\Omega$ of these blocks. Its occurrences are the oriented discrete series classes. Each label is the chosen representative of the class. Its character is `alternatingPairing`, computed from support with alternating reference signs. The definition uses existence of an ordered presentation and bijectivity of `supportSigns`. In particular it takes no chosen chamber presentation or choice of a class as origin.

Use `IsConnectedRealPoints`, a compact Cartan with preconnected subgroup, a positive system, independent frame forms, a Haar measure on `R.zeroGroup`, discrete matching data with oriented exponent, a rotation model and a complex chart $E$ over $e$. These hypotheses supply the two existence and bijection properties by `OrderedPresentation.nonempty` and `supportSigns_bijective`.

For a presentation $S$ in chamber order, `alternatingPairing_label` follows from `OrderedPresentation.label_eq` and `spectralSigns_eq_supportSigns`. It identifies each row with the label of the spectral assignment transported by `RotationSigns.changeBase` to the alternating origin. This gives equality with `rotationPacket` at the transported indexing, including the finite type structure by subsingleton elimination.

The representatives are discrete series modulo the split component with trivial split character. Their regular characters are `classCharacter`. Quotient equality agrees with equivalence of representatives, giving multiplicity one. Injectivity of the support assignment, change of origin and component label prove injectivity of the pairing. `supportPairingAt_unique` supplies a unique trivial row. If $m>0$, the smallest weight vanishes and the square root satisfies the specified conjugation rule, this row consists exactly of the class passing `InRotationCone` by `alternatingPairing_one_iff`.

## Determinant comparison

Fix any alternating chart $J$ stably related to $E$, as supplied by `stable_alternating_chart`. For a strong rotation, an invariant `hb` based at $J$, a compatible lift $t$ in the model chart and $i\in\Omega$, `alternatingPacket_quotientSum` gives

$$
  \sum_X p_X(i)\Theta_X(t)=q\,D(i).
$$

Here $p_X$ is the pairing, $q$ is `identityComponentCartanNumeratorSign P P hc` and $D(i)$ is `hb.quotientSum S B i`. Rebase a marking for $J$ to one for $E$. In the marked alternant the change of origin preserves the assigned signs and commutes with reordering by definition. Hence `quotientSum_marked` and `weightedCharacter_of_rotationLift` give the formula.

`alternatingPacket_iff` states that these identities at all strong rotations, invariants and compatible lifts characterize the entire coefficient array among arbitrary complex arrays. At each strong Cartan point take its own rotation, rebase the trivial invariant to $J$ and use `weightedCharacter_strong_iff` for each column. Finally `componentCharacter_inversion` at the transported indexing gives

$$
  \Theta_X(t)=2^{-m}\sum_{i\in\Omega}p_X(i)\,q\,D(i).
$$

These statements use determinant sums and require neither smaller trace models nor a vanishing smallest weight. They concern this explicit paired family. They do not assert Whittaker genericity or identification with a local Langlands packet.
