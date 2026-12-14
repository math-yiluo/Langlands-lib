# Regular characters on the multiplier-one Harris group

`Langlands.RealReductive.Bridge.harrisMultiplierOneRegularCharacter` proves
`HarrisMultiplierOneRegularCharacterStatement` for every Harris datum `D`
and choice of signature charts `C`.

The proof applies `harrisMultiplierOneRegularCharacterReduction` from
`Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneRegularCharacterReduction`
to `Langlands.Archimedean.harishChandraRegularCharacter` from
`Langlands.Representation.Archimedean.HarishChandraRegularCharacterProof`.
The latter gives the regular character consequence of Harish-Chandra's
regularity theorem (Knapp, *Representation Theory of Semisimple Groups*,
1986, Theorem 10.36, p. 372). The reduction uses the same vector space
for the model and its chart space, so the general statement is used at
`{u,u,w,h}` while the Harris statement retains `{u,v,w,h}`.

The reduction realizes the multiplier kernel as an open subgroup of the
norm-one group. It applies regularity there to the admissible irreducible
action on the Hilbert closure of the given summand. The group equivalence
transports the character function back to the kernel and preserves the
two pullbacks of the chosen Haar measure. The comparison of regular sets
gives continuity at regular semisimple points. Changing variables in the
test integral and the integrated action gives integrability and the
trace formula for the summand with that same measure.
