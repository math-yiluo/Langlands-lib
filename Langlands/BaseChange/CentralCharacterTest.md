# The upper central character for local base change

Henniart–Lemaire, *Changement de base et induction automorphe pour GLₙ en
caractéristique non nulle* (2011), §I.2.9, printed p. 22 (PDF p. 30), pulls
back the character of the lower scalar norm subgroup to the full upper scalar
center along the field norm. With that character, §I.2.10, printed p. 23 (PDF
p. 31), defines the upper central average.
Retained source `provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`,
SHA-256 `7af2940c75a75937c1bf9096eb329931d4245cf592e3572db0ff93ec6e76c5e0`.

`Langlands.BaseChange.upperCentralCharacter` realizes the pullback for a
smooth unitary lower character and a finite extension of characteristic-zero
p-adic fields, including a cyclic extension. It composes that character with
`scalarCenterNorm`. The composition is locally constant by continuity of the
norm, and its values lie in the complex unit circle. On the scalar matrix of
an upper unit `a`, it evaluates the lower character at the scalar matrix of
`N(a)` in the lower norm subgroup.

The lower character on `scalarNormSubgroup` and this pullback on the full
upper center are inputs to `Langlands.Hecke.CentralCharacterTest`. The two
instances of the test space use the actual quotients of the corresponding
general linear groups by these subgroups. Their averages use the Haar
measures supplied on the respective subgroups.
