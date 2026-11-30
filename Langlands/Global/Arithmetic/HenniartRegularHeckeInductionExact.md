# Regular Hecke induction realizing a prescribed local Weil class

`Langlands.Global.exists_regularHeckeInduction_realizeExactTC` retains the
relatively regular, conjugate-inverse Hecke character and its weak cuspidal
automorphic induction in the paired-place construction of Henniart (2000),
§§3.3–3.7. The conclusion identifies the prescribed exact Weil induction
class with the induction of the reciprocity character at the distinguished
place, twisted by an unramified modulus-one character of the lower Weil group.

The proof conjugates the image of the completion Weil map to the prescribed
Weil subgroup and transports its character. Geometric reciprocity gives a
field character, which the distinguished completion isomorphism carries to
the prescribed local field. The exact-stabilizer datum realization gives a
Hecke character whose finite component agrees with that field character on
units. Harris (1998), Proposition 4.8, supplies its weak cuspidal induction.
The unit agreement expresses the Weil character of the Hecke component
as the prescribed character times the restriction of an unramified character
of the lower Weil group. Twisting the induction by the inverse pulls that
inverse inside the induction, where it cancels the correction. Both
characters on the inducing group have modulus one, so the unramified
parameter does also.

`exists_regularHeckeInduction_realizeExactTC_at` uses the common-base
completion identification. Continuity extends agreement on the global
field to the completion, and the paired-place configuration gives the
unique inducing place above the distinguished place.
[Paired-place character realization](HenniartHarrisDatumExactStabilizerProof.md)

The character and unramified correction follow Henniart (2000), §§3.4–3.7,
pp. 449–451, with the exact-stabilizer hypothesis of Harris (1998), (4.12),
p. 204, for Proposition 4.8, pp. 201–203. The retained originals are
`henniart-2000-simple-proof`, SHA-256
`be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`, and
`harris-1998-local-langlands`, SHA-256
`7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
[Henniart source record](../../../notes/henniart/sources.md#h00)
[Harris source record](../../../notes/henniart/sources.md#ha98)
