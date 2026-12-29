# Picard rank on the pointed anisotropic chart

`pointedCameralRank` proves `PointedCameralRankStatement`. It uses the
monodromy label of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§5.4.4 (p. 96), to apply the comparison of §§4.8–4.9 at a geometric point
of the open in §5.6.6 (p. 101).

The anisotropic open gives anisotropy of the test group. Restriction to
the specified indices gives vanishing integral cocharacter invariants
for the second subgroup of the label. By `coinvariantFiniteness` the
coinvariants are finite. Hence `fixedTorusCoinvariants` gives finiteness
and formal unramifiedness of the fixed subgroup of the torus if the
order of the second subgroup is invertible in the geometric field.
The rank argument takes finiteness and formal unramifiedness directly
as hypotheses.

The counit of the base change adjunction and `evaluation_changeRepresentation`
compare the parameters. Using the assumed monodromy stratification,
`pointedComponentBaseChange` recovers a marked component with this very
label over the original geometric parameter. The regular open is nonempty,
so one can choose adapted line frames. On this component `tameComponentDiscs`
constructs a unit restriction and supplies the neutral norm and the disc
comparisons for the resulting fixed map \(j\).

Apply `markedComponentPicardRank` with the unframed Picard representability
and neutral norm properness premises, extension invariance of the defect,
and the disc product premise evaluated at \(j\). This identifies the global
defect with the cameral value \(m\). By `globalDefect_eq_iff` the stack
kernel has dimension \(m\). Substitution gives unframed affine rank \(m\)
and the sums over the finite set \(S\) outside the regular open,
\[
  m=\sum_{x\in S}\delta_x,\qquad
  2m=\sum_{x\in S}(d_x-c_x)=|I|\deg D-\sum_{x\in S}c_x.
\]
Here \(\delta_x\) is the local Lie defect dimension, \(d_x\) the discriminant
order and \(c_x\) the conductor of the section arc. The local identity
\(2\delta_x+c_x=d_x\) holds at every point. The last global equality is
in the integers, as in Proposition 4.9.5 (p. 70).

For any regular mark, the finite surjective twisted cover and the line
chart allow `regularFramingRank` to compute the marking group dimension
\(r=\operatorname{rank}_{\mathbb Z} M\). Take the unframed model witnessing
affine rank \(m\) and use the framing projection given for it by the marked
comparison. Composing the two rank equivalences identifies membership in
level \(n\) both with unframed affine rank \(n\) and, for each rigidified
representation, with affine rank \(r+n\). The extra dimension comes from
the trivialization at the mark (§§4.5.6–4.5.7, pp. 62–63).
