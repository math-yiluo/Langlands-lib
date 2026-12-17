# The split affine Springer fibre on a disc

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§3.2–3.3,
pp. 40–42, describes a section framed by a Kostant point and the local
Picard group of its regular centralizer. This module uses the split
pinned case with a trivialized line twist. It keeps the field \(k\) of
the group and the residue extension \(k_v/k\) separate. The functors
here take \(k_v\)-algebras as inputs.

`springerDiscStructure` is the structure morphism of the disc over \(k\),
induced by the composite \(k\to k_v\to k_v[[t]]\) through constant series.
`DiscParameter` is a map \(a\) from the disc
\(\operatorname{Spec} k_v[[t]]\) to the toral quotient over \(k\).
`GenericRegular` asks that the puncture land in the regular
semisimple open. The constructions make sense even without this
condition. For an action \(b\) on the Lie algebra and a map
\(\epsilon\) out of the toral quotient, `springerDatum` pulls back
the action and the regular open to the disc and takes
\(\epsilon(a)\) as reference point.

`affineSpringer` consists of framed torsor classes admitting a Lie
section whose value in the frame on the puncture is the reference
point. `regularSpringer` requires a section landing in the regular
open over the whole disc. The definition by existence gives
subfunctors of the affine Grassmannian.

When \(b\) represents the adjoint action, \(\chi\) is a characteristic
map and \(\epsilon\) is a Kostant section, `section_invariant` shows
that the value at any torsor point has invariant \(a\) pulled back to
the test scheme. Indeed, adjoint invariance descends to the disc.
The toral quotient is affine over the field, so its pullback is
separated. `SpringerDatum.Sections.invariant` then extends the
equality from the puncture. The pullback adjunction expresses it in
the original toral quotient, where \(\chi\circ\epsilon\) is the identity.

`localCentralizer` is \(J_a=a^*J\). Its affineness follows from the
closed subgroup inclusion of the stabilizer into the affine group
and base change. Smoothness and commutativity pass from \(J\) to
\(J_a\) when assumed. With those hypotheses `localPicard` uses
twisting of framed \(J_a\)-torsors for the group law.
`localPicard_forget` identifies its underlying functor with the affine
Grassmannian of \(J_a\) by definition.
