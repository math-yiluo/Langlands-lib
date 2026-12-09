# The socle formula for juxtaposed genuine cuspidal segments

Module `Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleJuxtaposed`.

`KPProductCalculus.isIrreducibleSocle_of_precedes_of_inter_eq_empty` proves the
empty-intersection socle formula of Kaplan, Lapid, and Zou, Proposition 7.4
(p. 1083). Suppose `Δ₁` is weakly equivalent to `δ₁`, `δ₁` precedes `Δ₂`, and
the supports of `δ₁` and `Δ₂` are disjoint. If the support of `U` is the union
of those supports, then its degree is `deg Δ₁ + deg Δ₂`. For any realization
of `Z(U)` at the product's inducing central character, the transported
representation is the irreducible socle of `Z(Δ₁) × Z(Δ₂)`. The hypotheses
supply product calculus, the Jacquet support criterion, tensor factors, and
uniqueness of the reducibility exponent.
[Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)

`KPCuspidalSegment.Precedes.exists_juxtaposed_presentation` expresses the
interval geometry in the proof. In a presentation witnessing precedence, if
the second interval starts strictly before the first ends in half-open
coordinates, the class of its starting coordinate lies in the intersection of
the supports. Disjointness forces the second to begin at the first one's
right endpoint.

`KPCuspidalSegment.Precedes.exists_juxtaposed_split` takes `U₀` to be the
interval of the combined lengths on that cuspidal line. Its initial and
terminal pieces have the supports of `δ₁` and `Δ₂`, and its support is the
union because the two adjacent half-open intervals concatenate. These
equalities give the weak equivalences of the pieces to `Δ₁` and `Δ₂`, and
of `U₀` to `U`. The result then follows from
`KPProductCalculus.isIrreducibleSocle_of_weaklyEquivalent_split` and the
degree formula for a disjoint union.
