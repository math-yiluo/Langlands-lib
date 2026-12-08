# Embeddings and reversed quotients for segment constituents

When a cuspidal segment is cut into a nonempty initial part and a nonempty
terminal part, its socle embeds in the product of the two socles in
initial-first order and is a quotient in terminal-first order. Its
cosocle has the corresponding maps for the cosocles of the parts, with
terminal-first order for the embedding and initial-first order for the
quotient. The two products can be taken at the ambient central character
of the segment constituent.

The socle statement combines the two split products in
`KPSegmentSplitProducts`. The cosocle statement takes decreasing-product
socle realizations of the three cosocles. `KPSegmentHeadReversedSocleFor`
supplies these realizations for cuspidal segments in the Hilbert-pairing
family by Kaplan, Lapid, and Zou's segment constituent theorem. The scalar power values of the
two smaller cosocles multiply to the required value of the ambient
character. After constructing the two products at that character, the
Lean proof uses induction in stages for the embedding and quotient maps.

The constituent comparison and the orientation of the cuts are as in
Kaplan, Lapid, and Zou, §7.1 and Proposition 7.2.
