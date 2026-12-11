# Isolating a rational point in an étale fibre by a support open

For an étale map to a separated scheme over a field, a rational point over a
rational point of the target is an open section of the fibre. The fibre embeds
as a closed subscheme of the source. Delete the image of the complement of the
section from the source. The chosen open restricts the fibre to the section.
Pasting the pullback of this open with the fibre square identifies the
restricted fibre with the reduced rational point.

For a fixed rational point of a correspondence, the two legs of the
restriction still agree at the lifted point. With a positive model Frobenius
twist on the second leg, `map_maximalIdeal_stalkMap_etale_frobenius` applies to
the restricted correspondence and gives contraction with exponent one in
`EtaleSupportOpenContractionStatement`. This is the pointwise support
restriction used in Varshavsky, *Lefschetz–Verdier trace formula and a
generalization of a theorem of Fujiwara*, §§2.1.3 and 2.3.2.
