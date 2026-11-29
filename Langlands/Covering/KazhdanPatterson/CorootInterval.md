# Descending coroot products on an interval

`corootInterval` lists the consecutive simple coroots between two
coordinates in descending order.

Both lift identities are stated for a supplied extension: a surjective
homomorphism \(q\colon W\to\mathrm{SL}_{r+1}(F)\) whose kernel is
central in \(W\), together with a natural number \(e\) such that
\(z^e=1\) for every \(z\) in the kernel and such that the image of
\(e\) in \(F\) is nonzero. The lifts are those of
`powerMonomialLiftData e hq he`; each root lift is the \(e\)-th power
of a lift of the root element with parameter divided by \(e\), so the
condition \((e : F)\neq 0\) is needed for the lift to project to the
intended root element.

Under these hypotheses `corootInterval_prod` is proved by induction on
the length of the interval, using the three-coordinate concatenation
identity `rootCorootPowerLift_concat`: the descending product of the
simple-coroot lifts is the uncorrected coroot lift between the
endpoints.

`correctedCorootInterval_prod` assumes in addition that every
simple-coroot defect at \((x,x)\) equals one element \(z\) of the
kernel. Multiplying the corrected lifts then introduces one copy of
\(z\) at each step, and \(z\) is central. Thus the product is the
uncorrected lift times \(z\) raised to the length of the interval. In a Hilbert-symbol pushout
this central power accounts for the correction factors in a block
embedding that skips coordinates before the determinant entry.

This derives the interval calculation from the corrected simple-coroot
section of Banks, Levy and Sepanski, *Block-compatible metaplectic
cocycles*, §2, printed pp. 140–141 (PDF pp. 10–11), for the block
restriction of §3, Corollary 9, printed pp. 154–155 (PDF pp. 24–25).
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
