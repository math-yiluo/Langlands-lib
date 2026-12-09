# Measure on the opposite logarithmic chart

For a finite central cover and a lifted minimal parabolic pair,
`coverOppositeChartMeasure` pushes a Borel measure on the lifted maximal
compact group to its quotient by the compact Levi. It pulls that quotient
measure back along the open embedding of the opposite logarithmic coordinates.
The pushforward along the chart recovers the restriction of the quotient
measure to the image.

The measure of a Borel set of coordinates is the compact measure of the
inverse image of its chart image under the quotient map. Finiteness of the
compact measure gives finiteness of the chart measure, which implies local
finiteness. The chart sends a nonempty open set to a nonempty open set.
Surjectivity and continuity of the quotient map carry open positivity of the
compact measure to the chart measure.

The opposite weight takes values in \([0,1]\), so all its powers are integrable
against the finite chart measure. The bound from `CoverOppositeWeightDecay`
dominates each power of \(1+\|Y\|\), multiplied by a sufficiently high power of
the weight, by an integrable constant. These are
derived measure and integrability facts for the compact integrals over the
opposite cell in Bernstein–Krötz, *Smooth Fréchet Globalizations of
Harish-Chandra Modules*, arXiv:0812.1684v3, §12.1.4 and Theorem 12.2, pp. 56–57.
