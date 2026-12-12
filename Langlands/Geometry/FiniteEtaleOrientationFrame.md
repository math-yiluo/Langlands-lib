# The codimension-zero class on its open support

Let \(i\colon Z\to X\) be an open and closed immersion with codimension-zero
Thom and regular Zariski frames. Take finite coefficients \(\Lambda\) of
invertible exponent on \(X\) with a normalized Kummer class, and a structure
morphism of \(X\) locally of finite type over a field. The proposition
`ThomFundamentalClassZeroRestrictionStatement` says that the fundamental class
with supports, followed by the supports counit and restricted along \(i\),
is the canonical unit map \(\Lambda_Z\to\Lambda_Z(0)[0]\). The restriction
uses the pullback identifications for the constant complex and for the
shifted Tate object.

The proof uses the frame characterization of the Thom fundamental class in
`WeilConjectures.EtaleCohomology.Purity.Smooth.ThomFramesFundamentalClass`.
The open immersion itself supplies the étale chart. The empty tuple
generates the zero ideal on the chart, so its zero-locus inclusion is an
isomorphism. The restriction of the fundamental class to this frame is
the empty Kummer boundary product. This product is the lift of the unit
map through the supports counit. Compatibility of the counit with
restriction of supports gives the stated equality.
