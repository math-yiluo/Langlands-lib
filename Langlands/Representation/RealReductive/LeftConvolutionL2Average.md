# Translation averages and smooth convolution

`RealReductiveGroup.leftConvolutionL2Average` is the Bochner average of
the left regular orbit against a smooth compactly supported weight.
The integrand is continuous by strong continuity of left translation
in \(L^2\) and vanishes off the support of the weight. A bounded operator
commuting with left translation commutes with the average.

For inversion-invariant Haar measure and an input vanishing almost
everywhere off a compact set, the average is the \(L^2\) class of
`smoothLeftConvolutionL2`. To identify the two, the proof pairs with a
smooth test function and uses Fubini with a measurable representative
of the input. That representative is integrable because it is square
integrable with compact essential support. The scalar convolution
formula follows from inversion and left translation of Haar measure.
Density of smooth tests gives equality in \(L^2\).
