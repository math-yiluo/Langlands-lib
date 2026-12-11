# Holomorphic jets of archimedean flat charts

`KPArchimedeanFlatJetProfileStatement` applies to an archimedean-smooth
function evaluated on a continuous lift of a smooth archimedean chart,
followed by a fixed right multiplier. With a smooth compactly supported
cutoff, the flat family on the chart is represented by entire jets of
each finite order.

The logarithms of the Iwasawa norms have smooth archimedean slices.
The flat height is the exponential of the sum of those logarithms
times the corresponding parameters. It is jointly real smooth in the
parameter and chart coordinates and holomorphic in the parameter
at each chart point. The cutoff and the section preserve this joint
smoothness and restrict support to the chart compact.

`exists_differentiable_compactTestJetSlice` takes the compact jet of such a
jointly smooth function in the chart variable. The resulting family's real
Fréchet derivative is complex-linear because its compositions with the
separating point evaluations are complex-linear. This supplies complex
differentiability in the jet norm.
