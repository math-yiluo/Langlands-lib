# The left regular action in smooth coordinates

`leftRegularTangent` differentiates the map \(y \mapsto y^{-1}g\) at the
identity. Its argument is a real Lie algebra vector and its value is tangent
at \(g\). For a fixed Lie algebra vector, smooth dependence on \(g\) follows
from the tangent map of smooth multiplication composed with inversion.

`coordinateLeftRegularField` pulls the tangent back by the derivative of
a smooth chart inverse. The field is smooth on the chart domain by the
smoothness of the tangent map of the chart inverse. The chain rule first
expresses `leftRegularDirectionalValue` as a derivative at \(g\) in the
group, then as an ordinary Fréchet derivative in the chart. The formula
uses the inverse in the left regular action.

At a chart point \(p\), `coordinateLeftRegularFrame` is the linear map
from the Lie algebra to the chart tangent directions obtained this way.
It is surjective because differentiating \(q \mapsto e(p)e(q)^{-1}\)
provides a right inverse. Here \(e\) maps chart coordinates into the group.
