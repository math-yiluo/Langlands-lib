# Pullback on \(L^2\) along a measurable embedding

For a measurable embedding \(e:X\to Y\) and a measure \(\mu\) on \(Y\),
`l2Pullback` takes an \(L^2(Y,\mu)\) class to its pullback in
\(L^2(X,e^*\mu)\). The pushforward of \(e^*\mu\) is the restriction of
\(\mu\) to the range of \(e\). This gives both independence of the
almost-everywhere representative and the contraction bound.
`l2Pullback_eq_zero_iff` identifies its kernel with the functions
vanishing almost everywhere for the restricted measure.
