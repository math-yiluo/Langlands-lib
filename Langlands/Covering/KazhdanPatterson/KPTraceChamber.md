# A maximal constant term on the KP quotient

`TraceChamber` chooses a representative and an optional simple root at each
point of the automorphic quotient. The choices lie in one rapid remainder
set for the standard matrix height. `nonempty_traceChamber` first normalizes
the determinant norm, then uses a rational translate to reach that set.
Both operations preserve the quotient point.

`mainTerm` evaluates the constant term along the maximal parabolic omitting
the selected root, or gives zero in the absence of a root. For every
`TraceSmooth` function the difference from this term is bounded. Indeed,
its pullback is invariant under the rational lift, so the degree-zero
estimate in the rapid remainder property applies. This is a pointwise
estimate and uses no regularity of the chosen section.

`TraceChamber.smoothing_of_mainTerm` deduces `traceLevelSmoothing` from
countably many continuous square-integrable majorants for the selected
terms within a label and a growth degree. The majorants have absolute
value at least one, so they absorb the bounded difference by increasing
the scalar. In `smoothing_of_cuspidal` the constant majorant one suffices
because the selected terms vanish when all such smooth representatives
are cuspidal. The general case still requires estimates on the selected
constant terms.
