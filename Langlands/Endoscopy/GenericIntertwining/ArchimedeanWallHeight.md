# Iwasawa heights and the roots reversed by a Weyl lift

For a lift \(w\) between two parabolic pairs, `inversionSpace` is the
real span in the source split part of the trace duals of the roots
positive at the source and negative in the transported target chamber.
This is an internal geometric lemma for reducing the integral of
AGIKMS, arXiv:2410.13504v3, Appendix A.6 p. 151, to a wall parameter.

Suppose the lift representative belongs to the maximal compact and
`HasOppositeRepresentatives` holds. For each point \(z\) in the domain,
choose an opposite representative of its coset. Every direction strictly
positive on the inversions contracts this representative by
`contracts_of_inversions`. Compact invariance of the height on the left
and the height inequality for contracted elements thus give
\(B(X,h)\ge 0\) for every such direction \(X\), where \(B\) is the
split trace form and \(h=w.\mathrm{height}(z)\).

Let \(V\) contain a trace dual for each inversion. If a linear form
\(\eta=B(N,-)\) vanishes on \(V\), symmetry gives \(\alpha(N)=0\) for
each inversion \(\alpha\). For the source regular element \(X_0\) and
all real \(t\), the preceding inequality applied to \(X_0+tN\) yields
\(0\le B(X_0,h)+t\eta(h)\). Hence \(\eta(h)=0\). Separation by the
annihilator gives \(h\in V\), in particular \(h\in\) `inversionSpace`.

If all inversions are proportional to a form with trace dual \(H\), the
height belongs to the line spanned by \(H\) or any nonzero rescaling of
it. For a positive root the coefficient of \(H\) is nonnegative, by the
inequality at \(X_0\). For a reverse lift with inverse split map, the
negative of each transported reverse inversion is a forward inversion.
The same line bound therefore holds for the reverse height with the
transported trace dual, assuming compactness and opposite representatives
for the reverse lift.
