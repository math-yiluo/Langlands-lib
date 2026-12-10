# Leading terms of products of Vandermonde determinants

`VandermondeLeadingTermStatement` takes eigenvalues \(e^{k_{vi}t}z_{vi}(x)\)
indexed by a finite set of places \(v\) and a finite ordered set of indices \(i\).
The weights \(k_{vi}\) are integers and the \(z_{vi}\) are continuous complex
functions. At the specified point \(x_0\) the \(z_{vi}\) are nonzero and are
pairwise distinct within each weight at each place. The statement factors the
product of the Vandermonde determinants as \(e^{Wt}B(e^{-t},x)\), where \(W\) is
the sum of \(\max(k_{vi},k_{vj})\) over the pairs \(i<j\) at each place,
and \(B\) is continuous and nonzero at \((0,x_0)\).

The proof uses `Matrix.det_vandermonde`. For each gap with weights \(a,b\),
factoring \(e^{\max(a,b)t}\) leaves a polynomial in \(e^{-t}\) whose exponents
are \(\max(a,b)-a\) and \(\max(a,b)-b\). At zero the polynomial gives the
coefficient of the larger weight, with the sign from the order of subtraction.
For equal weights it gives the difference of the two coefficients.
Both cases give a nonzero factor at \(x_0\).

`vandermondeLeadingWeight_rankOne` evaluates \(W\) for the weights
`rankOneVandermondeWeights` with one expanding line of weight
\(1\) and one contracting line of weight \(-1\) in dimension \(r+2\) at the
distinguished place. Each pair containing the first index contributes \(1\).
All other pairs contribute zero, so \(W=r+1\).
