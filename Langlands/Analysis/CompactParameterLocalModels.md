# Smooth compact families from local models

Let \(X\) be compact and let \(f_y\) be continuous functions on \(X\), with \(y\) in an open subset of a real normed space. Suppose each point of \(X\) has a neighborhood on which \(f_y(b)=h(y,j(b))\), with \(j\) continuous into a normed space and \(h\) jointly smooth on an open product domain. The neighborhood and model may depend on the point of \(X\). Then \(y\mapsto f_y\) is smooth for the supremum norm.

The proof localizes the construction in `CompactParameterSmoothness`. Joint continuity follows from the local models. The pointwise derivatives in \(y\) have local models given by the derivative of \(h\) restricted to its first variable. Induction on the differentiability order and `hasFDerivAt_compactFamily` identify these pointwise derivatives with the derivatives in the supremum norm.
