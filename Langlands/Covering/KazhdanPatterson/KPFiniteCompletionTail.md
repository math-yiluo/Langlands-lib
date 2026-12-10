# Finite Euler tails in number-field completions

`KPFiniteCompletionTailStatement` specializes the finite Euler tail to a finite place \(v\) of a number field \(K\). For positive covering degree \(n\), a primitive \(n\)-th root of unity in \(K\), and additive Haar measure giving the completed integers mass one, the inverse tail attached to any representative of a power class has limiting mass \(|n|_v/n\) on each open neighborhood of zero. It uses the Borel space of the completion.

The proof transports the primitive root by the injective completion embedding and identifies the local valuation integers with the completed integers using the closed unit ball. It compares the residue-normalized absolute value with the completion norm using the valuation formula away from zero and the residue cardinality \(N(v)\). This also gives \(\|\varpi\|=N(v)^{-1}\) for a uniformizing element. `tendsto_kpFiniteCompletionEulerTail` then applies the local tail limit and uses the norm of the embedded degree to express the answer as the adelic absolute value on \(K\).

This is the completion form of the concentration statement in `KPFinitePowerTail`. Its scalar is the finite-place input to the mass product for the simple-root divisor.
