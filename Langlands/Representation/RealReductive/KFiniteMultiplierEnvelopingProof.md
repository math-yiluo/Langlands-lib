# Proof of multiplier compatibility with enveloping derivatives

Take \(e=p\,dk\) from `kFiniteDensityLeftUnit`. For any enveloping element \(U\), the operator \(U*e\) is a generator of the compact-finite distribution algebra with the identity transport. The local unit gives \((U*e)*a=b\) and \(e*a=a\), so the left convolution hypothesis yields \(M(b)=(U*e)*M(a)\) and \(e*M(a)=M(a)\).

For a smooth test \(f\) and \(z\in G\), evaluate the convolution at \(z\) by applying the operator to \(y\mapsto f(y^{-1}z)\) and evaluating at the identity. The density operator applied to this test gives the function \(y\mapsto\int_K p(k)f(k^{-1}y^{-1}z)\,dk\), which equals \(y\mapsto(e*f)(y^{-1}z)\). Composition of operators therefore gives \((U*e)*f=U*(e*f)\). Apply this equality to \(M(a)\) to finish the proof.
