# Descent through coordinatewise complex exponentiation

A function on logarithmic half-planes that is invariant under every period has a single-valued representative on the punctured polydisc. `logarithmicDescent` evaluates the original function at the principal logarithms. The description of the exponential's fibers proves that pulling the representative back by exponentiation returns the original function.

Near a point \(z\) in the punctured polydisc, the \(i\)-th coordinate of an analytic local lift at a nearby point \(y\) is \(\log(y_i/z_i)+\log(z_i)\). The logarithm of the ratio is analytic near \(1\), and exponentiation of the lift gives \(y\). On that neighborhood the descended function equals the composition with this lift. This proves descent for complex differentiability and for analyticity.

`logarithmicParameterDescent` uses the same lift and leaves the parameters
unchanged. This proves joint holomorphy on the product of the parameter
domain with the punctured polydisc.

Casselman and Miličić use this descent for the period-invariant factor of the fundamental matrix in *Asymptotic behavior of matrix coefficients of admissible representations*, Appendix A.1, p. 921, equation (3).
