# Scalar continuation in block coordinates

`PadicWeylScalarAnalyticStatement` gives the two analytic properties of the scalar factors used to continue the product in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and §A.6. The same-Levi factor follows J. Arthur, *The endoscopic classification of representations*, §2.3, (2.3.1) and (2.3.3), pp. 79–80.

Fix a p-adic field with an extension, a classical Levi datum $L$, a continuous Weil–Deligne pair $A_\beta$ for each weight, and a finite tuple of lattice elements $w_i$. The parameter is $s\in\mathbb C^\iota$ and the shift for $\beta$ is

$$t_\beta(s)=\sum_i s_i\,\beta(w_i).$$

* For each target Levi datum, signed permutation, splitting and system of local constants, the complex value of `PadicClassical.arrowAt` is entire in $s$. Its factors are the fixed Langlands constants and epsilon values at $t_\beta(s)+1/2$.
* For any frame, choice of standard parabolics, subgroup $H$, local conventions and two decompositions $Q,Q'$ with Levi $H$, assume the set of separating root Levi subgroups is finite. Let $r(s)$ be `ArthurNormalization.normalizingFactor` for `frameWeightData` at this entry. There exist entire functions $d,b$ with $d$ nonzero somewhere and

  $$d(s)\,r(s)^{-1}=b(s)\quad\text{whenever }d(s)\ne 0.$$

The second assertion concerns the pointwise reciprocal in Lean, with $0^{-1}=0$. It follows by clearing the Euler factors and using the analyticity of the epsilon factors. The conclusion provides one denominator for the specified entry on the whole parameter space. It makes no claim about regularity of the quotient of intertwining operators at zeros of that denominator. Identifying the weight pairs and the shifts with a given inducing parameter is a separate representation-theoretic question.
