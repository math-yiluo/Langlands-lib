# The torsors on the two sides of the correspondence

These lemmas implement the torsor argument for Kaletha's genuine character correspondence. Fix a lift $b$ of the Weil projection to a twisted product with the analytic dual torus. `ParameterTorsor.ratio` divides the first coordinate of any lift by that of $b$. The two cocycle factors cancel and give an ordinary continuous cocycle. Conversely `twist` multiplies the first coordinate by an ordinary cocycle.

By the ordinary torus correspondence, two ratios give the same character precisely when they differ by a boundary. Multiplication by the common denominator and `boundary_iff_conjugate` identify this with conjugacy of the lifts. Thus `classEquiv` gives a bijection from the parameter classes to ordinary characters. Surjectivity uses the ordinary correspondence and twisting.

For a topologically exact double cover and one genuine character $\theta_0$, `characterEquiv` multiplies its values by the pullback of an ordinary character. This is injective by surjectivity of the projection. Dividing another genuine character by $\theta_0$ gives a character trivial on the kernel, which descends continuously by the quotient topology. This proves surjectivity.

Combining these bijections gives `exists_graph`. Its graph says that $\theta$ corresponds to a lift $\varphi$ precisely when $\theta/\theta_0$ is the pullback of the ordinary character attached to $\varphi/b$ in first coordinates. The graph gives ordinary equivariance and reduces the product formula to the square of the chosen pair. Finally `unique_of_twist` proves uniqueness for any map with the specified value on the chosen pair and ordinary equivariance.
