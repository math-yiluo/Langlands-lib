# The finite spherical Euler product for a KP root

The normalization in §II.1 of Kazhdan and Patterson's
[*Metaplectic forms*](https://www.numdam.org/articles/10.1007/BF02698770/),
printed pp. 109–110, uses the quotient of partial Tate factors at consecutive
parameters. For a root \(e_i-e_j\) and an idele \(a\), the Hecke character
`kpAdelicPowerHeckeCharacter` evaluates the inducing character on
`kpAdelicPowerCoroot`. This is `kpAdelicCorootLift` at \(a^n\): the lift to
the cover of the diagonal matrix with entries \(a^n\) in position \(i\),
\(a^{-n}\) in position \(j\) and \(1\) elsewhere. At each place it is the torus
section of that diagonal matrix, as in the definition of \(H_\alpha^n\) on
printed p. 110. The \(n\)-th power of the lift at \(a\) can differ from it by a
nontrivial central coefficient.

`kpFiniteSphericalRootFactor v ψ` is defined for a character \(\psi\) of the
multiplicative group of the Hilbert completion at a finite place \(v\). It is
the KP inverse Tate factor of \(|\cdot|_v\,\psi\) divided by the KP inverse Tate
factor of \(\psi\). Both factors are taken at the transported uniformizer
`kpFiniteUniformizer v`, and \(|\cdot|_v\) is the residue-normalized absolute
value. Division is Lean's totalized division. The definition packages the
paper's local normalizing quotient in the coordinates of the Hilbert
completion; the next theorem gives its value on finite Hecke components.

`kpFiniteSphericalRootFactor_heckeComponent` evaluates the factor on the
transported finite component `kpFiniteHeckeComponent v χ` of a Hecke character
\(\chi\). The result is the Tate factor of \(\chi_v\) at zero divided by its
Tate factor at one. The proof applies the two finite completion comparisons:
the reciprocal Tate factor at one for the absolute-value twist and the
reciprocal Tate factor at zero for \(\chi_v\) itself.

`exists_hasProd_kpNumberFieldSphericalRootFactors` applies this factor at each
finite place outside a finite set \(S\). Its argument is the root-power
character of the finite center character of the Borel twist by \(\nu\). The
twisted coroot character is the original Hecke character times the idele norm
to the power \(n(\nu_i-\nu_j)\). The comparison of finite Hecke components
therefore identifies each local factor with the corresponding local quotient in
`kpPartialSphericalFactor`. The product over places outside \(S\) converges to
that meromorphic function and the value is nonzero. Both hold for
\(\operatorname{Re} n(\nu_i-\nu_j) > B\), where \(B\) does not depend on \(S\).
