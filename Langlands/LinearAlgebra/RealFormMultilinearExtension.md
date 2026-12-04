# Complex multilinear extension from a real form

A `ComplexRealForm S M` is a real form of a complex module \(M\): a real-linear inclusion
\(S\to M\) with real-linear real and imaginary parts \(\operatorname{re},\operatorname{im}:M\to S\)
such that \(x=\operatorname{re}x+i\operatorname{im}x\) and \(s+it\) has real part \(s\) and
imaginary part \(t\). The structure abstracts the complexification
\(\mathfrak g=\mathfrak g_0\otimes_{\mathbb R}\mathbb C\) of a real Lie algebra (Borel–Wallach,
*Continuous Cohomology, Discrete Subgroups, and Representations of Reductive Groups*, second
edition, 0.1.5, printed p. 2) without requiring \(M\) to be a tensor product. The instance in
`Langlands.Shimura.Unitary.HarrisUnitaryLieRealForm` is the real Lie model of the norm-one
group inside the complex matrix tuples `HarrisUnitaryLieAlgebra`.

Writing every argument as \(\operatorname{re}x_k+i\operatorname{im}x_k\) and expanding by
multilinearity gives `multilinear_apply_eq_sum`: a complex multilinear map is determined by
its values on tuples from the real form,
\(F(x)=\sum_{s}i^{|s^c|}F(y_s)\), where \(y_s\) takes the real parts on \(s\) and the
imaginary parts off \(s\). The consequences are uniqueness (`multilinear_ext`,
`alternating_ext`), membership of all values in a submodule containing the real values
(`multilinear_mem`), and vanishing on tuples with an entry in a complex submodule whose real
and imaginary parts lie where the real restriction vanishes (`multilinear_eq_zero`).

For existence, `linearExtend` extends a real-linear map \(g\) to the complex-linear map
\(x\mapsto g(\operatorname{re}x)+i\,g(\operatorname{im}x)\); complex linearity is checked by
`complexLinearOfI` from commutation with multiplication by \(i\). `multilinearExtend` extends
a real multilinear map in \(q\) arguments by recursion on \(q\): curry the first argument,
extend the remaining \(q-1\) arguments, and extend the resulting real-linear map into complex
multilinear maps. The instance `multilinearMap_isScalarTower` supplies the real module
structure on complex multilinear maps used in this recursion. `alternatingExtend` is the
multilinear extension of a real alternating map. It is alternating because exchanging two
arguments negates it on real tuples, hence everywhere by uniqueness, and an alternating
complex map vanishes when two arguments agree since \(2\) is invertible.
`alternatingExtendₗ` bundles the alternating extension as a complex-linear map.
