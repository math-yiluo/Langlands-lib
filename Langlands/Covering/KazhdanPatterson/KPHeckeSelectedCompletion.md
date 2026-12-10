# The selected Euler quotient and Tate's functional equation

Fix a number field \(K\), a Hecke character \(\chi\) with
\(|\chi(a)|=|a|^\beta\) on the ideles, and presentations of the infinite
components of \(\chi\) and \(\chi^{-1}\). Take a nontrivial continuous
unitary additive character of \(\mathbb A_K/K\) and its actual local
components. Supply self-dual Haar measures for those components at the
finite places and use the self-dual measures at the corresponding real
and complex scales at infinity. Let \(S\) be a finite set of finite
places containing the supports of the additive conductor and the
multiplicative conductor of \(\chi\).

`kpHeckeSelectedCompletion` chooses completed functions \(\Lambda\) for
\(\chi\) and \(\Lambda'\) for \(\chi^{-1}\) using the prescribed
presentations. Away from a discrete set, their functional equation is
\(\Lambda(z)=E_S(z)\Lambda'(1-z)\). Here `kpSelectedHeckeEpsilon` is the
product \(E_S\) of the actual local Tate epsilon factors at \(S\) and the
infinite places. The module also proves that \(E_S\) is entire.

On a sufficiently far right half-plane, the same \(\Lambda\) satisfies
\(\Lambda(z+1)P_S(z)=\Lambda(z)D_S(z)/D_S(z+1)\), where \(P_S\) is the
partial spherical factor and \(D_S\) is the product of reciprocal local
L-factors at \(S\) and the infinite places. The proof uses the Euler product
from `heckeGlobalFunctionalEquation_proof` in
`kpPartialSphericalFactor_completion_of_hasProd`, so both identities use
the same archimedean data. At each finite place omitted by \(S\), the
additive conductor is zero, so the self-dual measure gives the integer
ring volume one. Together with the zero multiplicative conductor this
gives local epsilon factor one. The finite product over \(S\) therefore
equals the product over the exceptional set in the functional equation.
