# The individual products for the splitting and Weil terms

`Langlands.Endoscopy.TransferFactor.Global.TorusProductStatement` gives
the two torus pairing cases of Langlands and Shelstad, *On the definition
of transfer factors*, `langlands-shelstad-1987-definition-transfer-factors`,
SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
Theorem 6.4.A, proof for $\Delta_I$ and $\Delta_2$ on PDF pp. 48–49.
For each term $d_v$ the assertion is
$$d_v=1\text{ for almost all }v,\qquad \prod_v d_v=1.$$
`HasFiniteProduct` records both parts. The two other terms are treated
in `RootProductStatement`.

## The splitting term

In `IsDeltaIFamily` one global class $c=\lambda(T_{sc})$ comes from a
rational splitting and $a$-data as in `GlobalSplitting`. We take its
images under the maps on cohomology of §2.3.5. The local values are
$\langle c_v,\kappa_v\rangle$ with $\kappa_v$ the images of a fixed dual
element. This includes the restriction of $s_T$ of §3.2. At finite places
the pairing condition uses `LocalDuality.HasTorusValue`, as in
`TransferFactor.IsDeltaIValue`. The input specifies the local images
of the class, without a further theorem identifying independently chosen
local splittings. The duality premises are `GlobalTorusTateNakayamaStatement`
from `Stabilization.Elliptic.AdelicTorusDuality` and
`TorusLocalizationStatement` from `TransferFactor.TorusLocalization`.

## The Weil term

This is $\Delta_{III_2}$ in `TransferFactor.DeltaIIITwo`. The proof of
§6.4 only uses the cocycle and pairing part of §3.5, so the result applies
to any such Weil cocycle. `WeilPairings` uses the single geometric lattice
$X_*(T_{\bar F})$ at every place, with action through $W_v\to W\to\Gamma_F$.
The local input is `TransferFactor.IsTorusPairing` on the abelianization
of the points of $T$ over the completion, in the convention of
`TransferFactor.Relative`.

For a global cocycle $c$, `WeilPairings.Automorphic` supplies the
corresponding character $\chi$ on $T(\mathbb A_F)$, trivial on $T(F)$,
with restricted tensor decomposition on **all** adelic points $x$,
$$\chi(x)=\prod_v\langle c|_{W_v},x_v\rangle.$$
This is an input from the Langlands correspondence for tori in the form
needed for a single parameter. `IsDeltaTwoFamily` specifies that the local
cocycles $a_v$ represent the restrictions of this class, allowing an
explicit coboundary, and uses $d_v=\langle a_v,t_v\rangle$ at a rational
$t\in T(F)$. In LS these are the cocycles comparing the two $\chi$-data
embeddings of §3.5. The global correspondence and the identification of
local parameters with the restrictions are hypotheses, separate from
the product assertion.
