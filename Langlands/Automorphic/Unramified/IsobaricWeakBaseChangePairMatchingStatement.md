# Euler factors of pairs under isobaric weak base change

`Langlands.Global.CuspidalPairFunctionalEquation.IsobaricWeakBaseChangePairMatchingStatement`
states cofinite matching of ordinary and contragredient Euler factors for two isobaric weak
base changes along a cyclic extension \(E/F\) of number fields.

The finite index types \(A,B\) list the two lower families of cuspidal isomorphism classes.
The finite index types \(C,D\) list their respective upper families. Ranks may depend on
the indices. Form each isobaric datum by taking its multiset of classes, so repeated
constituents contribute with their multiplicities. The hypotheses are two instances of
`IsobaricData.IsWeakBaseChangeOf`, from \(A\) to \(C\) and from \(B\) to \(D\). Each
`AutomorphicTwistSetup` supplied for a pair in \(A\times B\) or \(C\times D\) realizes the
two classes of that pair. The presentations in the pair setups and the witnesses to
weak base change may use different universes.

For \(\ell=[E:F]\) and a Hecke character \(\kappa\) with kernel equal to the image of
the idele-class norm, the lower matching family has index type
\((A\times B)\times\operatorname{Fin}(\ell)\). Its member at \(((a,b),j)\) uses the setup
for \((a,b)\) with determinant twist \(\kappa^j\) in the first factor. The upper family
has index type \(C\times D\) and uses the trivial twist. The conclusion
`CofiniteSphericalPairRankFamilyMatching` gives spherical setups and unramified places
above almost every finite place \(v\) of \(F\), together with
\[
\prod_{a,b}\prod_{j=0}^{\ell-1} L_v(s,(\pi_a\otimes\kappa^j)\times\tau_b)
=\prod_{w\mid v}\prod_{c,d}L_w(s,\Pi_c\times\mathcal T_d)
\]
and the equality for the contragredient pairs. The latter uses \(\kappa^{-j}\) in the
first factor below.

## Derivation

At a good finite place, the roots used for either aggregate Satake spectrum are the
union of the corresponding constituent spectra, counted with multiplicity. Cofinite
comparison of attached spectral systems identifies those constituent spectra with
the ones from the pair setups. For each \(w\mid v\), weak base change raises each
aggregate Satake parameter to the residue degree \(f\), which is common to the
places above \(v\) by Galois symmetry. Thus the upper products of two Satake
parameters run through \((\alpha\beta)^f\), with \(\alpha\) from the first lower
spectrum and \(\beta\) from the second. The argument includes empty data, using
empty products.

Write \(X=q_v^{-s}\) and \(\zeta=\kappa_v(\varpi_v)\). At these unramified places
\(\zeta\) has order \(f\), the number of places above \(v\) is \(\ell/f\), and
\(q_w^{-s}=X^f\). The identity
\[
\prod_{j=0}^{\ell-1}(1-\zeta^j\alpha\beta X)
=(1-(\alpha\beta)^f X^f)^{\ell/f}
\]
gives the equality of Euler denominators after multiplying over \(\alpha,\beta\).
Inverting gives the ordinary factors. The same calculation with
\(\alpha^{-1},\beta^{-1},\zeta^{-1}\) gives the dual factors.

The statement uses the weak base change rule in Arthur–Clozel, Chapter III,
Definition 1.1 and (1.1), printed p. 199, the unramified tensor-product Euler factor
in §2, printed p. 200, and the root-of-unity product in the proof of Theorem 3.1,
printed p. 201. There the product compares pairs of cuspidal representations over
the base field. Here it is applied to the aggregate spectra of two given isobaric
weak lifts and multiplied over both sets of constituents. Only the finite-place
Euler calculation is used.

Source `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
