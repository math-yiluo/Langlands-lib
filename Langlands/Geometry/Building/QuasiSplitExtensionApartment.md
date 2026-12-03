# The affine map of scalar-extended apartments

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §7.9.2,
printed p. 275 (PDF p. 306), use the Chevalley point of a \(k\)-pinning
as the origin in the base apartment and that of the extended pinning as
the origin over \(\ell\). The cocharacter inclusion determines the
affine map from these two values.

`QuasiSplitExtensionTorus.apartmentExtension` takes the largest split
part \(S_\ell\) of the base-changed torus, with its factorization of \(S\).
It takes valuation apartments for \(S\) and \(S_\ell\), a point \(o\)
in the first and a point \(o_\ell\) in the second, and a natural number
\(e\). At \(x\) the map gives
\[
o_\ell+e\bar\iota(x-o),
\]
where \(\bar\iota\) is `reducedDirection`. The input points are the
unadjusted pinning origins for the construction in §7.9.2.
The map uses \(e=1\) for the common extended valuation. With integer
normalization on both fields, the target values are multiplied by the
ramification index \(e(\ell/k)\), which gives the displayed factor.

The affine difference formula holds for all inputs. On a
representative in \(V(S)\) it is the quotient of the scaled
cocharacter map through \(V(S_\ell)\). This uses the reduced
translation quotient of corrected §6.1(c) (*Corrections and
additions*, 1 November 2024, p. 32). For \(e>0\), multiplication by
\(e\) is invertible, so injectivity of `reducedDirection` gives
injectivity of the affine map.

The direction and the prescribed value at \(o\) determine the entire
map by the torsor law. Accordingly `apartmentExtension_changeOrigin_iff`
identifies agreement of the maps from two pairs of origins with the
equality \(o'_\ell-o_\ell=e\bar\iota(o'-o)\). This is the affine
identity to which the adjoint torus valuation comparison in
Proposition 6.1.22 is applied.
