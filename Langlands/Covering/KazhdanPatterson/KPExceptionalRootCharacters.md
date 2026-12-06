# Absolute values of the root characters at an exceptional quasicharacter

This module computes the absolute values of the root characters of a
quasicharacter \(\omega\) of \(\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\)
(`kpPowerCenterPreimage D c`) on the number field cover of
\(\mathrm{GL}_r(\mathbb A_K)\), and specializes them to the exceptional
quasicharacters of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math.
IHÉS 59 (1984), §II.1, p. 113). These are the arithmetic facts behind the
normalization of the residue in `IsKPExceptionalResidue`: at an exceptional
point the completed L-function of a simple root is that of the idele norm,
while the other roots give characters of absolute value \(\|\cdot\|^{k}\),
\(k\ge 2\).

## Notation

For a root \((i,j)\), \(i\ne j\), and an idele \(x\), let \(m\) lie over the
diagonal matrix with \(x\) in position \(i\) and \(x^{-1}\) in position \(j\),
and let \(m'\) lie over the diagonal matrix with \(-1\) in position \(i\). The
root characters of `IsKPRootPowerHeckeCharacter` and the exceptionality
condition `IsKPAdelicExceptionalCharacter` both evaluate \(\omega\) at
\[
  Y = m^n\,[m,m']^{n(n-1)/2}.
\]
A real exponent \(\lambda\) of \(\omega\) (`IsKPEisensteinExponent`) means
\(|\omega(y)| = \prod_k \|t_k\|^{\lambda_k}\) for every \(y\) lying over the
diagonal matrix of \(t\). Here \(\|\cdot\|\) is the idele norm
`IdeleAbsoluteValue.full K`.

## Results for every quasicharacter

- `kpNumberFieldAdelicProjection_rootPower`: if \(m\) and \(m'\) lie over the
  diagonal matrices of \(a\) and \(b\), then \(Y\) lies over the diagonal
  matrix of \(a^n\). The diagonal torus is commutative, so the commutator
  maps to \(1\).
- `diagonalMatrixUnits_pow_mem_kpPowerCenterImage`: the diagonal matrix of an
  \(n\)-th power of a tuple of ideles lies in the image of
  \(\tilde H_{n,\mathbb A}\tilde Z_{\mathbb A}\).
- `rootPower_mem_kpPowerCenterPreimage`: hence \(Y\) lies in
  `kpPowerCenterPreimage D c`, for all lifts \(m\), \(m'\) as above.
- `prod_full_rpow_rootPower`: for the tuple
  \(t = (x\text{ at }i,\ x^{-1}\text{ at }j)^n\),
  \(\prod_k \|t_k\|^{\lambda_k} = \|x\|^{n(\lambda_i-\lambda_j)}\). The proof
  evaluates each factor with `Real.rpow_natCast`, `Real.rpow_mul` and
  `Real.rpow_neg` and multiplies the two nontrivial ones.
- `norm_apply_rootPower`: if \(\omega\) has real exponent \(\lambda\), then
  \(|\omega(Y)| = \|x\|^{n(\lambda_i-\lambda_j)}\).
- `IsKPRootPowerHeckeCharacter.norm_onIdeles`: the root character
  \(\chi\) of \((i,j)\), \(i\ne j\), satisfies
  \(|\chi(x)| = \|x\|^{n(\lambda_i-\lambda_j)}\) for every idele \(x\). The
  lifts \(m\), \(m'\) exist by `kpNumberFieldAdelicProjection_surjective`.

## Results at an exceptional quasicharacter

- `exists_full_ne_one`: some idele has norm different from \(1\). The proof
  takes the idele that is \(e\) at one infinite place \(v\) and \(1\)
  elsewhere: its norm is \(e^{m_v}\), where \(m_v\in\{1,2\}\) is the
  multiplicity of \(v\).
- `IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq_one`: if \(\omega\) is
  exceptional with real exponent \(\lambda\), then
  \(n(\lambda_i-\lambda_{i+1}) = 1\) for every simple root. For an idele
  \(x\) with \(\|x\|\ne 1\), exceptionality gives \(\omega(Y) = \|x\|\), and
  the previous section gives \(|\omega(Y)| = \|x\|^{n(\lambda_i-\lambda_{i+1})}\);
  comparing logarithms gives the claim.
- `IsKPAdelicExceptionalCharacter.natCast_mul_sub_eq`: hence
  \(n(\lambda_i-\lambda_j) = j-i\) for all \(i\le j\), by induction on
  \(j-i\).
- `IsKPAdelicExceptionalCharacter.norm_rootCharacter`: the root character of
  \((i,j)\), \(i<j\), has absolute value \(\|\cdot\|^{j-i}\).
- `IsKPAdelicExceptionalCharacter.rootCharacter_eq`: the root character of a
  simple root \((i,i+1)\) is the idele norm itself, since exceptionality
  states \(\omega(Y) = \|x\|\) and the root character is defined by
  \(\chi(x) = \omega(Y)\).

In particular, at an exceptional quasicharacter with real exponent, the exponents
\(\lambda_i\) form a decreasing arithmetic progression with step \(1/n\): \(\lambda\)
is \(\rho/n\) plus a multiple of \((1,\dots,1)\), where \(\rho\) is half the sum
of the positive roots. The module states only the differences
\(n(\lambda_i-\lambda_j)\).
