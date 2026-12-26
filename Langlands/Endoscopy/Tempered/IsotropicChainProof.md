# Straightening an isotropic chain one coordinate at a time

`Langlands.Endoscopy.Tempered.isotropicChain` proves
`IsotropicChainStatement`. The page of that statement explains the
hypotheses. The proof is linear algebra in the coordinates of
`IsotropicFlagCoordinates`. Its auxiliary definitions and lemmas are
private and live in the namespace `IsotropicChain`.

Write \(E_m\) for the coordinate subspace `front F N m` of vectors whose
coordinates with index at least \(m\) vanish. For \(g\in G\) and a subspace
\(P\), write \(gP\) for `image C g P`, the image of \(P\) under the matrix
\(\rho(g)\). Write \(e_j\) for the \(j\)-th standard vector and \(\bar\jmath\)
for the paired index \(N-1-j\).

## Elementary facts

- `image_mul`: \((gk)P=g(kP)\), since \(\rho\) is a homomorphism.
- `image_iso`: if \(P\) is totally isotropic then so is \(gP\), because
  \(\rho(g)\) preserves \(B\) (the field `invariant`).
- `image_front`: if \(\rho(g)\) lies in `initialFlag F N m` and
  \(l\le m\), then \(gE_l=E_l\). The element and its inverse both map
  \(E_l\) into itself by `initialFlag_mulVec`.
- `extra`: let \(m\le r\), and let \(P\) be totally isotropic with
  \(E_m\subsetneq P\). Then \(P\) contains a nonzero vector \(z\) with
  \(z_j=z_{\bar\jmath}=0\) for every \(j<m\). Take \(x\in P\setminus E_m\)
  and let \(y\) keep the first \(m\) coordinates of \(x\) and set the
  others to zero. Then \(y\in E_m\subseteq P\). The vector \(z=x-y\) lies
  in \(P\). It is nonzero because \(x\notin E_m\), and \(z_j=0\) for
  \(j<m\). For \(j<m\le r\) the vector \(e_j\) lies in \(E_m\subseteq P\).
  Total isotropy gives \(B(e_j,z)=0\), and the field `axis` turns this
  into \(z_{\bar\jmath}=0\).

## Reduction of a minimal remaining member

`increase`: let \(m<r\), let \(P\) be totally isotropic with
\(E_m\subsetneq P\), and assume `C.ReducesLines K`. Then some \(a\in K\)
has \(\rho(a)\) in `initialFlag F N m` and satisfies
\(E_{m+1}\subseteq aP\).

Take \(z\) from `extra`. It is nonzero and isotropic, and its first \(m\)
pairs of coordinates vanish. Line reduction at the index \(m\) gives
\(a\in K\) with \(\rho(a)\) in `initialFlag F N m`, such that \(w=\rho(a)z\)
has zero coordinates beyond \(m\). Suppose \(w_m=0\). Then \(w\in E_m\),
so \(z=\rho(a)^{-1}w\in E_m\), since the inverse also preserves \(E_m\).
With the vanishing of the first \(m\) coordinates this gives \(z=0\),
which is false. Hence \(w_m\neq0\). Also \(E_m=aE_m\subseteq aP\) by
`image_front`. For \(y\in E_{m+1}\), the vector \(y-(y_m/w_m)\,w\)
lies in \(E_m\subseteq aP\). Since \(w\in aP\), so does \(y\).

## The induction

`progress` proves by induction on \(m\le r\) that a single \(k\in K\)
has the following property. For every index \(i\), either
\(kS_i=E_l\) for some \(l\le m\), or \(E_m\subsetneq kS_i\).

For \(m=0\) take \(k=1\). Every subspace contains \(E_0=0\), so it is
either equal to \(E_0\) or contains it strictly.

For the step from \(m\) to \(m+1\), take \(k\) given for \(m\). If no
index has \(E_m\subsetneq kS_i\), every \(kS_i\) is already some \(E_l\)
with \(l\le m\), and \(k\) works for \(m+1\). Otherwise choose such an
index \(i\) with \(\dim S_i\) least, using
`exists_minimalFor_of_wellFoundedLT`. The subspace \(kS_i\) is totally
isotropic by `image_iso`. Let \(a\) be given by `increase` for
\(P=kS_i\), and use \(ak\). Take any index \(j\).

- If \(kS_j=E_l\) with \(l\le m\), then \(akS_j=aE_l=E_l\) by
  `image_front`.
- Otherwise \(E_m\subsetneq kS_j\). Then \(S_i\subseteq S_j\). Indeed,
  the members are comparable. If \(S_j\subseteq S_i\), minimality gives
  \(\dim S_i\le\dim S_j\), and the finite dimension of \(F^N\) forces
  \(S_j=S_i\). Hence
  \(E_{m+1}\subseteq akS_i\subseteq akS_j\), and \(akS_j\) is either
  \(E_{m+1}\) or contains it strictly.

## The anisotropic middle and the conclusion

`isotropicChain` applies `progress` with \(m=r\) to obtain \(k\). Fix an
index \(i\). Suppose \(E_r\subsetneq kS_i\). The subspace \(kS_i\) is
totally isotropic, so `extra` with \(m=r\) gives a nonzero
\(z\in kS_i\). Its outer \(r\) pairs of coordinates vanish and
\(B(z,z)=0\). This contradicts the anisotropy hypothesis on the middle
subspace. So \(kS_i=E_m\) for some \(m\le r\).

It remains to show \(x\in S_i\) if and only if \(\rho(k)x\in E_m\). If
\(x\in S_i\) then \(\rho(k)x\in kS_i=E_m\). Conversely, if
\(\rho(k)x=\rho(k)y\) with \(y\in S_i\), multiplying by \(\rho(k)^{-1}\)
gives \(x=y\).
