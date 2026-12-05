# Regular elliptic approximation of elliptic semisimple points of the Harris group

This file proves that every elliptic semisimple point of the Harris similitude group
is a limit of regular semisimple elliptic points with the same multiplier. The group
\(G\) is the group of real points `AlgebraInvolution.Points σ ℝ` of the similitude
group of `D.rationalInvolution`. The matrices `pointMatrices D C γ τ`, one for each
real place \(\tau\) of \(E\), together with semisimplicity `IsSemisimple` and
ellipticity `IsElliptic`, are those of `Langlands.Shimura.PEL.HarrisKottwitzRealTests`.
`IsRegularSemisimple` is from `Langlands.Shimura.PEL.HarrisPseudoCoefficientStableOrbitalReduction`.
At the place \(\tau\) the matrix \(g_\tau\) of a point is a similitude of the
signature form \(J_\tau = J_{n, r_\tau}\), with \(r_\tau = n-1\) at the distinguished
place and \(r_\tau = n\) elsewhere. The point is elliptic when every eigenvalue
\(z\) of every \(g_\tau\) has \(|z|^2\) equal to the multiplier, and regular
semisimple when every \(g_\tau\) has \(n\) distinct eigenvalues.

The approximation is used for the limit at elliptic semisimple points in Kottwitz's
Lemma 3.1 (see `Langlands.Shimura.PEL.HarrisShelstadEllipticLimitReduction`). The
construction is elementary and comes from no particular source.

## Main results

- `exists_point_of_mul_involution_eq_one`: a family \(N = (N_\tau)\) of matrices
  with \(N\,s(N) = 1\) for the Harris archimedean involution \(s\)
  (`harrisArchimedeanInvolution`) is `pointMatrices D C x` for a real point \(x\) of
  multiplier \(1\). The point is the image of the unitary element
  \(e^{-1}(N)\) of \(\mathbb R \otimes_{\mathbb Q} A\), where \(e\) is
  `D.realMatrixEquiv C`, and `D.realMatrixEquiv_involution` turns the condition
  \(N\,s(N) = 1\) into unitarity.
- `exists_regular_elliptic_tendsto`: for an elliptic semisimple \(\gamma_0\) there
  is a sequence \(\gamma : \mathbb N \to G\) of regular semisimple elliptic points,
  each with the multiplier of \(\gamma_0\), such that \(\gamma_k \to \gamma_0\).

The private definition `phase t j` is \(e^{i t j}\) for \(j \in \{0, \dots, n-1\}\).
The private lemma `eventually_injective_mul_phase` shows that, for nonzero
\(d_0, \dots, d_{n-1}\), the numbers \(d_j e^{i t j}\) are pairwise distinct for all
small \(t > 0\). If \(d_j \neq d_k\), this holds near \(t = 0\) by continuity. If
\(d_j = d_k\) with \(j \neq k\), then \(e^{i t j} = e^{i t k}\) would force
\(t(j-k) \in 2\pi\mathbb Z\), which is impossible for \(0 < t < 1/(n+1)\).

## Proof of `exists_regular_elliptic_tendsto`

Let \(\nu\) be the multiplier of \(\gamma_0\). At each place, the matrix
\(g_\tau\) of \(\gamma_0\) satisfies \(g_\tau\,s(g_\tau) = \nu\)
(`pointMatrices_similitude`), is semisimple, and all its eigenvalues have
\(|z|^2 = \nu\). By `exists_signature_orthonormal_eigenbasis`
(`Langlands.Shimura.Unitary.SignatureEllipticEigenbasis`) there are \(U_\tau\) and
\(d_\tau\) with \(g_\tau U_\tau = U_\tau \operatorname{diag}(d_\tau)\) and
\(U_\tau^{*} J_\tau U_\tau = \operatorname{diag}(\pm1)\).

For real \(t\), put
\(P(t)_\tau = U_\tau \operatorname{diag}(e^{i t j})_j U_\tau^{-1}\). By
`signatureAdjoint_conj_diagonal` and `conj_diagonal_mul_conj_diagonal`,
\(P(t)\,s(P(t)) = 1\), \(P(t) P(-t) = 1\) and \(P(0) = 1\). Let \(x(t)\) be the
point of multiplier \(1\) with matrices \(P(t)\) given by
`exists_point_of_mul_involution_eq_one`. Then \(\gamma_0 x(t)\) has multiplier
\(\nu\), and its matrix at \(\tau\) is
\(U_\tau \operatorname{diag}(d_{\tau,j} e^{i t j}) U_\tau^{-1}\). Its eigenvalues
\(d_{\tau,j} e^{i t j}\) have \(|z|^2 = \nu\), so \(\gamma_0 x(t)\) is elliptic.
They are distinct for small \(t > 0\), and then \(\gamma_0 x(t)\) is regular
semisimple.

For continuity in \(t\), the proof uses the closed embedding
`isClosedEmbedding_realPointMatrixUnit` (`Langlands.Shimura.PEL.HarrisKottwitzMatrixRealization`).
It embeds \(G\) into the units of the product of the matrix families and
\(\mathbb R\), sending a point to its matrices and its multiplier. The image of
\(\gamma_0 x(t)\) is the image of \(\gamma_0\) times the unit
\(Q(t) = ((P(t), 1), (P(-t), 1))\), which depends continuously on \(t\). Hence
\(t \mapsto \gamma_0 x(t)\) is continuous, with value \(\gamma_0\) at \(t = 0\).
Choose \(N\) such that \(t = 1/(k+1)\) gives regular points for all \(k \geq N\).
The sequence is \(\gamma_k = \gamma_0\, x(1/(k+N+1))\).
