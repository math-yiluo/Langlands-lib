# Unitary embeddings of regular twisted norms at nonsplit finite places

Let \(v\) be a nonsplit finite place of \(E\), \(R=E_v\), and \(L=F_w\) for the unique place \(w\) above \(v\). Let \(C\) be the regular norm centralizer and \(C_0\) the fixed field of its involution. The isomorphism `nonsplitRegularNormTensorEquiv` identifies \(L\otimes_E C_0\) with \(R\otimes_E C\). It uses the completed center isomorphism \(R\otimes_E F\cong L\) and `regularNormFixedFieldCMBaseChangeEquiv`. Under these identifications the involution conjugates the \(L\)-scalar and fixes the \(C_0\)-factor.

The theorem `hasRegularNormUnitaryEmbeddingAt_nonsplit` chooses a power basis for \(C_0/E\). Its dimension is \(\dim_F C\), which is the reduced degree of \(A\). The theorem `exists_powerBasis_unitaryRegularRepresentation` embeds \(L\otimes_E C_0\) in the matrix algebra with its maximal-Witt adjoint. The assumed `IsQuasiSplitAt` chart identifies this matrix algebra with \(R\otimes_E A\) and carries the adjoint to the scalar extension of the original involution. The composite embedding acts as prescribed on \(F\) since all three maps respect the CM scalar action.

## Origin

This is the nonsplit finite-place embedding in the local-to-global argument of `HarrisClozelRegularNormEmbeddings`. It combines the tensor decomposition there with `HarrisClozelPowerBasisHermitian` and the local chart of `HarrisClozelNonsplitPlaceMatching`.
