# Computing the twisted standard trace on a split

`mixedHeadTransfer` proves [MixedHeadTransferStatement](MixedHeadTransfer.md). The exact sequence in the proof of AGIKMS, [Lemma 7.6.1, p. 133](https://arxiv.org/pdf/2410.13504v3#page=133), has the diagonal term as kernel and the mixed term as quotient. The theorem isolates the trace calculation on two ordered factors. It assumes the sequence and matching tests in `ProductTests`, [MixedKernelStatement](MixedKernel.md) and the [principal character relation ECR1](../ECR/Relations.md) at the two changing keys and the common opposite key.

Write $Y_n$ and $Z_n$ for the stable values on the changing side of the two splits, evaluated at the connected tests from $h$ and $k$. Write $Y_{\bar n}$ and $Z_{\bar n}$ for the values on the opposite side. The quotient corresponds to $Y_n$ and the kernel to $Z_n$.

`PrincipalSequence.add` pulls the kernel representation back along the group isomorphism $e$ to the quotient group. Admissibility is preserved, so the second conclusion of `MixedKernelStatement` gives the middle trace as the sum of the kernel and quotient traces. The normalization identifies the kernel operator with the specified principal extension. By [twistedDistribution_comp_equiv](../../BaseChange/TwistedLocalGroupTransport.md) the kernel test becomes $f\circ e^{-1}$ and the measure becomes $e_*\mu$. The hypothesis `R.haar` identifies this measure with the prescribed Haar measure. Thus ECR1 on `P.kernel` and `P.quotient` gives

$$
  \operatorname{tr}_I(f)=\widetilde\Theta_Z(f\circ e^{-1})+\widetilde\Theta_Y(f)=Z_n+Y_n.
$$

On the opposite side, `common_eq` transports the second connected test along the equality of keys. Both connected tests match the same GL test `P.other`, so ECR1 gives $Z_{\bar n}=Y_{\bar n}$ even when the connected tests differ.

Finally `atKey_eq` uses `connectedValue_heq` to express each factor in the coordinates of its key. In `value_eq` the changing factor comes first, using commutativity when $n$ selects the negative side. Distributing the common factor now gives the two endoscopic values in the required order,

$$
  \operatorname{tr}_I(f)Y_{\bar n}=(Z_n+Y_n)Y_{\bar n}
   =Y_nY_{\bar n}+Z_nZ_{\bar n}.
$$
