# The covering trace with fixed finite coordinates

`ArchBlockValue` specifies the archimedean trace used when comparing a covering summand with its local factors in the setting of Flicker and Kazhdan (1986, §20). It requires an irreducible invariant subspace for the pure archimedean subgroup in the summand, fixed by the level families away from some finite set. The prescribed complex number must be the `HasKPArchBlockTrace` value there for the given Haar measure and tensor.

`exists_blockScale` specializes `exists_kpSummandCompressionScale` to the number field data of `KPTraceCoverData`. Fix the finite block and its charts, the measures, the split normalization, the compatible central characters and a rational central cutoff. Suppose all remaining finite levels are compact open. There is a nonzero number $b$ such that the diagonal trace weight of any summand satisfying the central action and outside line hypotheses is

$$
b\,(a\,u),
$$

when the block distribution product is $a$ and `ArchBlockValue` holds with value $u$. The tensor must have the given unit behavior outside the block and its integral must represent the operator as in `kpTraceTensorOperator`. The same $b$ works across these tensors, finite invariant quotient measures, summands and index sets containing the summand.

The proof equips the compact product of outside levels with probability Haar measure. It uses the zero test to specify the central measure before the tensor varies. The actual central test then has the same measure. `DistributionBlock.models` supplies the finite tests and representations, and `HasKPCentralAction.quotient` gives the central character on the split quotient. The compression theorem applies with the integral in the tensor operator hypothesis. The existence of the archimedean trace remains a hypothesis here.
