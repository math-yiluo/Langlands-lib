# Pinned transport of the standard symplectic and odd orthogonal Levi parameters

The two `IsBCLeviParameter.pinned_transport` theorems, in `RealLevi`
and `ComplexClassical`, compare the parameter of a changed inducing
representation with transport in the standard representation of the
dual group. They concern the changes of Levi of AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
§1.7, with the block parameters of §2.5.

Assume a unitary Levi representation with an identified parameter
and a signed block map corresponding to the relative permutation.
Pull back along the inverse conjugation of the pinned representative
and twist by the imaginary determinant powers on the target blocks.
Then the resulting representation admits a parameter whose standard
matrix cocycle $\Psi$ is bounded and satisfies `BCTransport`. Explicitly,
if $\Phi$ is the original matrix cocycle and $N$ is `dualLift`, then
for one tuple $u$ of target GL matrices, at every Weil element $g$,
\[
   \Psi(g)=D_t(|g|)\,U\,N\Phi(g)N^{-1}U^{-1}.
\]
Here $U$ embeds $u$ with identity residual coordinate. The matrix
$D_t(r)$ is `bcTwistMatrix`, embedding the scalars $r^{it_j}$ with
identity residual coordinate. It commutes with every matrix in the
image of `bcDualMatrix`. The middle conjugation by $N$ is precisely
`Parameter.transport`. For the complex field both cocycles come from
the labelled homomorphisms by `IsBCLeviParameter.adjoint`.

The key calculation `bcDualMatrix_move` applies
`BC.ArchChart.conjugates` to the opposite family over the complex
numbers. The dual lift of the symplectic group is the odd orthogonal
lift and conversely. The residual action is unchanged under the
identification of ranks. The proof of `bcTransport_of_blocks` first
recovers membership of the residual matrix in the dual group from
membership of the whole matrix, using `leviHom_mem_points_iff`. It
then applies the calculation, separates the twist and the constant
conjugation by multiplicativity, and obtains the displayed identity.
The two applications use `IsBCLeviParameter.pinned` to identify the
actual target representation. `real_image` and `complex_image` from
`ArchimedeanPinnedImage` give the required common change of basis.
