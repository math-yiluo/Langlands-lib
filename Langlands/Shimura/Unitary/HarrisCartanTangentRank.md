# The real dimension of the Harris regular centralizer

Complexification commutes with the kernel of the real adjoint defect. In the complex kernel, the real and imaginary parts lie in the real kernel because the adjoint defect intertwines the real form inclusion. Restricting the real form to these kernels identifies their respective real and complex dimensions.

The complex adjoint defect is the product of the defects at each real place. Each has an \(n\)-dimensional kernel at a regular point. Thus `harrisCartanTangentRank` gives real dimension \(n\) times the number of real places. An injective parametrization of this dimension whose tangent matrices commute with the Cartan point consequently parametrizes the entire centralizer. `exists_harrisConjugateCartanTangentEquiv` supplies that equivalence after conjugating the Cartan.
