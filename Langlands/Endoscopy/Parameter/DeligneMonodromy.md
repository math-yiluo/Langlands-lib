# Monodromy from the Deligne factor

For a nonarchimedean `LRep` in `LocalGL`, `deligneMonodromy` is the
entrywise derivative at zero of the image of the upper unipotent
$u(z)=\left(\begin{smallmatrix}1&z\\0&1\end{smallmatrix}\right)$.
The factor is the one in the local Langlands group of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3, §§1.1 and 1.5. The construction here derives a nilpotent
operator directly from the algebraicity condition in that model. It uses
no further Arthur factor.

`hasDerivAt_rootAction` proves differentiability by induction on the
polynomials in the four entries. Differentiating an identity
$A\varphi(u(z))=\psi(u(cz))A$ gives $AN_\varphi=cN_\psi A$,
including for rectangular matrices. Taking $A=\varphi(w,\mathrm{diag}(a,a^{-1}))$
gives the scale $c=a^2$ by matrix multiplication.

For nilpotence take $a=2$ and $w=1$. If every power of $N_\varphi$ were
nonzero, conjugation by $A$ on the matrix space would have the infinitely
many distinct eigenvalues $4^k$, with eigenvectors $N_\varphi^k$.
This contradicts finite dimensionality. The argument also covers dimension zero.
