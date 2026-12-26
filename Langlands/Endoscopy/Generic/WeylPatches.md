# Nonzero integrated orbital tests near regular points

`WeylPatchesStatement` is a local lemma for the Fourier transfer used
in AGIKMS, *Local Intertwining Relations and Co-tempered A-packets of
Classical Groups*, Appendix D.3, pp. 184–185. It is derived from the
Weyl integration formula in `LieKernel.Analysis`. It supplies the
nonvanishing part of `RowPatches` when the stable parameters admit
suitable local separation.

Let \(Q\) satisfy `Kernel.IsKernel` on the Lie algebra of an affine
group scheme \(H\) locally of finite type over a nonarchimedean local
field of characteristic zero. Fix Cartan representatives \(E\), a
family of finite weighted orbital rows \(B\), a map \(p:\Omega\to I\)
into its index set and a measure \(m\) on \(\Omega\). Suppose for
every complex constant \(c\) and Schwartz–Bruhat test \(f\) that
whenever the absolutely convergent Cartan sum `Q.WeylSum` for
\(z\mapsto J_Q(z,f)c\) has value \(t\), we have
\[
 t = \int_\Omega c B_{p(w)}(f)\,dm(w).
\]
Here each row uses the normalized orbital integrals of \(Q\). This
hypothesis follows from the target part of `WeylRows.Disintegration`
for the ordinary rows by using constant weights.

For every regular \(z\) and every neighbourhood \(U\) of \(z\), there
is a Schwartz–Bruhat test supported in \(U\) with
\(\int_\Omega B_{p(w)}(f)\,dm(w)\ne 0\). No topology on \(\Omega\)
is needed for this conclusion.
