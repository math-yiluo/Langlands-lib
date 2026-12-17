# Comparing dimensions via a common integral model

This is a general argument for the dimension subtraction in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, proof of Lemma 3.11.2,
p. 54. It works over an algebraically closed field \(K\).

`IndSchemePresentation.constantOnDomains_of_dim_le_zero` treats a
presentation by finite type stages with dimension at most zero. Each
stage is locally Artinian. Any point over an extension field lies over
a closed point and hence factors through its residue field \(K\).
The constancy criterion for integral affine tests then applies.

For smooth affine commutative groups \(J,H,N\) over \(K[[t]]\), let
\(J\xrightarrow{f} H\xrightarrow{g}N\) become isomorphisms over
\(K((t))\). Assume `PicardKernelStatement` and presentations of their
local Picard functors, with that of \(N\) of finite type at each stage
and of dimension at most zero. `dim_eq_lieColength` applies the kernel
dimension comparison to \(g\), using constancy of the target and the
field coset description of the source. It identifies the dimension
of the Picard functor of \(H\) with the Lie colength of \(g\).

`lieColength_of_dim` applies the same argument to \(g f\). If the two
source dimensions are \(n+r\) and \(n\), additivity of Lie colength and
cancellation of the finite summand \(n\) give colength \(r\) for \(f\).
