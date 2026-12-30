# Uniform product expansions on fibres

The ordinary character calculation in `ProductDensity` uses a finite
sum of products with one length for all base points. This auxiliary
linear algebra for Arthur, *A stable trace formula I*, §3, pp. 38–39
and §6, pp. 88–89 supplies such expansions from one-variable data.

Let \(f(x,y)\) have a base variable \(x\) and finitely many coordinates
\(y_v\in Y_v\). A `FibreSlices` description consists of finite-dimensional
complex parameter spaces \(E_v\) and linear maps
\(A_{x,v}:E_v\to C(Y_v,\mathbb C)\). For every fixed \(x\) and all
values of the other coordinates, the slice in \(y_v\) must belong to the
image of \(A_{x,v}\). `sum` combines finitely many such descriptions by
taking products of parameter spaces and adding the evaluations.

At each \(x\), `lift` applies `exists_tensor_of_finiteDimensional_slices`
to the images in the spaces of scalar functions. Induction on the
resulting tensor lifts the pure factors back through the parameter maps.
This allows kernels of the maps to vary with \(x\). `expansion` uses the
tensor product basis of the fixed spaces, enumerated by a finite ordinal,
to obtain
\[
 f(x,y)=\sum_{i=1}^{\prod_v \dim E_v} w_i(x)\prod_v c_{i,v}(x)(y_v).
\]
Here `factor` evaluates a local basis vector under \(A_{x,v}\). Continuity
is required only in the individual coordinates. The weights need not be
unique and this argument does not establish their measurability in \(x\).
