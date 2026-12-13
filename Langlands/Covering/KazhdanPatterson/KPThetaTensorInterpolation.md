# Finite interpolation and descent to a tensor of quotients

`TensorInterpolation.Model` records the linear algebra of separating variables in a space
of sections. It abstracts the two operations used in expanding a section at a finite place,
namely evaluation at one point of the local group and insertion of a new local factor.
The tensor product and its actions on individual factors are those of `PiTensorProduct`
and `TensorIsotypy.slotRep` from `Langlands.Representation.FiniteTensorIsotypy`.

Write \(f(x,b)\) for evaluation of a vector of \(W\), with \(x\in\prod_i G_i\)
and \(b\in B\) standing for the remaining coordinates. Write \(p_i(x_i)\) for local
evaluation on \(P_i\). The model requires that evaluations separate vectors in \(W\),
that the replacements
\[
  f(x[i\mapsto q],b)\,p_i(x_i)
\]
are represented by vectors in \(W\), and that every submodule containing all such
replacements for a given \(f,i\) contains \(f\). This last condition is the span
form of a finite expansion.

## A single image

In `exists_tensor_image`, the index set is finite and the local evaluations turn
the given actions into right translation. Let \(q_i:P_i\to V_i\) be surjective
intertwiners. The map \(r:W\to Y\) has values in a specified submodule \(Z\).
On every linear family in \(W\) transforming like \(P_i\) in coordinate \(i\),
composition with \(r\) kills \(\ker q_i\) and intertwines the action with the
given action on \(Y\). Suppose the chosen vectors satisfy the mixed identity
\[
 f(x,b)g(z,d)=f(x,d)g(z,b)
\]
for every pair of chosen vectors and all evaluations. Then one linear map from
\(\bigotimes_i V_i\) into \(Y\) takes values in \(Z\), intertwines each factor
action, and contains the images under \(r\) of all the chosen vectors in its range.

If all chosen vectors vanish on every evaluation, the zero map works. Otherwise
fix \(f,z,d\) with \(f(z,d)\ne0\). Successive replacements and separation define
a multilinear map \(L\) by
\[
 (L(p))(x,b)=f(z,b)\prod_i p_i(x_i).
\]
Its partial linear maps satisfy the transformation hypothesis. Thus \(rL\) vanishes
when one entry is in the corresponding kernel. `descent` chooses linear right inverses
to the quotient maps, then changes one lift at a time to prove independence of lifts.
Tensor induction verifies the range and action assertions.

For each chosen \(g\), every full replacement of \(g\) with frozen coordinates \(x\)
and local factors \(p\) equals \(g(x,d)L(p)/f(z,d)\) by the mixed identity and
separation. Apply `mem_of_all_forms` to the inverse image under \(r\) of the tensor
map's range. Downward induction on the set of replaced coordinates uses the span
condition at each step and gives membership for \(g\) itself. The argument includes
the empty index set.
