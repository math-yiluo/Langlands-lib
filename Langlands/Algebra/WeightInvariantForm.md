# Bilinear forms adapted to a weight decomposition

Let \(L=\bigoplus_{a\in\Lambda}V_a\) be a vector space over a field \(K\), written as an internal
direct sum of subspaces indexed by an additive group \(\Lambda\) (`DirectSum.IsInternal V`).
Let \(D\) be a bilinear form on \(L\) that is orthogonal between pieces whose indices do not add
up to zero: \(D(V_a,V_b)=0\) whenever \(a+b\neq0\). Suppose further that every nonzero piece
other than \(V_0\) is indexed by an element of a set \(R\) (the roots) and that \(V_a\) is a
line for each \(a\in R\). This is the shape of the root-space decomposition of a split
reductive Lie algebra under its maximal torus, and of an invariant form on it. The module
shows that such a \(D\) is controlled by its restriction to \(V_0\) and by its values on each
pair of opposite root lines.

- `exists_smul_of_line`: in a line \(V_a\), every vector is a multiple of a fixed nonzero one.
- `eq_zero`: if for each \(a\in R\) some nonzero \(e\in V_a\) satisfies \(D(e,V_{-a})=0\), and
  \(D\) vanishes on \(V_0\times V_0\), then \(D=0\). By bilinearity it suffices to show
  \(D(V_a,V_b)=0\) for all \(a,b\) (induction over the supremum of the \(V_a\)). For
  \(a+b\neq0\) this is orthogonality; for \(b=-a\) either \(V_a=0\), or \(a=0\), or
  \(a\in R\), where every vector of \(V_a\) is a multiple of \(e\).
- `separatingLeft`: if for each \(a\in R\) there are \(e\in V_a\) and \(f\in V_{-a}\) with
  \(D(e,f)\neq0\), and \(D\) is separating on \(V_0\) (every \(x\in V_0\) with
  \(D(x,V_0)=0\) is zero), then \(D\) is left-separating. If \(D(x,\cdot)=0\), write
  \(x=\sum_ax_a\) with \(x_a\in V_a\). Against \(V_{-a}\) only the component \(x_a\) survives,
  so for \(a\in R\) the line \(V_a\) gives \(x_a=0\); hence \(x\in V_0\), and \(x=0\) by
  separation on \(V_0\).
- `nondegenerate_of_separatingLeft`: a symmetric left-separating form is nondegenerate.
