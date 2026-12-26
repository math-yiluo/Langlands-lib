# Three corrections on a reduction kernel

Let \(q:M\to N\) be a homomorphism of commutative groups and let \(r\) be an
action of a finite group \(G\) on \(M\) by endomorphisms preserving
\(U=\ker(q)\). The structure `Langlands.Ngo.Hitchin.TameInertia.Averaging`
records these action laws together with endomorphisms \(w_g\) of \(U\),
the weights, satisfying \(\prod_g w_g(x)=x\) and \(r_iw_g=w_{ig}r_i\) on
\(U\). The group law is written multiplicatively.

This is an internal algebraic device for the infinitesimal lifting
arguments of `TameInertiaAverageSmooth`. The three results below are the
usual averaging proofs that, in the presence of such weights, the groups
\(H^1(G,U)\), \(\hat H^0(G,U)\) and \(\hat H^{-1}(G,U)\) vanish. They are
stated in the form used for lifting points. On a square-zero kernel of a
ring with an element \(w\) of trace one, the intended weights multiply the
additive coordinate of the kernel by the translates \(g(w)\), as in
`TameInertiaUnitWeights`.

* `Averaging.fixed` starts with \(z\in M\) such that every
  \(d_g=r_g(z)/z\) belongs to \(U\). For \(p=\prod_g w_g(d_g)\), the cocycle
  equation \(d_{ig}=r_i(d_g)\,d_i\) gives \(r_i(p)=p/d_i\) after reindexing.
  Thus \(pz\) is fixed and has the same image as \(z\) under \(q\).
* `Averaging.norm` takes a fixed \(x\in U\) to \(w_1(x)\in U\), whose norm
  \(\prod_g r_g(w_1(x))=\prod_g w_g(x)\) is \(x\).
* `Averaging.differences` takes \(x\in U\) of norm one to the tuple
  \(y_g=w_1(r_{g^{-1}}(x))\) in \(U\). The product of the \(y_g\) is one by
  the norm condition. The product of the \(r_g(y_g)=w_g(x)\) is \(x\) by the
  two weight identities, so \(\prod_g r_g(y_g)/y_g=x\).
