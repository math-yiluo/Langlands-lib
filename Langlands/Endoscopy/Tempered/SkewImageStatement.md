# The positive part of a skew grading

`Langlands.Endoscopy.Tempered.SkewImageStatement` is a linear algebra
criterion for constructing the commutator directions used in the local
expansion argument for AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix D.4, pp. 188–189.
Its origin is the weight decomposition of the adjoint action of a
grading operator.

Over a field \(F\) of characteristic zero, let \(b,x,h\) be square
matrices of the same finite size. Assume \(b\) is invertible and \(h\)
is skew for \(B(u,v)=u^t b v\), so \(h^t b+b h=0\). Write \(W_i\) for
the eigenspace of \(h\) with eigenvalue \(i\in\mathbb Z\). Assume that
these eigenspaces span the entire space. Suppose every skew \(z\)
with \([h,z]=d z\) for a positive integer \(d\) is \([x,y]\) for
some skew \(y\).

Then any skew \(z\) such that
\[
   B(u,zv)=0\qquad (u\in W_i,\ v\in W_j,\ i+j\ge0)
\]
is also \([x,y]\) for some skew \(y\). The statement uses only the
given lifting hypothesis on \(x\).
