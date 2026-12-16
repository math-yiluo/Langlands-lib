# Equivariant generators in the exterior algebra case

`Langlands.Algebra.ExteriorMonodromyStatement` specializes the
representation argument of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Lemma 7.4.11, printed pp. 121–122, to the exterior algebra used
in Proposition 7.7.4, printed p. 130.

Let \(G\) act linearly on a finite-dimensional \(F\)-space \(V\) and
on a graded space \(M=\bigoplus_{k\in\mathbb Z} M_k\). Each \(M_k\)
is a semisimple subrepresentation. Assume that \(M\) is free over
\(A=\Lambda_F V\), with compatible \(F\)-action. The hypotheses on
exterior multiplication involve only the generators. Each \(v\in V\)
sends \(M_k\) into \(M_{k-1}\), and \(g(vx)=(gv)(gx)\).

There is a homogeneous subrepresentation \(E\subseteq M\) such that
multiplication
\[
 A\otimes_F E \longrightarrow M,\qquad a\otimes x\longmapsto ax
\]
is an \(A\)-linear isomorphism. It intertwines the diagonal action of
\(G\) on the source with that on \(M\), using the exterior algebra map
induced by the action on \(V\). The span of the simple tensors with
\(a\in\bigwedge^p V\) and \(x\in E\cap M_j\) for \(j-p=k\) maps onto
\(M_k\). In particular the grading on the exterior algebra assigns
degree \(-p\) to its \(p\)-th exterior power.

Here monodromy is expressed by representations of an abstract group.
In the intended application the input module is a fibre of a local
system. The statement concerns that representation and does not
assert a comparison between local systems and representations or
any continuity property.
