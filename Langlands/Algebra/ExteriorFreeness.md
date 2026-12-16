# Direct summands and middle subquotients of free exterior modules

Write \(A=\bigwedge_F V\), where \(V\) is a finite-dimensional vector space
over a field \(F\). Let \(M\) be a free left \(A\)-module of finite dimension
over \(F\), with the scalar action induced by \(F\to A\). The field,
vector space and module have independent universes. There is no restriction on
the characteristic or lower bound on the dimensions.

`Langlands.Algebra.ExteriorFreenessStatement` is the conjunction of two
statements in `Langlands.Algebra`.

* `ExteriorSummandStatement` says that for complementary \(A\)-submodules
  \(N,P\) of \(M\), the module \(N\) is free over \(A\).
* `ExteriorSubquotientStatement` says that if \(K\le H\le M\) are
  \(A\)-submodules and \(K\) and \(M/H\) are free over \(A\), then
  \(H/K\) is free over \(A\). The expression `K.comap H.subtype` presents
  \(K\) inside \(H\).

## Relation to the support inequality

Ngô's proof of Proposition 7.4.10 ends with a filtration of fibre cohomology
\(0\subset H'\subset H''\subset H_{\rm tot}\). The exterior algebra is that
of the Tate module of the abelian quotient. The second statement extracts the
step with \((K,H,M)=(H',H'',H_{\rm tot})\). The first statement isolates
the local algebra argument about projective modules used there. It also
applies to a character summand once a projector commuting with the exterior
action has been constructed. These statements concern ordinary freeness of
the underlying modules. The construction of the action, a homogeneous basis
and the compatibility with character projectors are separate questions.

* Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
  111 (2010), Proposition 7.2.3 on p. 114, Proposition 7.4.10 on p. 121
  and the end of §7.7 on pp. 131–132.
  `ngo-2010-fundamental-lemma-published`, SHA-256
  `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
* Ngô, *Decomposition theorem and abelian fibration*, in *On the
  Stabilization of the Trace Formula*, vol. 1 (2011), Proposition 4 on
  p. 259 and the three-layer filtration on p. 261.
  `stabilization-trace-formula-2011-vol1`, SHA-256
  `df17819d08fa315f22eadec970923f62a3301080fbca37739a1a4fd457a8e44e`.
