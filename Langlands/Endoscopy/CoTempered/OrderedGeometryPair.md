# Opposite positions from Levi images and projection kernels

`Langlands.Endoscopy.CoTempered.OrderedGeometryPairStatement` is an internal
geometric criterion for the opposite parabolic comparison in the application
of AGIKMS §6.5. It concerns the normalized induction models before comparison
of the intertwining operators.

Fix a rational realization of \(G\) with opposite data \(P\), common Levi
\(M\), and radicals \(U,\bar U\). Let \(e:G\to H\) be a topological group
isomorphism. Use packet parabolic models \(A\) in \(H\) and \(B\) in \(G\)
with Levi coordinates \(N,L\), respectively. Both models must admit a
`ParabolicModel.GenericModel`, which fixes their normalizing characters.

`OrderedGeometryPair.Matches` asks that a translated ambient identification
take the Levi onto the image of the model's section `lift`, and the radical
onto the ambient image of the kernel of `project`. Assume these two equalities
of subgroups for

* \(M,U\) and \(A\) under \(x\mapsto a\,e(x)\,a^{-1}\),
* \(M,\bar U\) and \(B\) under \(x\mapsto b\,x\,b^{-1}\).

There is then a position `D` for these models with `D.P = P`, source
translate \(a\), and target translate \(b\). This includes the parabolic,
projection and positive half-modulus identities of both `OrderedSections.Chart`
objects. On the common Levi the topological isomorphisms
\(m:M\to L\) and \(k:L\to N\) satisfy
\[
  A.\mathrm{lift}(k(m(x)))=a\,e(x)\,a^{-1},\qquad
  B.\mathrm{lift}(m(x))=b\,x\,b^{-1}
\]
in the respective ambient groups. The criterion assumes neither a comparison
of the coefficients nor any regularity of the operators.
