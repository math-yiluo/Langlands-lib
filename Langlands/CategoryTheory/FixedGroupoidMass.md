# Passing to a quotient before counting fixed objects

Let \(\pi:C\to D\) be full and essentially surjective between groupoids.
Suppose every `InertiaKernel` \(K_x\), consisting of the automorphisms
of \(x\) inducing the identity at \(\pi x\), is finite. Endofunctors
\(F,G\) of \(C,D\) are related by a natural isomorphism
\(e:G\pi\simeq\pi F\).

Use `IsoAlgebra F` for the groupoid of objects \(x\) with an isomorphism
\(s:Fx\to x\). Its arrows \(u:(x,s)\to(y,t)\) satisfy \(us=tF(u)\).
`IsoAlgebra.mapOfNatIso e` sends \((x,s)\) to \((\pi x,\pi(s)e_x)\).
`FixedGroupoidMassStatement` says that if `IsoAlgebra G` is finite in
the groupoid sense then so is `IsoAlgebra F`, and every invariant weight
on the former with values in a characteristic-zero field has the same
weighted cardinality after pullback to the latter.

This is a groupoid calculation motivated by the Deligne–Mumford case of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.1–3,
pp. 136–137. Forgetting an inner isomorphism in a transporter can change
the isomorphism classes of fixed objects. The assertion explains the
effect on a count with automorphism denominators.

For the derivation, represent each class of `IsoAlgebra G` by
\((\pi x,b)\) using essential surjectivity. Index a family in
`IsoAlgebra F` by all lifts of \(b e_x^{-1}\) to \(Fx\to x\).
There are \(|K_x|\) such lifts by fullness and postcomposition. Fullness
also lets one lift an isomorphism to a representative on underlying
objects and transport a fixed structure along it. Thus the family covers
all classes. From any one lift, each automorphism of \((\pi x,b)\) has
\(|K_x|\) underlying lifts \(u:x\to x\), each determining exactly one
target structure \(usF(u)^{-1}\) in the family. There are no arrows
between distinct blocks. In `PresentationStatement` the contribution
of this block is therefore
\[
 \frac{|K_x|\,a(\pi x,b)}
 {|K_x|\,|\operatorname{Aut}(\pi x,b)|}.
\]
Cancellation gives the desired equality, even if the kernel order
varies among the representatives.
