# Descending a framed class from a cocycle on the disc

`exists_class_of_cocycle` treats the geometric part of descent for loop
classes. Write \(D=\operatorname{Spec} A[[t]]\), \(U=\operatorname{Spec}
B[[t]]\), and write \(W\) and \(V\) for their respective punctures. Suppose
\(U\to D\) comes from a faithfully flat map of power series rings induced by
a coefficient map \(A\to B\). Let \(H\) be the base change to \(D\) of the
given smooth affine group scheme. View the loop \(g\) as an \(H\)-point on
\(V\), and write \(j:V\to U\) and \(q:V\to W\) for the natural maps.

The additional datum is a cocycle \(\xi\) on \(U\to D\) with values in \(H\).
Its restriction must satisfy
\[
  \xi(ja,jb)=g(a)^{-1}g(b)
\]
for any two maps \(a,b:Z\to V\) over \(D\). The conclusion is that the
class represented by `ofLoop G g` comes from a framed class over \(A\).

## The torsor and its frame

`puncture_isPullback` identifies \(V\) with \(U\times_D W\) by checking
the preimage of the principal open where \(t\) is invertible. Both puncture
maps are open immersions by the localization description of Laurent series.
Thus \(q\) is flat and surjective by base change. It is quasi-compact as a
map of affine schemes, so it is an effective epimorphism.

`exists_torsor_frame` uses the affine fpqc quotient constructed in
`Langlands.GroupScheme.CocycleTorsor`. Its projection is smooth and
surjective and the action has invertible shear, giving a `FppfTorsor` \(P\).
The canonical section \(s\) on \(U\) satisfies
\(\xi(ja,jb)\cdot s(jb)=s(ja)\). Hence
\[
 g(a)\cdot s(ja)
 = g(a)\cdot\bigl((g(a)^{-1}g(b))\cdot s(jb)\bigr)
 = g(b)\cdot s(jb).
\]
By `CocycleTorsor.exists_desc`, \(g\cdot j^*s\) descends to a section
\(x\) of \(P\) on \(W\). This gives the framed object \((P,x)\) over \(A\).

## Comparing the pullback with the loop

Over \(U\), the section \(s\) gives the equivariant isomorphism from the
trivial torsor to the pullback of \(P\) by `FppfTorsor.ofSection`. The
comparison uses the canonical identification of the iterated base change of
the group with its direct base change. `compare_punctured_point` checks this
identification on points by projecting both sides back to the original
group. `compare_pointed_torsor` uses equivariance of the correspondence
between points on a pullback and points on the original torsor. Under this
correspondence the isomorphism takes the trivial torsor's frame \(g\) to
\(g\cdot j^*s=q^*x\). This is exactly the pulled-back frame by
`Framed.map_frame_fst`. The resulting `Framed.Rel` gives the claimed
equality in the quotient defining the Grassmannian.
