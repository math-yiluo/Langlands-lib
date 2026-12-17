# Surjectivity on components via connected families

`SubgroupFunctor.connectedFamilies` proves `ConnectedFamiliesStatement`.
Let \(i:H\to G\) represent the subgroup functor \(F\) and let
\(f:Z\to H\) be the given homomorphism. The proof tracks components in
\(H\) even though the chain hypothesis compares points in \(G(k)\).

## Lifting a chain

Over any field, `SubgroupFunctor.JoinedByFamilies.lift` starts with a point
\(x\in H(k)\) and a chain from \(i(x)\) to \(y\). It constructs a lift of
\(y\) in the component of \(x\). For the empty chain, \(x\) itself is the
required lift.

Suppose the preceding part of the chain ends at \(i(z)\), with \(z\) in
the component of \(x\). Write the last step as a family \(q\in F(T)\)
with marked points \(a,b\in T(k)\) and \(q(a)=i(z)\), \(q(b)=y\).
Since \(F=\operatorname{range}(i)\) on every test scheme, `mem_range`
gives a morphism \(w:T\to H\) with \(i\circ w=q\). Monicity of \(i\)
forces \(w(a)=z\). Preconnectedness of \(T\) makes the component classes
of \(a\) and \(b\) equal. Applying the map on components induced by
\(w\) shows that \(w(b)\) is the desired lift.

## Finding a preimage of a component

Fix a component \(c\) of \(H\). As \(k\) is algebraically closed and \(H\)
is locally of finite type over \(k\),
`IdentityComponent.pointComponent_surjective_of_isAlgClosed` supplies a
section \(s\) in \(c\). Precomposing with the structure map of the affine
test object for the algebra \(k\) gives \(x\in H(k)\) in the convention of
`Lie.AffinePoints`. This preserves the component because the structure map
sends the unique point of \(\operatorname{Spec} k\) to itself.

Apply the chain hypothesis to \(i(x)\in F(k)\). Its endpoint is
\(i(f(z))\) for some \(z\in Z(k)\) by `mem_range`. The lifting lemma
places a lift of that endpoint in \(c\), and monicity identifies the lift
with \(f(z)\). Thus the component of \(z\) maps to \(c\) under the map on
connected components of the underlying schemes.
