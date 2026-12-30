# Separating closed twisted orbits

The semisimple supports in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.5.1–2, pp. 119–122, motivate this
algebraic separation lemma. Closedness of each orbit is a hypothesis.

Let \(G\) be a connected reductive affine group scheme locally of finite
type over an algebraically closed field \(F\) of characteristic zero.
Fix an automorphism \(\alpha\). `ClosedOrbit` means that the orbit of
\(p\) under \(p\mapsto g^{-1}p\alpha(g)\) consists of the rational points
lying over a Zariski closed subset of the scheme. For two distinct such
orbits `exists_separating_trace` gives a twisted trace with respective
values zero and one at their representatives. Invariance extends these
values to the full orbits.

In an affine presentation \(\operatorname{Spec} B\simeq G\), `orbitIdeal`
is the intersection of the evaluation kernels along the orbit. Pulling
back a closed subset to the spectrum gives equations. At each rational
point the underlying prime consists of the functions evaluating to zero.
Thus every common zero of the orbit ideal belongs to the orbit when
`ClosedOrbit` holds.

If the two ideals had proper sum, a maximal ideal containing the sum
would give an \(F\)-point by the Nullstellensatz for the finite type
algebra \(B\). This point would lie on both orbits, contradicting their
distinctness. Write \(1=a+b\) with \(a\) in the first ideal and \(b\)
in the second. Then \(a\) has the desired two constant values. Applying
`exists_trace_of_regular` to the two representatives realizes them by
one twisted trace.
