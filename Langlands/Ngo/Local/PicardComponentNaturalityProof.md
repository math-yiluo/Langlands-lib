# Proof of the point and Frobenius formulas

`Langlands.Ngo.Local.picardComponentNaturality` proves
`PicardComponentNaturalityStatement`. The argument combines the
cameral comparisons with the quotient construction in
`picardComponentTransport` for the geometric components of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.9.

Write \(H,B\) for the geometric Picard groups of \(J,G\), respectively.
The hypotheses give a continuous homomorphism \(p:H\to B\) whose
map \(g:X=\pi_0(H)\to Y=\pi_0(B)\) is surjective. The identification
\(e:X\simeq M\) with the cocharacter coinvariants satisfies
\(e u_0=f w_0\) on loops of \(J\). Here \(u_0\) takes the component
of the loop class and \(w_0\) takes its generic cameral point.
Exactness at \(X\) means that the central map \(e^{-1}c\) has
image \(\ker g\). Write \(d=e^{-1}a\) for the component map on
cocharacters, where \(a\) is the projection to \(M\).

## Change of point

Let \(m\) be the equivalence of cocharacter coinvariants supplied
by `CameralRelabelling`. Set \(e'=me\). The formula for generic
classes gives \(e'u_0=f'w_0\). Applying \(e'\) reduces the
desired identities on cocharacters and central classes to the
two corresponding formulas for \(m\). In particular the central
map into \(X\) is unchanged, so it still has image \(\ker g\).
Each geometric Picard point admits a loop representative by
`picardLoop_surjective`. Since the component projection is also
surjective, the values on loops determine \(e'\).

## Arithmetic action

The hypotheses supply maps \(S\) on generic points and \(R\) on
loops, with the semilinear evaluation formula for \(S\) and
\(w_0 R=S w_0\). `CameralFrobenius` provides a comparison \(E\) from the original
coinvariants to those for the subgroup \(N\) of the arithmetic
group. Transport the action of \(FN\) back along \(E\) to obtain
an automorphism \(m\) of \(M\). Applying \(E\) reduces
\(f w_0 R=m f w_0\) to the formula for \(S\). The same argument
for \(c\) uses the induced map \(Z\) on characters modulo the
root lattice and the base field map \(k\) on central components.
These are the two compatibilities in `picardComponentTransport`.
Thus the endomorphisms \(U,V\)
exist and agree with the indicated continuous maps on components
whenever such maps are given. The formula on \(X\) expresses
\(U\) as a conjugate of an automorphism.

The lemma `finite_central_kernel` embeds \(\ker g\) via \(e\)
in the torsion subgroup of the cocharacter coinvariants. Indeed,
exactness writes each kernel element as a central class and the
definition of `centreToCoinvariants` factors through this torsion
subgroup. It is finite because the cocharacter lattice is finitely
generated over \(\mathbb Z\) and so are its coinvariants.

By \(Vg=gU\), the restriction of \(U\) to this finite kernel
is an injective self-map and hence onto. In `quotient_bijective`,
if two images under \(V\) agree, \(U\) sends the quotient of
their lifts into \(\ker g\). This quotient belongs to \(\ker g\)
by surjectivity on the kernel and injectivity on \(X\). This
proves injectivity of \(V\). Surjectivity follows from that of
\(g\) and \(U\).

Finally, \(F^{-1}F'\in N\) gives equality in the quotient group.
Evaluating the quotient action on the image of a cocharacter \(n\)
gives \(U(d(n))=d(\tau(F')n)\) for every such \(F'\). Applying
\(g\) yields \(V(g(d(n)))=g(d(\tau(F')n))\).
