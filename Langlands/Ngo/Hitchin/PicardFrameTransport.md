# Transport of Picard frames

In the setting of `PicardFrameLoops`, let \(B,F\) be Picard torsors
on the curve family with sections \(w,v\) on the complement of the
marked fibres. Use the same coordinates, reference Higgs object,
stabilizer evaluation and reference sections for both tuples.
`frameLoops_eq_iff` says that their tuples are equal if and only if
there is a global torsor isomorphism \(f:B\to F\) carrying \(w\) to
\(v\) on the complement. This works over the given test algebra.

The categorical construction `DiscFrames.frameClassifier` starts with
an object equipped with an arrow from the reference to its open
restriction. It applies the patch equivalence under the reference,
separates the resulting patch into local modifications and takes the
given discrete classification. Separation is an equivalence because
assembly is an equivalence and `assembleSeparate` identifies assembly
followed by separation with the identity. Thus the composite is an
equivalence. Its values on two framed objects agree precisely when
there is a morphism of the framed objects. Indeed an equality gives
an arrow in the discrete category, which lifts by fullness. Conversely
every arrow maps to an equality. This proves `frameLabel_eq_iff`.

For torsors, `openFrameEquiv_map` verifies that the arrow obtained from
a section is natural under a global torsor morphism. Evaluate the
composite on the reference section and project to the original torsor.
The pullback projection commutes with the global morphism by
`Excision.pullbackFunctor_map_fst`, and `openFrameEquiv_eval` recovers
the section. Consequently the condition on the open identifications
is exactly transport of the specified sections. All torsor morphisms
are invertible.
