# Injectivity of perverse specialization at the origin

`curvePerverseOriginSpecializationMono` proves
`CurvePerverseOriginSpecializationMonoStatement`. The proof uses the absence of punctual
subsheaves of the degree −1 cohomology sheaf of a perverse complex on a curve, as in Laumon
(1987), (2.2.1) and the proof of Lemme (2.2.1.1), and Beilinson–Bernstein–Deligne (1982),
(4.0.1)–(4.0.2).

Write \(i\) and \(j\) for the closed and generic immersions of the arithmetic origin trait,
and \(b\) for its structure map. Put \(F=\mathcal H^{-1}(K_T)\) and
\(N=\mathcal H^{-1}(Lb^*Li^*K_T)\), viewed as adic sheaves via
`adicSheafEquivCondensedMod`. Let \(f:N\to F\) be the map induced by specialization.
Exactness of pullback identifies \(N\) with the pullback of a constructible sheaf over the
closed field, so \(N\) is lisse. The pullback \(i^*f\) is an isomorphism by
`leftDerivedUpperStar_map_traitSpecializationMap`.

The kernel of \(j^*f\) is a lisse subsheaf of \(j^*N\). The origin trait has integrally closed
domain stalks because its ring is a discrete valuation ring and the affine stalks are
localizations. The extension and full-faithfulness results for lisse sheaves on this trait
extend the inclusion of the kernel to a map \(m:G\to N\) from a lisse sheaf. The unit
\(G\to j_*j^*G\) is an isomorphism. Its naturality and preservation of monomorphisms by
\(j_*\) imply that \(m\) is monic.

The generic restriction of \(fm\) is zero. `mono_originTraitGenericUnit` gives monicity of
the unit for \(F\) in the condensed module category. Transport through the adic equivalence
and naturality of the unit give \(fm=0\). Applying \(i^*\), the monomorphisms \(i^*f\)
and \(i^*m\) give \(i^*G=0\). A geometric stalk over the closed point therefore has rank
zero, which forces the lisse sheaf \(G\) on the irreducible trait to be zero. Thus
\(\ker(j^*f)=0\). Commutation of cohomology with exact pullback identifies this monomorphism
with the one in the statement.
