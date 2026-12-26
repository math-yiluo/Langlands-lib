# The unramified diagram on geometric torus Lie algebras: proof

Module `Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferentialProof` proves
`Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferentialStatement` (module
`Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferential`) as the theorem
`Langlands.Endoscopy.Weighted.diagramUnramifiedDifferential`. The statement follows
Waldspurger, *A propos du lemme fondamental pondéré tordu*, §5.3, p. 151, where a
comparison on rational cocharacters is turned into an inverse on Lie algebras. The proof
below differentiates the character and cocharacter pairings, as that page describes, and
builds every field of `DiagramReferenceCoordinates.Differential P` explicitly
(`DiagramUnramifiedDifferentialProof.differential`).

Throughout, \(K\) is a field over \(F\), \(\Omega=F^{\mathrm{sep}}\), \(B\) is the
endoscopic torus `Q.pair.B`, \(W\) is the neutral fixed torus `Q.torus.W`, and
\(f=w\pi\) is `Q.torus.w ≫ Q.pair.π`. Write \(e\) for `C.endoscopic Q` and \(i\) for
`C.fixed Q`, and \(n\) for the period `P.n`.

## Tangent vectors of cocharacters (section `Torus`)

For a torus \(T\) over \(F\) with affine structure map:

- `tan y` is the tangent vector `Lie.cocharacterTangent y` of a cocharacter \(y\) of
  \(T_K\), moved to \(\operatorname{Lie}(T)(K)\) by `Lie.kernelBaseChangeEquiv`. It is
  additive in \(y\) (`cocharacterTangent_add`, `tanHom`), hence \(\mathbb Z\)-linear
  (`tanLinear`); `tanExt` is its \(K\)-linear extension
  \(K\otimes X_*(T_K)\to\operatorname{Lie}(T)(K)\) (`LinearMap.liftBaseChange`).
- `diagramGeometricDifferential K T χ` is \(K\)-linear (`dgdLinear`): additivity is
  `DiagramLieCoverTorus.coord_mul`, and scaling is `DiagramLieCoverTorus.coord_scale`
  with `Lie.kernelBaseChangeEquiv_scale` (`dgd_smul`).
- `dgd_tan`: \(d\chi(\mathrm{tan}\,y)=\langle\chi,y\rangle\), which is
  `Lie.characterValue_cocharacterTangent_snd`. By linearity and induction on tensors,
  `dgd_tanExt`: \(d\chi\circ\mathrm{tanExt}\) is the \(K\)-linear extension `pairExt χ`
  of the pairing with \(\chi\).
- `target_tan`: the differential of a morphism \(r:T\to U\) sends `tan u` to
  `tan (r_K ∘ u)`, from `Lie.kernelBaseChangeEquiv_target` and
  `Lie.cocharacterTangent_comp`.

## Differentials of composites (section `Target`)

`targetMapLinear_comp` is functoriality of `Lie.targetMapLinear`.
`targetMapLinear_nsmul` says the differential of multiplication by \(n\) on a commutative
group scheme is multiplication by \(n\): `GroupScheme.evalHom` is additive in the
morphism, and the identity morphism acts as the identity on Lie vectors.

## The fields of `Differential P` (section `Comparison`)

After base change to \(\Omega\), \(B\) and \(W\) are split
(`GaloisPinningData.isSplitTorus_separableClosure` with `Q.pair.maxB.1` and
`Q.torus.maximal.1`), so their integral pairings are perfect
(`IsSplitTorus.isPerfPair_latticePairing`).

- `endoChar`: `P.bijective` makes \(e\) a linear equivalence `endoEquiv`; `endoChar` is
  the composite of the perfect pairing of `A'`, the dual of `endoEquiv`, and the inverse of
  the perfect pairing of \(B_\Omega\). `endoChar_pair` is the field `pairB`.
- `fixedChar`: compose the pairing of `A` with precomposition by \(i\) and the inverse of the
  perfect pairing of \(W_\Omega\). `fixedChar_pair` is the field `pairW`.
- `tangent` (`tangentEquiv`): the inverse of the scalar extension `endoK` of `endoEquiv`,
  followed by `tanExt` for \(B\) over \(\Omega\). This map is bijective:
  - injective (`tanExtB_injective`): if `tanExt v = 0`, then for every \(\chi\in A'.X\),
    `toral_endoK` and `dgd_tanExt` give `diagramToralPoint A' Ω (endoK v) χ = 0`.
    `DiagramLieCoverLattice.toral_injective` then gives `endoK v = 0`;
  - surjective (`tanExtB_surjective`): the tangent vectors of cocharacters span the Lie
    algebra of a split torus (`Lie.span_cocharacterTangent`, through
    `Lie.kernelBaseChangeLinearEquiv`), and each lies in the range of `tanExt`.
- `inverse` (`inverseEquiv`): \(Y\mapsto n^{-1}\,dr(Y)\) for the morphism `P.R.r`, with
  inverse \(df\). The two composites are the identity by `targetMapLinear_comp`,
  `P.R.left` and `P.R.right` (\(f r\) and \(r f\) are multiplication by \(n\)),
  `targetMapLinear_nsmul`, and \(n\neq0\) in \(\Omega\) (`P.quotient.positive`).
  The field `forward` then holds by definition.
- `rational`: write a rational vector \(Y\) as \(df(P.R.j\,Y)\) (`P.R.forward`), move \(df\)
  across the scalar extension (`lieKernelTargetLinear_map`), and cancel it against `inverse`.
- `evalB`: `tangentEquiv_apply`, `dgd_tanExt`, and `toral_endoK`.
- `evalW`: fix a section \(J\) as in the statement. `P.normalized Ω` gives a section \(j\)
  with \(n\,j(1\otimes e\,u)=1\otimes i(r_*u)\). Since \(n\) is a unit in \(\Omega\), the
  section is unique: this is the clause `∃! j, IsDiagramInverse …` of
  `DiagramTorusStatement`, proved as `Langlands.Endoscopy.Weighted.diagramTorus` and applied to
  `P.quotient`. So \(J=j\). On \(1\otimes e\,u\), `tangent` gives `tan u`, `target_tan` and `dgd_tan`
  evaluate \(d(i^*\chi)\bigl(n^{-1}dr(\mathrm{tan}\,u)\bigr)\) as
  \(n^{-1}\langle\chi,i(r_*u)\rangle\), and this is the toral coordinate of \(J(1\otimes e\,u)\)
  (`DiagramLieCoverLattice.toral_tmul`). Because `P.bijective` makes every element of `A'.Y`
  of the form \(e\,u\), induction on tensors extends this to all of \(\Omega\otimes A'.Y\).

The main theorem packages `differential P` for every comparison \(P\).

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
