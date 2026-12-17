# Geometric tests for the étale maps in the quotient construction

Write $\Omega=\bar k$. `Test k` is $\operatorname{Spec}\Omega$ over $k$.
The arguments use Mathlib's étale diagonal and the closed point results of
`Langlands.AlgebraicGeometry.AlgebraicSpace.FieldSchemePoints`.

## Detection on points

For a scheme locally of finite type over $k$, `closed_lift` extends a closed
point's finite residue field to $\Omega$. The resulting map of field spectra
is an epimorphism. If the source is étale over $k$, it is reduced and locally
Artinian. All its points are closed. Thus `etale_ext` checks equality of
maps out of that source on $\Omega$-points, using the residue-field criterion
`SurjectiveReducedEpi.ext_of_fromSpecResidueField_eq`.

For an étale morphism with target locally of finite type over $k$, surjectivity
on $\Omega$-points implies surjectivity on the scheme. The open image contains
every closed point, and each point specializes to a closed point. For a
bijection on $\Omega$-points, apply the same argument to the open diagonal.
It is surjective because two lifts of a geometric point coincide. The diagonal
is therefore an isomorphism. The morphism is a flat monomorphism locally of
finite presentation, hence an open immersion, and surjectivity gives `iso`.
This argument allows nilpotents in the source and target of the morphism.

## Translation and the orbit relation

For an étale $P$ with a map $u:P\to G$ and an open immersion $i:N\to G$,
`translate_etale` factors $(p,n)\mapsto u(p)i(n)$ through the open immersion
into $P\times G$, the shear isomorphism `DominantHomFlat.shearLeft` and
the étale projection to $G$.

`allFibres` starts with an invariant étale map $q:G\to Y$ and the translation
orbit description of the fibres on $\Omega$-points. Consider

$$ D\times G\longrightarrow G\times_Y G,\qquad (d,x)\longmapsto(x,dx). $$

This is an étale map. Indeed, its composite with the first projection is
étale since $D$ is étale, and the projection is étale by base change of $q$.
On $\Omega$-points it is surjective by the orbit hypothesis and injective by
cancellation and monicity of $D\to G$. The target is locally of finite type
over $k$. The criterion `iso` gives an inverse morphism. Applying this inverse
to an arbitrary pair of test points with equal image produces their actual
translation difference over the test itself.
