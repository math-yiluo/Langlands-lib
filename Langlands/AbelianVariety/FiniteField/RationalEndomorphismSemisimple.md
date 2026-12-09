# Rational endomorphisms of abelian varieties

The definition `schematicImageFactorization` bundles the schematic image of a homomorphism of abelian varieties over a field with its surjective projection and closed inclusion. The image is a smooth closed subgroup. Its properness follows from the closed immersion into the target. Its geometric connectedness follows from surjectivity of the image projection, which is proper and schematically dominant.

The retraction up to multiplication is the closed-subgroup form of Poincaré complete reducibility (Mumford, *Abelian Varieties*, §19, Theorem 1, p. 173). The proof uses the Mumford homomorphism of an ample line bundle on the ambient variety and composes its restriction with the dual of the inclusion. On the scheme kernel, pulling the universal Picard class back along the negative of the universal point gives zero. The ample line bundle argument in `SurjectiveHomQuasiSectionProof` forces the image of the kernel in the ambient variety to be finite. Since the kernel maps into the ambient variety by a closed immersion and is proper, it is finite over the field. A quasi-inverse to a Mumford isogeny on the subvariety then gives an endomorphism with finite kernel, whose quasi-inverse gives the retraction.

For a homomorphism \(f\), combine the quasi-section \(s\) of its image projection with the quasi-retraction \(r\) of its image inclusion. The composite \(g=r\gg s\) satisfies \(f\gg g\gg f=d f\), where \(d\) is the product of the two positive multiplication integers. Clearing denominators and rescaling \(g\) gives \(xyx=x\) in the rational endomorphism ring for every \(x\) and a suitable \(y\).

Tate uses semisimplicity of the rational endomorphism algebra in §2 of *Endomorphisms of Abelian Varieties over Finite Fields* (Invent. Math. 2, 1966, printed p. 138). Here `isSemisimpleRing_end0` derives it from the displayed generalized-inverse identity. Finite dimensionality over \(\mathbb Q\) makes the ring Artinian. If \(x\) belongs to its Jacobson radical, then \(yx\) is an idempotent in the radical. Nilpotence of the radical forces \(yx=0\), hence \(x=x(yx)=0\).

## Axiom check

```text
'_private.Langlands.AbelianVariety.FiniteField.RationalEndomorphismSemisimple.0.Langlands.AbelianScheme.isFinite_kernel_closed_mumford' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.exists_quasiRetraction_of_isClosedImmersion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.exists_comp_comp_eq_nsmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.RationalEndomorphismSemisimple.0.Langlands.AbelianScheme.endToEnd0_exists_mul_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.end0_exists_mul_mul_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.isSemisimpleRing_end0' depends on axioms: [propext, Classical.choice, Quot.sound]
```
