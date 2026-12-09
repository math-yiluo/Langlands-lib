# Finite freeness of Hom over a field

`homFiniteFreeField` proves `HomFiniteFreeFieldStatement` for abelian schemes
over an arbitrary field. Multiplication by a positive integer is an isogeny
and is cancellable on morphisms out of its target. Applied to the source
abelian scheme, this proves injectivity of `homToHom0` by the description of
equality in the rationalization. The integral Hom group is therefore
torsion-free.

For \(n\) nonzero in the ground field,
`homTorsionRestriction_ker_algebraicClosure` identifies the kernel of
restriction to geometric \(n\)-torsion with \(n\operatorname{Hom}_k(A,B)\).
The torsion kernel is finite étale, so its geometric points detect vanishing
on the scheme kernel. The multiplication isogeny then factors the original
map by a homomorphism over the ground field. Conversely, multiplication
by \(n\) kills the level-\(n\) points. This is the divisibility step of
Tate's §1, Lemma 1, p. 135. The source and target torsion sets are finite,
so the Hom group modulo \(n\) is finite. The proof uses \(n=2\) if its
image in the field is nonzero and \(n=3\) otherwise.

For any finitely generated rational Hom subspace, its inverse image in
integral Hom is a finitely generated lattice. In positive source dimension
the proof uses ample bundles and the positive mixed Euler coefficient of
the pullback bundle. In dimension zero the Hom group is trivial. For a finite
independent family, the lattice attached to its rational span injects
modulo \(n\) into the full Hom group modulo \(n\), since the rational span is
closed under division by \(n\). The rank of the lattice is bounded by the
cardinality of its quotient by \(n\). Thus every finite subset of a rational
basis selected from integral Hom has a uniform cardinality bound. This makes
the rational span of integral Hom finitely generated and gives finite
generation of the full integral lattice. A finite torsion-free integer
module is free. This is the local lattice route of Mumford, *Abelian
Varieties*, §19, Theorem 3, applied directly over the ground field.

```text
'_private.Langlands.AbelianScheme.HomFiniteFreeFieldProof.0.Langlands.AbelianScheme.latticeModMap_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianScheme.HomFiniteFreeFieldProof.0.Langlands.AbelianScheme.finiteFree_of_finite_modN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianScheme.HomFiniteFreeFieldProof.0.Langlands.AbelianScheme.hom_nsmul_injective_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianScheme.HomFiniteFreeFieldProof.0.Langlands.AbelianScheme.homToHom0_injective_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianScheme.HomFiniteFreeFieldProof.0.Langlands.AbelianScheme.field_torsionUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.homTorsionRestriction_ker_algebraicClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianScheme.HomFiniteFreeFieldProof.0.Langlands.AbelianScheme.hom_modN_finite_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianScheme.HomFiniteFreeFieldProof.0.Langlands.AbelianScheme.homLocalLattice_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.homFiniteFreeField' depends on axioms: [propext, Classical.choice, Quot.sound]
```
