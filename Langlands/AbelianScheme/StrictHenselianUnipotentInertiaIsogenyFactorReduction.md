# Descent to an isogeny factor from a finite-kernel map to a semiabelian group

`Langlands.AbelianScheme.StrictHenselianUnipotentInertiaIsogenyFactorReductionStatement`
is the implication

- `FiniteKernelSplitSemiabelianStatement.{u}` (over an algebraically closed
  field, a smooth connected commutative algebraic group with a
  finite-kernel homomorphism to an extension of an abelian variety by a
  split torus is itself such an extension), and
- `StrictHenselianIsogenyFactorFiniteKernelStatement.{u}` (in the situation
  of the descent, the identity component of the geometric special fibre of
  the Néron model of `A` has such a finite-kernel homomorphism),

together imply `StrictHenselianUnipotentInertiaIsogenyFactorStatement.{u}`
(semiabelian reduction of `J` over a finite separable extension descends to
the isogeny factor `A` on which inertia acts unipotently), all at the same
universe `u`. The module proves it, as the theorem
`strictHenselianUnipotentInertiaIsogenyFactorReduction`.

## Proof of the reduction

Assume the two premises and take the data of
`StrictHenselianUnipotentInertiaIsogenyFactorStatement`: `W`, `L`, `A`, the
Néron model `N`, `ℓ`, the unipotence hypothesis, `J`, `f`, `i`, `n`, `L'`,
`W'`, the Néron model `N'` and `N'.HasGeometricSemiabelianReduction`. Write
`k̄ = AlgebraicClosure (ResidueField W)` and `G = N.geometricSpecialFibre`,
the base change of `N.group` along `geometricSpecialPoint W`.

1. *The fibre.* `N.group` is smooth, locally of finite type and
   quasi-compact over `W` (the fields `smooth`, `locallyOfFiniteType` and
   `quasiCompact` of `N.property`). Base change preserves these properties,
   and `G.X.hom` is by definition the second projection
   `pullback.snd N.group.X.hom (geometricSpecialPoint W)`, so `G` is
   smooth, locally of finite type and quasi-compact over `k̄`.
2. *The identity component.* `RelativeIdentityComponent.smoothExistence`
   (`Langlands/GroupScheme/RelativeIdentityComponent/SmoothExistenceProof.lean`)
   gives a group scheme `H` over `Spec k̄` and a homomorphism
   `j : H ⟶ G.toGrp` with `IsRelativeIdentityComponent G.toGrp j`, `H`
   smooth and geometrically connected over `k̄`.
3. *Commutativity.* The underlying morphism of `j` is a monomorphism
   (`IsRelativeIdentityComponent.mono_hom`), and `G` is commutative, so `H`
   is commutative (`GroupScheme.isCommMonObj_of_mono`). This makes `H` a
   `CommGroupScheme` `H'`, and `j` a homomorphism `j' : H' ⟶ G` of
   commutative group schemes with the same underlying homomorphism, so
   `j'` still represents the relative identity component.
4. *Finiteness and connectedness.* `G` is locally Noetherian, because it is
   locally of finite type over a field
   (`LocallyOfFiniteType.isLocallyNoetherian`), and its underlying space is
   compact, because it is quasi-compact over the one-point space `Spec k̄`.
   So `G` is a Noetherian scheme and its underlying space is Noetherian.
   The underlying map of `j` is an open immersion, hence an embedding, so
   the underlying space of `H` is Noetherian, and the structure morphism of
   `H` is quasi-compact (`quasiCompact_of_noetherianSpace_source`). Being
   geometrically connected over the one-point space `Spec k̄`, `H` is
   connected (`GeometricallyConnected.connectedSpace_of_subsingleton`).
5. *Conclusion.* The second premise, applied to the data and to `H'` and
   `j'`, gives a commutative group scheme `G'` over `Spec k̄` with a split
   semiabelian presentation and a homomorphism `φ : H' ⟶ G'` with finite
   kernel. The first premise, applied to `k̄`, `H'`, `G'` and `φ` (with the
   smoothness, quasi-compactness and connectedness of steps 2 and 4), gives
   a split semiabelian presentation of `H'`. The pair `(H', j')` and this
   presentation witness `N.HasGeometricSemiabelianReduction`.

## Relation to the sources

The reduction is internal to the Library: it separates the descent argument
recorded on the page of `StrictHenselianUnipotentInertiaIsogenyFactorStatement`
(after Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §7.3 and
§7.4, and SGA 7 I, Exposé IX, Corollaire 3.8) into its Néron-model part,
`StrictHenselianIsogenyFactorFiniteKernelStatement`, and its part on
algebraic groups over an algebraically closed field,
`FiniteKernelSplitSemiabelianStatement`. The glue proved here (existence,
commutativity, quasi-compactness and connectedness of the identity
component of the geometric special fibre) is standard and has no separate
source.
