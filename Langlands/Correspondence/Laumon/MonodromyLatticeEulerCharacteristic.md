# Euler characteristic of a monodromy-stable lattice and its reduction

`Langlands.Henniart.Laumon.monodromyLatticeEulerCharacteristic` proves
`Langlands.Henniart.Laumon.MonodromyLatticeEulerCharacteristicStatement` (module
`Langlands.Correspondence.Laumon.LatticeReductionModelInputs`) in its published universe. Its
input is a lisse \(\ell\)-adic sheaf `F` on a regular connected separated scheme `Y` of finite
type over a finite field `k`. It also takes a basis `b` of the stalk `F_t`, in which every `g`
in the fundamental group `π` acts by the image of an integral matrix `A g` over
\(\mathcal O_E\). Finally it takes a finite locally constant étale sheaf `G` of `Λ`-modules
with a basis `b₀` of `G_t`, in which `g` acts by `(A g).map φ`. The theorem concludes
\(\chi_c(Y_{\bar k}, G) = \chi_c(Y_{\bar k}, F)\).

## Proof

The proof follows the route of the target's page: an \(\mathcal O_E\)-lattice with the given
monodromy realizes both sheaves, and one integral complex on the geometric fibre computes both
Euler characteristics. The steps are as follows.

1. **Matrices on automorphisms of the fibre functor.** The isomorphism
   `PreGaloisCategory.toAutMulEquiv (fiber t) π` transports `A` to the matrices `R γ := A g`
   for `γ = toAut g`, indexed by `Aut (fiber t)`. The hypothesis on `b` becomes: each
   automorphism `γ` acts on `F_t` by the image of `R γ`.

2. **The integral lattice.** `exists_integralModel_of_monodromyMatrices`
   (`Langlands.Correspondence.Laumon.PrescribedIntegralLattice`) gives a locally free module
   object `M` over the condensed ring of integers of `E` on `Y`. Its rationalization `eM` is
   the condensed realization of `F`. It also gives a free frame `bM` of the pullback of `M` to
   the universal cover `U.proj t`, and continuous functions `s i j` on the double overlap with
   `s i j x = R (U.loop t x) j i`. These functions are the entries of the overlap transition of
   `bM`. The proof generalizes the universal cover system `Scheme.universalCovers Y Ω` to a
   variable `U`. The later arguments are then literally the cover appearing in the types of
   `bM`, `s` and the entry identities.

3. **The residue sheaf.** For the projection `U.proj t`, `exists_etale_latticeResidue`
   (`Langlands.Correspondence.Laumon.ResidueLatticeEtaleModel`) gives a finite locally constant
   étale sheaf `B` of modules over the residue field `κ` of \(\mathcal O_E\) (as
   `ResidueFieldCoeff ℓ E`). It also gives an isomorphism `eB` from the condensed realization of
   `B` to the residue reduction of `M`. `residue_latticeTransition_entry` computes the overlap
   transition entries of the reduced frame
   `extendScalarsCoverBasis (Profinite.padicIntegersRingObjToResidueField ℓ E) (U.proj t) bM`:
   they are the reductions of `s i j`. These reductions are the entries of the reduced matrices
   `Rκ γ := (R γ).map (residue map)` at the loop of each point.

4. **The monodromy of the residue sheaf.** `exists_basis_galoisRep_of_residueTransitions`
   (`Langlands.AlgebraicGeometry.FiniteResidueMonodromy`) turns these transition entries into
   a basis `c` of the stalk `B_t`. In `c` every `g ∈ π` acts by `Rκ (toAut g)`.

5. **Extension to `Λ` and identification with `G`.** Since `Λ` is a finite field, the kernel of
   `φ` is the maximal ideal of \(\mathcal O_E\). So `Λ` has characteristic `ℓ`
   (`charP_integersToFiniteField`), and `φ` factors through the residue field by
   `ρ := integralResidueCoefficientMap ℓ E φ : κ → Λ`. `exists_basis_galoisRep_scalarExtension`
   (`Langlands.AlgebraicGeometry.FiniteEtaleMonodromyScalarExtension`) makes the étale scalar
   extension of `B` along `ρ` finite locally constant. It gives a basis `c₁` of its stalk in
   which `g` acts by the matrix of `g` in `c`, with `ρ` applied entrywise. That matrix equals
   `(A g).map φ` by `integralResidueCoefficientMap_comp`, so it is the matrix of `g` on `G` in
   `b₀`. `iso_of_galoisRep_matrices_eq` then gives an isomorphism `eG` from the scalar extension
   of `B` to `G`.

6. **Derived comparisons.** `integralLatticeComplex` puts `M` in degree zero as a bounded
   constructible complex `T` over \(\mathcal O_E\). `integralLatticeRationalizationIso`
   identifies its rationalization with `lisseComplex ℓ Y F`, and
   `integralLatticeEtaleReductionIso` identifies its derived residue reduction with `B` in degree
   zero (`Langlands.Correspondence.Laumon.IntegralLatticeDerived`). The private definition
   `etaleFieldExtensionSingleIso` treats the field extension `ρ`. Scalar extension along it is
   exact (flat and finite-limit preserving), so its left derived functor on a sheaf in degree
   zero is its ordinary scalar extension in degree zero. The proof uses
   `Functor.leftDerivedFunctorIsoMapDerivedCategory` and
   `Functor.mapDerivedCategorySingleFunctor`. Composed with `eG`, this identifies the derived
   scalar extension of `B` with `G` in degree zero.

7. **The geometric fibre.** Pullback along the projection `Y.hom.geometricFiberProj` of the
   geometric fibre carries these three comparisons to the fibre. The pullbacks are
   `integralSchemeUpperStarRationalizationIso`, `integralSchemeUpperStarEtaleReductionIso` and
   `etaleModelUpperStarExtendScalarsIso`
   (`Langlands.Correspondence.Laumon.IntegralModelPullback`). Together they form
   `HasGeometricIntegralModel`, and `compactEulerCharacteristic_eq_of_geometricIntegralModel`
   (`Langlands.Correspondence.Laumon.GeometricLatticeEulerCharacteristic`) concludes. There a
   bounded finite free complex of \(\mathcal O_E\)-modules computes the compactly supported
   point object of the fibre. The rational and finite cochain models are its two scalar
   extensions. Both Euler characteristics equal the alternating sum of its free ranks.

The private lemma `integralResidueCoefficientMap_apply` evaluates
`integralResidueCoefficientMap_comp` at an integral element, which is how step 5 compares the
matrix entries.

## Sources

The paired page of the target, `LatticeReductionModelInputs.md`, gives the geometric statement
and its literature. The classification of finite locally constant sheaves on a connected scheme
by their stalk, as a continuous module over the fundamental group, is SGA 1, Exposé V, §7,
p. 115. That classification underlies the identification in step 5.
