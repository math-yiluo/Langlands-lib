# Finite étale cohomology of proper schemes with constant ℤ/ℓ coefficients, ℓ invertible: proof

The module `Langlands.Cohomology.EtaleFiniteness.ConstantPrimeProof` proves the proposition
`Langlands.Cohomology.ProperConstantPrimeEtaleFinitenessStatement` of the module
`Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement`. Its theorem
`Langlands.Cohomology.properConstantPrimeEtaleFiniteness` has the statement's binders
(`{k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
[IsProper f] (ℓ : ℕ) [Fact ℓ.Prime]`), the single universe parameter `u`, and type
`ProperConstantPrimeEtaleFinitenessStatement f ℓ`, that is

`(ℓ : k) ≠ 0 → ∀ q : ℕ, Finite (Sheaf.H (X.constantZMod ℓ) q)`.

Its axioms, as reported by Lean's axiom inspection of the theorem, are `propext`,
`Classical.choice` and `Quot.sound`.

## Source

Michael Artin, SGA 4, Tome 3, Exposé XIV, *Théorème de finitude pour un morphisme propre;
dimension cohomologique des schémas algébriques affines*, Corollaire 1.2, printed p. 145
(PDF p. 148), in the 1973 original scan of SGA 4 Tome 3, Lecture Notes in Mathematics 305
(registered source ID `sga4-1973-tome3-deligne-xvii-original-scan`). The corollary states
that for \(X\) proper over the spectrum of a separably closed field \(k\) and \(F\) a
constructible torsion abelian sheaf on \(X\), every \(H^q(X, F)\) is finite. It is deduced
there from Théorème 1.1, the constructibility of the higher direct images \(R^q f_* F\) under
a proper morphism \(f\), applied to the structure morphism \(X \to \operatorname{Spec} k\).
The theorem of this module is the case \(F = \mathbb Z/\ell\), \(k\) algebraically closed,
\(\ell\) a prime invertible in \(k\); the page of
`Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement` explains how the proposition
specializes the corollary.

## The implemented proof

The proof follows the deduction of SGA 4 XIV: constructibility of the direct images to the
point, finiteness at a separably closed point, and the composition of direct images with
global sections. It is carried out for étale sheaves of modules over a finite ring with the
derived-category results of the pinned weil-conjectures package (commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`), and then transported to Mathlib's `Sheaf.H` of
the abelian sheaf `X.constantZMod ℓ`. All declarations named below under
`AlgebraicGeometry` come from that package.

1. **Coefficients.** Put \(\Lambda\) = `ULift.{u + 1} (ZMod ℓ)`, a finite commutative ring in
   `Type (u + 1)`, the universe of the module sheaves on `X.smallEtaleTopology`. The
   hypothesis `(ℓ : k) ≠ 0` gives `AlgebraicGeometry.HasInvertibleExponent Λ (Spec k)` with
   exponent \(\ell\): \(\ell = 0\) in \(\Lambda\) (checked through `ULift.ringEquiv` and
   `ZMod.natCast_self`), and \(\ell\) is a unit of \(\Gamma(\operatorname{Spec} k)\), being
   the image of the unit \(\ell \in k\) under the inverse of `Scheme.ΓSpecIso`.
2. **The constant sheaf.** Let `C` be the constant sheaf of \(\Lambda\)-modules with value
   \(\Lambda\) on the small étale site of \(X\), and `K` the object `C` placed in degree `0`
   of the derived category \(D(X_{\text{ét}}, \Lambda)\). The sheaf `C` is constructible
   (`AlgebraicGeometry.Etale.isConstructibleSheaf_constantSheaf_self`).
3. **Proper direct images.** `AlgebraicGeometry.Etale.hasConstructibleDirectImages_of_isProper`
   (module `WeilConjectures.SixFunctors.Etale.Derived.Finiteness.Proper`) says that for a
   finite ring killed by an integer invertible in \(k\), a proper morphism \(f : X \to S\) with
   \(S\) of finite type over \(k\) has constructible higher direct images \(R^q f_* F\) of
   constructible sheaves of modules. Applied with \(S = \operatorname{Spec} k\), the structure
   morphism of \(S\) the identity, and \(F\) = `C`, it shows that the homology sheaf
   \(H^q(Rf_* K)\) on \(\operatorname{Spec} k\) is constructible, hence a finite sheaf
   (`AlgebraicGeometry.Scheme.IsConstructibleSheaf.isFiniteSheaf`).
4. **The point.** An algebraically closed field is separably closed. On
   \(\operatorname{Spec} k\),
   `AlgebraicGeometry.Etale.moduleFinite_homology_rightDerivedGlobalSections_of_isSepClosed`
   (module `WeilConjectures.SixFunctors.Etale.Derived.Finiteness.SepClosedPoint`) shows that
   \(H^q(R\Gamma(\operatorname{Spec} k, Rf_* K))\) is a finite \(\Lambda\)-module, because the
   homology sheaf \(H^q(Rf_* K)\) is finite.
5. **Leray.** `AlgebraicGeometry.Etale.rightDerivedLowerStarCompGlobalSectionsIso` (module
   `WeilConjectures.SixFunctors.Etale.Derived.KunnethInputs.GlobalSections`) is the natural
   isomorphism \(R\Gamma(\operatorname{Spec} k, Rf_* -) \cong R\Gamma(X, -)\) on
   \(D(X_{\text{ét}}, \Lambda)\). Its \(q\)-th homology at `K` is a \(\Lambda\)-linear
   isomorphism onto `(Etale.cohomology (ModuleCat Λ) X q).obj K`, which is therefore a finite
   \(\Lambda\)-module (`Module.Finite.equiv_iff`), hence a finite set because \(\Lambda\) is
   finite (`Module.finite_of_finite`).
6. **From module sheaves to `Sheaf.H`.** Three comparisons identify this group with
   `Sheaf.H (X.constantZMod ℓ) q`:
   - `AlgebraicGeometry.Scheme.nonempty_etaleModuleCohomology_forgetIso`: the underlying
     abelian group of the cohomology of a sheaf of \(\Lambda\)-modules in degree `0` is the
     cohomology `Etale.cohomology AddCommGrpCat X q` of its underlying abelian sheaf;
   - `AlgebraicGeometry.Scheme.constantModuleSheafForgetIso`: the underlying abelian sheaf of
     `C` is the constant abelian sheaf with value the additive group of \(\Lambda\), which is
     `X.constantZMod ℓ`;
   - `AlgebraicGeometry.Scheme.nonempty_sheafH_extDerivedIso`: on abelian sheaves placed in
     degree `0`, `Etale.cohomology AddCommGrpCat X q` is isomorphic to Mathlib's functor
     `Sheaf.functorH X.smallEtaleTopology q`, whose value at a sheaf `F` is the group
     `Sheaf.H F q`.

   Their composite is an isomorphism of abelian groups between
   `Sheaf.H (X.constantZMod ℓ) q` and the finite group of step 5, so `Finite.of_equiv`
   concludes.

The module imports, besides the statement module, the weil-conjectures modules
`SixFunctors.Etale.Derived.Finiteness.Proper`, `SixFunctors.Etale.Derived.Finiteness.SepClosedPoint`,
`SixFunctors.Etale.Derived.Finiteness.AbelianConstant`, `SixFunctors.Etale.Derived.GlobalSections`,
`SixFunctors.Etale.Derived.KunnethInputs.GlobalSections`,
`AlgebraicGeometry.EtaleSheafHExtDerivedComparison`,
`AlgebraicGeometry.EtaleModuleCohomologyForget` and
`AlgebraicGeometry.Sites.ConstantModuleSheafForget` (each under the prefix `WeilConjectures`).
