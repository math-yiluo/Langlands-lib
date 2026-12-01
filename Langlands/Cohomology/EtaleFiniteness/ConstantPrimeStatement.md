# Finite étale cohomology of proper schemes with constant ℤ/ℓ coefficients

The module `Langlands.Cohomology.EtaleFiniteness.ConstantPrimeStatement` holds two
propositions, `ProperConstantPrimeEtaleFinitenessStatement` and
`ProperConstantCharEtaleFinitenessStatement`, in the namespace `Langlands.Cohomology`. Both are
cases of one theorem of SGA 4 for a single coefficient sheaf, the constant sheaf \(\mathbb Z/\ell\)
for a prime \(\ell\). The file states them and does not prove them.

## Source

Michael Artin, SGA 4, Tome 3, Exposé XIV, *Théorème de finitude pour un morphisme propre;
dimension cohomologique des schémas algébriques affines*, Corollaire 1.2, printed p. 145
(PDF p. 148). Registered source ID `sga4-1973-tome3-deligne-xvii-original-scan` (the 1973
original scan of SGA 4 Tome 3, Lecture Notes in Mathematics 305), SHA-256
`702fa23766ccec841d31ce0f21dfaacff8d8d31d4153de386587a27a4c01107a`.

> Corollaire 1.2. Soit X un schéma propre sur le spectre d'un corps séparablement clos k, et soit
> F un faisceau abélien de torsion constructible sur X. Alors les groupes H^q(X,F) sont finis
> pour chaque q ≥ 0.

The corollary is deduced there from Théorème 1.1: for a proper morphism \(f\) of finite
presentation and a constructible sheaf \(F\) of \(A\)-modules, \(A\) a left Noetherian
\(\mathbb Z/n\)-algebra, every \(R^qf_*F\) is constructible.

## The objects

- `X.constantZMod ℓ`, that is `AlgebraicGeometry.Scheme.constantZMod X ℓ`, is defined in the
  module `WeilConjectures.AlgebraicGeometry.Sites.Kummer` of the pinned weil-conjectures package
  (commit `a25955cde4f85f67bef3149a6efc3efe20c22132`). It is
  `(constantSheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift (ZMod ℓ)))`:
  the sheafification, for the étale topology on the category `X.Etale` of étale \(X\)-schemes,
  of the constant presheaf with value \(\mathbb Z/\ell\). For a scheme `X : Scheme.{u}` the
  category `X.Etale` lives in `Type (u + 1)` with morphisms in `Type u`, and the sheaf takes
  values in `AddCommGrpCat.{u + 1}`, abelian groups in the universe of the objects of the site.
  The value \(\mathbb Z/\ell\) is therefore lifted to `ULift (ZMod ℓ)`.
- `Sheaf.H F q` is Mathlib's sheaf cohomology (`Mathlib.CategoryTheory.Sites.SheafCohomology.Basic`):
  the group `Ext^q` in the abelian category of sheaves of abelian groups on the site, from the
  constant sheaf with value \(\mathbb Z\) (as `ULift ℤ`) to `F`. The identity of \(X\) is a terminal
  object of `X.Etale`, so morphisms from the constant sheaf \(\mathbb Z\) to `F` are the global
  sections of `F`; as the category of abelian sheaves has enough injectives, these `Ext` groups
  are the right derived functors of global sections, that is, the étale cohomology
  \(H^q(X_{\text{ét}}, F)\) of the corollary. The `Ext` groups come from Mathlib's
  instance `IsGrothendieckAbelian.hasExt`, so for the sheaf `X.constantZMod ℓ` the group
  `Sheaf.H (X.constantZMod ℓ) q` is a type in `Type (u + 1)`.
- `Finite` is Mathlib's finiteness of a type: the group has finitely many elements.

## The two statements

Both take a field `k : Type u` with `[IsAlgClosed k]`, a scheme `X : Scheme.{u}` and a morphism
`f : X ⟶ Spec (CommRingCat.of k)` with `[IsProper f]`.

- `ProperConstantPrimeEtaleFinitenessStatement f ℓ`, for `ℓ : ℕ` with `[Fact ℓ.Prime]`, is

  `(ℓ : k) ≠ 0 → ∀ q : ℕ, Finite (Sheaf.H (X.constantZMod ℓ) q)`.

  In a field, \(\ell \ne 0\) means that \(\ell\) is invertible, that is, \(\ell\) differs from the
  characteristic of \(k\).
- `ProperConstantCharEtaleFinitenessStatement f p`, for `p : ℕ` with `[Fact p.Prime]` and
  `[CharP k p]`, is

  `∀ q : ℕ, Finite (Sheaf.H (X.constantZMod p) q)`.

  Here \(p\) is the characteristic of \(k\).

For a prime \(\ell\) and a field \(k\), either \(\ell\) is nonzero in \(k\) or \(k\) has
characteristic \(\ell\), so the two statements together cover every prime.

## How each statement specializes Corollaire 1.2

- **Base.** The base is \(\operatorname{Spec} k\) with \(k\) algebraically closed, which is a
  special case of the corollary's separably closed field. The scheme \(X\) is proper over
  \(\operatorname{Spec} k\) through the given morphism `f`.
- **Coefficients.** The coefficient sheaf is the constant sheaf \(\mathbb Z/\ell\) rather than an
  arbitrary constructible torsion abelian sheaf. It is torsion, being killed by \(\ell\), and
  constructible, being constant with finite value on the Noetherian scheme \(X\) (a proper
  \(k\)-scheme is of finite type over \(k\)). So each statement is an instance of the corollary.
- **The two cases.** The case of \(\ell\) invertible in \(k\) and the case \(\ell = \operatorname{char} k\)
  are stated as two separate propositions. Corollaire 1.2 has no prime-to-the-characteristic
  condition: its torsion sheaves may have \(p\)-torsion for \(p = \operatorname{char} k\), and
  `ProperConstantCharEtaleFinitenessStatement` is the instance \(F = \mathbb Z/p\) of it.
  Remarque 1.3 on the same page notes that Théorème 1.1 fails for abelian sheaves without the
  properness condition, already for exactly this sheaf: take \(F = \mathbb Z/p\) with
  \(p = \operatorname{char} k\) on the affine line \(X = \mathbb A^1_k\), and for the morphism its
  inclusion into \(\mathbb P^1_k\) or its structure morphism \(X \to \operatorname{Spec} k\).

## Remarks on proofs

These remarks indicate possible routes and are not part of the statements.

- For \(\ell\) invertible in \(k\), the pinned weil-conjectures package has the proper base change
  and finiteness theorem `AlgebraicGeometry.Etale.isIso_homology_derivedBaseChangeMapPlus_of_isProper`
  (module `WeilConjectures.SixFunctors.Etale.Derived.Finiteness.Proper`), for constructible
  sheaves of modules over a finite ring killed by an integer invertible in the base field, with
  module sheaves valued in `ModuleCat.{u + 1}`. Applying it to \(X \to \operatorname{Spec} k\)
  requires a comparison between those module-sheaf cohomology groups and `Sheaf.H` of the
  abelian sheaf `X.constantZMod ℓ`.
- For \(\ell = p = \operatorname{char} k\), the package has the Artin–Schreier sequence
  \(0 \to \mathbb Z/p \to \mathbb G_a \xrightarrow{x \mapsto x^p - x} \mathbb G_a \to 0\) on the
  small étale site (`AlgebraicGeometry.Scheme.artinSchreierSequence_shortExact`, module
  `WeilConjectures.AlgebraicGeometry.Sites.ArtinSchreier`) and the Lang–Steinberg surjectivity of
  \(\varphi - 1\) for a \(p\)-linear endomorphism \(\varphi\) of a finite-dimensional vector space over an
  algebraically closed field, with finiteness of its fixed points
  (`LinearMap.Frobenius.surjective_sub_id`, `LinearMap.Frobenius.finite_fixedPoints`, module
  `WeilConjectures.LinearAlgebra.SemilinearFrobenius`). With the finite dimensionality of the
  coherent cohomology \(H^q(X, \mathcal O_X)\) of a proper \(k\)-scheme and its comparison with
  the étale cohomology of \(\mathbb G_a\), the long exact sequence then shows that each
  \(H^q(X_{\text{ét}}, \mathbb Z/p)\) is finite.
