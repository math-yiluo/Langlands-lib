# Inputs of the Frobenius sequence of constructible sheaves

Module `Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceInputs`, namespace
`Langlands.Henniart.Laumon`. This module states three inputs of
`CondensedGeometricFiberFrobeniusSequenceStatement`
(`Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequence`) and does not prove
them. The third input (closed pushforward) is proved in
`Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforwardProof`.

## Setting

The notation is that of `CondensedGeometricFiberFrobeniusSequenceStatement`. \(k\) is a finite
field and \(f : X_0 \to \operatorname{Spec} k\) a morphism of schemes. \(p : \overline X \to X_0\)
is the projection of the geometric fibre (`f.geometricFiberProj`). On condensed
\(\Lambda\)-modules on the pro-étale sites, \(p^* \dashv p_*\) is the adjunction
`upperStarLowerStarAdjunction Λ p`. \(e\) is `geometricFiberProjLowerStarFrobeniusIso Λ f`, the
isomorphism \((\mathrm{Fr}^{-1})_* \circ p^* \cong p^*\).
\(J_0 = \texttt{geometricFiberWeilLowerStar}\ \Lambda\ f\) is condensed geometric-fibre
descent, with right adjoint \(G_0\) and adjunction `geometricFiberWeilLowerStarAdjunction Λ f`.
For a module \(M\) on \(X_0\), \(\psi_M\) is the Frobenius automorphism of \(p_* p^* M\).

## The property `condensedFrobeniusSequence`

- `frobeniusSequence_geometricFiberProj_iff`: for every commutative condensed ring \(\Lambda\),
  `IsoAlgebra.frobeniusSequence e (upperStarLowerStarAdjunction Λ p) M` (module
  `Langlands.CategoryTheory.IsoAlgebraFrobeniusSequence`) holds if and only if the following
  three conditions hold:
  1. `Langlands.Adjunction.unitIsoLocus (geometricFiberWeilLowerStarAdjunction Λ f) M`, that is,
     the unit \(M \to G_0(J_0 M)\) is an isomorphism;
  2. `IsoAlgebra.TransportAutSubIdEpi e (upperStarLowerStarAdjunction Λ p) (J₀ M)`, that is,
     \(\psi_M - 1\) is an epimorphism;
  3. `(lowerStar Λ p).rightAcyclic ((upperStar Λ p).obj M)`, that is, \(p^* M\) is
     \(p_*\)-acyclic.

  These are the three items of `CondensedGeometricFiberFrobeniusSequenceStatement`. The proof is
  `Iff.rfl`. By definition \(J_0\) is `IsoAlgebra.ofCompIso e`, as
  `geometricFiberWeilLowerStar_eq_ofCompIso` records by `rfl`. Also by definition, the
  adjunction is `IsoAlgebra.ofCompIsoAdjunction e (upperStarLowerStarAdjunction Λ p)`.
- `condensedFrobeniusSequence ℓ f` is an abbreviation for this property with
  \(\Lambda = \) `Profinite.padicAlgClRingObj ℓ`, the condensed ring of
  \(\overline{\mathbb Q}_\ell\). As an `ObjectProperty` of the category of module objects over
  \(\Lambda_{X_0}\), it inherits the instances of `frobeniusSequence`: it is closed under
  isomorphisms, contains the zero objects and is closed under extensions. So for an object `X`
  of `Over (Spec k)`, `condensedFrobeniusSequence ℓ X.hom M` is the conclusion of
  `CondensedGeometricFiberFrobeniusSequenceStatement` at \(M\).

## The three inputs

Each input quantifies, like `CondensedGeometricFiberFrobeniusSequenceStatement`, over a finite
field \(k\) (`[Field k] [Fintype k]`), a prime \(\ell\) with `ringChar k ≠ ℓ`, and an object `X`
of `Over (Spec k)` whose structure morphism is locally of finite type, quasi-compact and
separated. Write \(\Lambda\) for `Profinite.padicAlgClRingObj ℓ`.

- `CondensedFrobeniusSequenceLocallyFinitelyPresentedStatement`. Let \(M\) be a module object
  over \(\Lambda_{X}\) that is pro-étale locally finitely presented
  (`IsLocallyFinitelyPresented (condensedRingObj Λ X.left) M`). Then
  `condensedFrobeniusSequence ℓ X.hom M` holds.
- `CondensedFrobeniusSequenceOpenExtensionStatement`. Let \(U\) be an open of `X.left` and
  \(N\) a constructible module object over \(\Lambda_U\) (`IsConstructibleModuleObject`).
  Suppose `condensedFrobeniusSequence ℓ (U.ι ≫ X.hom) N` holds. Then
  `condensedFrobeniusSequence ℓ X.hom ((U.ι)_!open⟦Λ⟧.obj N)` holds for the extension by zero.
- `CondensedFrobeniusSequenceClosedPushforwardStatement`. Let \(i : Z \to\) `X.left` be a
  closed immersion and \(N\) a constructible module object over \(\Lambda_Z\). Suppose
  `condensedFrobeniusSequence ℓ (i ≫ X.hom) N` holds. Then
  `condensedFrobeniusSequence ℓ X.hom ((i)_*⟦Λ⟧.obj N)` holds.
- `CondensedGeometricFiberFrobeniusSequenceInputStatement` is the conjunction of the first two.

The module
`Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequenceReduction` proves that
this conjunction is equivalent to `CondensedGeometricFiberFrobeniusSequenceStatement`. It uses
the proof of the third input.

## Mathematical origin

Beilinson, Bernstein and Deligne, *Faisceaux pervers*, (5.1.2.3)–(5.1.2.4), printed pp. 123–124,
compute global continuous Galois cohomology on the cohomology groups of the geometric fibre.
In degrees zero and one it gives the invariants and coinvariants of geometric Frobenius,
a topological generator of \(\widehat{\mathbb Z}\). The coinvariants can be nonzero, for example
on a nonzero trivial representation. This computation motivates the local resolution in
`CondensedGeometricFiberFrobeniusSequenceStatement`.

For the first input, the heuristic model of \(p_*p^*M\) is the sheaf of continuous functions
\(\widehat{\mathbb Z} \to M\), with \(\psi_M\) acting by translation by the generator. The
input asks for the kernel and surjectivity of the difference map on this sheaf, together with
acyclicity of \(p^*M\) for \(p_*\). The other two inputs transfer these properties along
extension by zero and closed pushforward. These steps suffice because the dévissage builds
a constructible sheaf by finitely many extensions of such images of locally finitely presented
sheaves on locally closed strata.

The inputs are special cases of `CondensedGeometricFiberFrobeniusSequenceStatement`. For the
first two, the Reduction module proves this as well. So
`CondensedGeometricFiberFrobeniusSequenceInputStatement` holds exactly when that statement does.

## Lean form

Like `Langlands.Correspondence.Laumon.CondensedGeometricFiberFrobeniusSequence`, the module
removes the instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` from instance search.

`frobeniusSequence_geometricFiberProj_iff` is stated for an arbitrary commutative condensed ring
\(\Lambda\). The definitional unfolding behind its `Iff.rfl` is checked quickly by the kernel
for a variable \(\Lambda\). The same `Iff.rfl` stated directly for
\(\Lambda = \) `Profinite.padicAlgClRingObj ℓ` exceeds the kernel's default limit. Uses at that
\(\Lambda\) therefore instantiate the general lemma.

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
