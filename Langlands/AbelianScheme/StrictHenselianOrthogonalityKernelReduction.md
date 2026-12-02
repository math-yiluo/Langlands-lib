# The kernel form of the orthogonality theorem from the semiabelian case

The module reduces the kernel form of Grothendieck's orthogonality theorem over a strictly
Henselian discrete valuation ring to its semiabelian case and four further statements. It
states the reduction as a `Prop` and proves it.

## Statement

`Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelReductionStatement` is the
implication

```
StrictHenselianSemiabelianOrthogonalityKernelStatement →
  TateInjectiveSemiabelianKernelStatement →
  JacobianQuotientStatement →
  JacobianPotentialSemiabelianStatement →
  NeronModelExistenceStatement →
  StrictHenselianOrthogonalityKernelStatement
```

(all at universe `u`). The hypotheses and the conclusion are the following propositions of the
Library.

- `StrictHenselianOrthogonalityKernelStatement` (module
  `Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement`), the conclusion: for
  every strictly Henselian discrete valuation ring `W` (`HenselianLocalRing W` and
  `IsSepClosed (ResidueField W)`) with fraction field `L`, every abelian scheme `A` over
  `Spec L` and every Néron model `N : NeronModel W L A`, `N.OrthogonalityKernel` holds. This
  predicate is the kernel form of SGA 7 I, Exposé IX, Théorème 2.4 b): for a prime `ℓ`
  invertible in `W`, a relative identity component `i : J ⟶ N.geometricSpecialFibre`, a
  homomorphism `q` from `J` to an abelian scheme `B` over `k = AlgebraicClosure
  (ResidueField W)` and a geometric point `s : Spec Ω ⟶ Spec L`, the rational Tate map of `q`
  kills the specialization `N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v` of every vector `v`
  of `V_ℓ(A)` fixed by the fundamental group of `L` at `s` and lying in its augmentation
  submodule `⨆ g, range (ρ g - 1)`.
- `StrictHenselianSemiabelianOrthogonalityKernelStatement` (module
  `Langlands.AbelianScheme.StrictHenselianSemiabelianOrthogonalityKernel`): the same
  conclusion for the Néron models with `N.HasGeometricSemiabelianReduction`, that is, with a
  relative identity component of the geometric special fibre that is an extension of an
  abelian scheme by a split torus.
- `TateInjectiveSemiabelianKernelStatement` (module
  `Langlands.AbelianScheme.TateInjectiveSemiabelianKernelStatement`): over an algebraically
  closed field `k` and for a prime `ℓ` nonzero in `k`, let `G` be a smooth, quasi-compact,
  connected commutative group scheme, `G'` a commutative group scheme with a split
  semiabelian presentation `P'` and `ψ : G ⟶ G'` a homomorphism injective on rational
  `ℓ`-adic Tate modules. Then for every homomorphism `q` from `G` to an abelian scheme, the
  rational Tate map of `q` vanishes on the kernel of the rational Tate map of `ψ` followed by
  the quotient map of `P'`. The base-change step of the proof assumes it.
- `JacobianQuotientStatement` (module `Langlands.AbelianScheme.JacobianQuotientStatement`):
  every abelian variety `A` over an infinite field is the target of a homomorphism `f : J ⟶ A`
  from the Jacobian `J` of a smooth proper geometrically connected curve `C` (given with a
  morphism having the Albanese property), with `f` surjective on underlying schemes.
- `JacobianPotentialSemiabelianStatement` (module
  `Langlands.AbelianScheme.JacobianPotentialSemiabelianStatement`): for such a Jacobian over
  the fraction field `L` of a discrete valuation ring `W`, there is a finite separable
  extension `L'` of `L` such that for every discrete valuation ring `W'` with fraction field
  `L'` and local homomorphism `W → W'` compatible with `L → L'`, the base change `J_{L'}` has a
  Néron model over `W'` with `HasGeometricSemiabelianReduction`.
- `NeronModelExistenceStatement` (module `Langlands.AbelianScheme.NeronModelExistenceStatement`):
  every abelian variety over the fraction field of a discrete valuation ring has a Néron model.

## Proof

`Langlands.AbelianScheme.strictHenselianOrthogonalityKernelReduction` proves the statement.
Let `W`, `L`, `A` and `N` be given.

1. The fraction field `L` of a discrete valuation ring is infinite
   (`infinite_of_isFractionRing_of_isDiscreteValuationRing`, module
   `Langlands.AbelianScheme.StrictHenselianPotentialSemiabelianCoverReduction`), so
   `JacobianQuotientStatement` gives a curve `C`, its Jacobian `J` with the Albanese morphism
   `F`, and a homomorphism `f : J ⟶ A` surjective on underlying schemes.
2. The Library theorem `surjectiveHomQuasiSection` (module
   `Langlands.AbelianScheme.SurjectiveHomQuasiSectionProof`) gives `g : A ⟶ J` and `n > 0`
   with `g ≫ f = n • 𝟙 A`.
3. `NeronModelExistenceStatement` gives a Néron model `NJ` of `J` over `W`. By
   `NeronModel.orthogonalityKernel_of_comp_eq_nsmul` (module
   `Langlands.AbelianScheme.OrthogonalityKernelQuasiSection`), applied to `NJ`, `N`, `f`, `g`,
   it suffices to prove `NJ.OrthogonalityKernel`.
4. `JacobianPotentialSemiabelianStatement`, applied to `C`, `J` and `F`, gives a finite
   separable extension `L'` of `L`. Let `W₁` be the integral closure of `W` in `L'`, with the
   algebra structure `W → L → L'` on `L'`. Since `W` is a Henselian discrete valuation ring
   and `L'/L` is finite, `W₁` is a Henselian discrete valuation ring with fraction field
   `L'`, `W → W₁` is a local homomorphism, the residue field extension is algebraic, and the
   residue field of `W₁` is separably closed as an algebraic extension of the separably
   closed residue field of `W` (the same construction appears in the Library proof
   `strictHenselianEchelonTwoInertiaReduction`). `JacobianPotentialSemiabelianStatement`, at
   `W' = W₁`, gives a Néron model `N'` of `J_{L'}` over `W₁` with
   `N'.HasGeometricSemiabelianReduction`.
5. `StrictHenselianSemiabelianOrthogonalityKernelStatement` over the strictly Henselian `W₁`
   gives `N'.OrthogonalityKernel`.
6. `NeronBaseChange.orthogonalityKernel_of_baseChange` (module
   `Langlands.AbelianScheme.NeronModelBaseChangeSpecialization`), with
   `TateInjectiveSemiabelianKernelStatement`, `NJ`, `N'` and the two facts of steps 4 and 5,
   gives `NJ.OrthogonalityKernel`.

## Mathematical origin

Théorème 2.4 of SGA 7 I, Exposé IX (Grothendieck, *Modèles de Néron et monodromie*; registered
transcription `grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, file
`SGA7-I-Expose-IX-section-2.html`) states the orthogonality theorem over a Henselian trait;
Grothendieck proves it with the canonical biextension of the identity components of the Néron
models of `A` and of its dual. This module does not follow that proof. Its route is derived:
it reduces the kernel form of part b) to the case of semiabelian reduction. It does not use the
potential semistable reduction of `A` itself (Théorème 3.6 of the same exposé, file
`SGA7-I-Expose-IX-section-3.html`). Instead it uses the potential semiabelian reduction of a
Jacobian covering `A`, which follows from the semistable reduction theorem for curves (Bosch,
Lütkebohmert and Raynaud, *Néron models*, §7.4 and §9.2). It combines this with the passage
from a Jacobian to its quotient through a quasi-section and with the descent of the kernel form
along the finite separable extension `L'/L`.
