# The local Fourier transforms commute with unramified twists

Fix a finite field `k` and a prime `ℓ` different from its characteristic.
Laumon (1987) fixes a nontrivial additive character `ψ : k → ℚ̄_ℓ` ((0.2),
printed p. 134) and defines the three local Fourier transforms (Définition
(2.4.2.3), printed p. 163) as the degree-one stalks at the closed pair of the
vanishing cycles of the local kernels, one for each phase. In the Library these
stalks are `localFourierStalk ℓ ψ φ` (module `LocalFourier`), for
`φ : LocalFourierPhase`; their construction makes sense for every additive
character `ψ`, trivial or not. On a lisse input `V` at the origin the phase
`.zeroInfinity` gives `F^(0,∞')(V) = localFourierZeroInfinity ℓ ψ V`. The
arithmetic actions `localFourierStalkAction ℓ ψ φ S` are induced by a
compatible system `S : LocalFourierSystem k` of maps on the vanishing cycles;
such systems are a device of the Library's model, which realizes vanishing
cycles through chosen cones.

Henniart (1988), §4.3, printed p. 510, with a nontrivial additive character
of the residue field, observes that "from the geometric origin of `F`" the
transform `F = F^(0,∞')` is compatible with twisting by unramified `ℓ`-adic
characters of `K^×`; this is the property needed to make `F^(0,∞')` a
bijection of classes of representations compatible with unramified twists.
Henniart cites Laumon 2.5.2 and 3.6.3. Laumon (2.5.2), printed p. 165, is the
compatibility of the local transforms with base change `k → k₁`, an analogous
property; Laumon's §3.6 ends with (3.6.2), so the reference to 3.6.3 does not
match a numbered item of the paper.

The declaration of this file is a derived formulation of Henniart's statement
on the Library's raw stalks, broader in three respects: it is asserted for
every additive character `ψ` (including the trivial one), for each of the three
phases, and for the actions of every compatible system `S`. The mathematical
reason for this scope is given in the section "Scope" below.

## Statement

`LocalFourierUnramifiedTwistStatement` asserts: for every finite field `k`,
prime `ℓ` with `ringChar k ≠ ℓ`, additive character `ψ`, phase `φ`,
compatible system `S`, unramified `ℓ`-adic character
`χ ∈ ladicUnramifiedCharacters (LaurentSeries k) (SeparableClosure (LaurentSeries k)) ℓ`
and arithmetic lisse sheaf `V : LocalFourierEndLisse k ℓ .zero`, put

- `L = (unramifiedLine k ℓ χ).upperStar ℓ (puncturedEndToBase k .zero)`, the
  unramified line of `χ` on `Spec k` (module `UnramifiedLines`) pulled back
  to the punctured origin trait, and
- `W = fieldLisseTensor ℓ V L`, the lisse tensor product (module
  `FieldMonodromyTwist`).

Then there is an isomorphism of coefficient modules

`τ : localFourierStalk ℓ ψ φ (localFourierInput ℓ W) ≅ localFourierStalk ℓ ψ φ (localFourierInput ℓ V)`

such that for every `σ'` in `Gal(SeparableClosure (LaurentSeries k)/LaurentSeries k)`,
with `σ = completionRestriction k σ'` its restriction to the henselian end,

`τ (σ · x) = χ(σ') · σ · τ(x)`

for all `x`, where the actions are `localFourierStalkAction ℓ ψ φ S` on the
two inputs and `χ(σ')` acts through the constant-section ring homomorphism
`Profinite.PadicAlgCl.constRingHom ℓ`. The relation is written with
`IsTwistedIntertwining` (module `LocalFourierBaseChange`).

The statement asserts only the existence of `τ` for each `V`, not its
naturality in `V`.

## Scope

The cited sources state the case `φ = .zeroInfinity` with `ψ` nontrivial.
The broader quantifiers rest on the following facts.

- *All phases and all `ψ`.* An unramified character of `K` is the monodromy
  of a lisse line pulled back from `Spec k`. Each local kernel
  `localFourierKernel ℓ ψ φ` is built from operations over `Spec k`: extension
  by zero to the trait, pullback to the open `U_φ`, tensor product with the
  pulled-back Fourier kernel, and extension by zero to the product. By the
  projection formula each of these commutes with tensoring by the pullback of
  a line from `Spec k`, and so do the vanishing cycles and their stalks. None
  of this uses the phase or the nontriviality of `ψ`.
- *Every compatible system `S`.* In every phase the strict special
  restriction of the kernel has zero stalk at the closed pair
  (`isZero_localFourierKernel_specialStalk`, module
  `LocalFourierKernelSpecialStalk`). By `isIso_nearbyToVanishingStalk`
  (module `VanishingStalkFromNearby`) the nearby-to-vanishing arrow of the
  specialization triangle is then invertible on that stalk. Since the action
  maps of a compatible system are compatible with the specialization triangle,
  the stalk action of every compatible system is determined there by the same
  nearby-cycles action, so the relation does not depend on `S`.

The comparison at the level of the derived tensor product with the line is
`LocalFourierBaseLineTensorStatement`, described in the next section.

## Relation to the base-change statement

`LocalFourierBaseLineTensorStatement` (module `LocalFourierBaseChange`)
states the same compatibility at the level of the local kernels: for some
compatible system `T` depending on `χ`, the kernel of the derived tensor
product `localFourierInput ℓ V ⊗ L(puncturedEndToBase k .zero)^* (unramifiedLineComplex ℓ χ)`
is identified with the kernel of `localFourierInput ℓ V` tensored with the
line, and the induced map of stalks at the closed pair multiplies the
arithmetic action of `T` by `χ`. The present statement differs in two ways:
its input is the lisse tensor product `V ⊗ L`, whose input complex is
isomorphic to that derived tensor product because the line is locally free of
rank one (the degree-zero tensor comparison), and its actions are those of an
arbitrary compatible system `S`, which by the argument of the section "Scope"
(`isZero_localFourierKernel_specialStalk` with
`isIso_nearbyToVanishingStalk`) are determined by the same nearby-cycles
action as those of `T`.

## Use

With `S` fixed and `φ = .zeroInfinity`, the statement identifies the
monodromy of `F^(0,∞')(V ⊗ L)`, restricted along `completionRestriction`,
with the twist by `χ` of that of `F^(0,∞')(V)`. This is the twist clause of
`HasLocalFourierClassLaws` (module `LadicFourierLisseFunctor`) for the
functor built from `F^(0,∞')` on the simple lisse sheaves of `LaurentSeries k`.
This file states the property and does not prove it.

## Sources

- G. Henniart, *La conjecture de Langlands locale numérique pour GL(n)*,
  Ann. Sci. ENS (4) 21 (1988), §4.3, printed p. 510 (the compatibility
  with unramified twists).
- G. Laumon, *Transformation de Fourier, constantes d'équations
  fonctionnelles et conjecture de Weil*, Publ. Math. IHÉS 65 (1987), (0.2),
  printed p. 134 (the fixed nontrivial character), Définition (2.4.2.3),
  printed p. 163 (the local transforms), and (2.5.2), printed p. 165 (base
  change of the constants).
