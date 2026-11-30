# Three steps of Raynaud's proof of the finite-coefficient Euler characteristic formula

The last clause of `TorsionEulerPoincareStatement` in [`EulerPoincare`](EulerPoincare.md) is
the Grothendieck–Ogg–Shafarevich formula with finite coefficients: let `X` be a proper smooth
integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `Λ` a finite field whose
characteristic `ℓ` differs from the characteristic `p` of `k`, and `F` a finite locally constant
étale sheaf of `Λ`-modules on `U`; then

`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)`,

the sum over the closed points of `X` outside `U`.

This module states three steps of Raynaud's proof of this formula (M. Raynaud, *Caractéristique
d'Euler-Poincaré d'un faisceau et cohomologie des variétés abéliennes*, Séminaire Bourbaki 286,
1965, §4, pp. 133–137) as Prop-valued definitions. It proves none of them. Raynaud works over an
algebraically closed field with his formula (2) for constructible sheaves on the whole curve; the
three propositions are restated in the compact-support form over a finite field above, for
finite locally constant sheaves on an open subset. Their provenance is *derived*: each is a step
of Raynaud's proof, restated in this setting.

Raynaud's proof derives the formula from these three steps together with two further
ingredients, which this module does not state: both sides of the formula are additive on short
exact sequences (Raynaud, §1, Proposition 1 (a), p. 131, for the Swan conductor), and Artin's
induction theorem for modular representations. Raynaud quotes the latter on p. 136 from
R. G. Swan, *Induced representations and projective modules*, Ann. of Math. (2) 71 (1960),
552–578 (his reference [10], p. 147): the representations induced from all cyclic subgroups of
`G` span a subgroup of finite index of the Grothendieck group of `F_ℓ[G]`-modules. A later
reference is J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in
Mathematics 42, Springer, 1977, §17.2, Theorem 40, p. 140, which also uses all cyclic subgroups.
On p. 137 Raynaud reduces further, for a cyclic subgroup `H`, to the case where `H` acts simply
and faithfully, so that its order is prime to `ℓ`. Equivalently, after tensoring with `ℚ`, the
induction theorem holds with only the cyclic subgroups of order prime to `ℓ`: the `ℓ`-primary
factor of a cyclic group acts trivially on its simple modules, and inducing (the restriction
of) a simple module from the prime-to-`ℓ` factor multiplies its class by the order of the
`ℓ`-primary factor. This reduces the formula to sheaves attached to representations induced
from cyclic subgroups of order prime to `ℓ`.

## Notation

- `TorsionEulerPoincareFormulaHolds k X U Λ F` is the formula above for one étale sheaf `F` of
  `Λ`-modules on `U`, written with the invariants of `EulerPoincare`:
  `torsionCompactEulerCharacteristic` (`χ_c` over the geometric fibre, an integer, cast to `ℝ`),
  `torsionGenericRank` (the dimension of the stalk at the geometric generic point),
  `constantTorsionSheaf Λ U` (the constant sheaf `Λ`), `X.hom.degreeOver z` (the degree of the
  residue field of `z` over `k`) and `torsionPointSwan` (the Swan conductor at `z`). It is the
  last conjunct of `TorsionEulerPoincareStatement` for the sheaf `F`. The definition does not
  assume `Λ` finite or `F` finite locally constant; the three propositions below add these
  hypotheses where they use it.
- A *Galois cover* of a scheme `V` with finite group `Q` is a
  `Scheme.GaloisCover (ULift Q) V` (weil-conjectures): a finite étale surjective `V`-scheme
  `c.P` with a simply transitive left action of `Q` over `V`. For a commutative ring `Λ`,
  `c.associatedModuleFunctorOver Λ` sends a representation `N` of `Q` over `Λ` to the sheaf of
  `Q`-equivariant locally constant sections of `c.P` with values in `N` (the sheafification of
  the presheaf of such sections). We call it the sheaf *attached* to `N`.
- `Rep.indFunctor Λ H.subtype` is induction `Ind_H^Q` of representations from a subgroup `H`.
- `(g)_*[ModuleCat Λ]` is the direct image of étale sheaves of `Λ`-modules along `g`, and
  `(g)^*[ModuleCat Λ]` the inverse image; `f.left ⁻¹ᵁ U` is the open preimage `f⁻¹(U)` and
  `f.left ∣_ U : f⁻¹(U) ⟶ U` the restriction of `f`.

## `TorsionFinitePushforwardStatement`

Let `f : Y ⟶ X` be a finite morphism of proper smooth integral curves over a finite field `k`
(`f` a morphism in `Over (Spec k)` with `IsFinite f.left`), `U ⊆ X` a nonempty open with
`f⁻¹(U)` nonempty and `f.left ∣_ U` étale, `Λ` a finite field with `ringChar Λ ≠ ringChar k`,
and `G` a finite locally constant étale sheaf of `Λ`-modules on `f⁻¹(U)`. Then

`TorsionEulerPoincareFormulaHolds k Y (f⁻¹(U)) Λ G ↔ TorsionEulerPoincareFormulaHolds k X U Λ ((f|_U)_* G)`.

Source: Raynaud, §4, Lemme 1, pp. 133–134: for the normalization `f : C' → C` of `C` in a finite
separable extension of its function field, formula (2) holds for a sheaf `A'` on `C'` if and
only if it holds for `f_* A'`. A finite morphism `Y → X` of proper smooth integral curves that
is étale over `U` is of this form: it is surjective, `Y` is normal, and the extension of
function fields is separable because `f` is étale over `U`.

Raynaud's proof, in the present setting: the Leray spectral sequence of the finite morphism
degenerates, so `G` and `(f|_U)_* G` have the same compactly supported cohomology, and the rank
is multiplied by `n = [K(Y) : K(X)]`. Write `V = f⁻¹(U)`, and for a closed point `y` of `Y` let
`e_y` be the ramification index and `δ_y` the exponent of the different of `f` at `y`
(`δ_y = 0` and `e_y = 1` for `y ∈ V`). By the formula for the Swan conductor of an induced
module (§1, Proposition 1 (c), p. 131: the correction term is the degree of the discriminant
plus `1` minus the local degree, computed at each geometric point), the Swan sum of
`(f|_U)_* G` on `X` minus the Swan sum of `G` on `Y` is

`rank(G) · Σ_{y ∉ V} deg(y) · (δ_y + 1 - e_y)`.

On the other side, the Hurwitz formula `χ(Y_k̄, Λ) = n · χ(X_k̄, Λ) - Σ_y deg(y) δ_y` for the
proper curves and `Σ_{y ↦ x} e_y deg(y) = n deg(x)` for each closed point `x` of `X` give, after
removing the points outside `U` and `V` (each closed point `x` contributes `deg(x)` to
`χ(X_k̄, Λ) - χ_c(U_k̄, Λ)`),

`n · χ_c(U_k̄, Λ) - χ_c(V_k̄, Λ) = Σ_{y ∉ V} deg(y) · (δ_y + 1 - e_y)`.

Hence the defect `χ_c(F) - rank(F) · χ_c(Λ) + (Swan sum of F)` of `(f|_U)_* G` on `U` equals the
defect of `G` on `V`, and the formula holds for one sheaf exactly when it holds for the other.
The correction is not the different term `Σ_y deg(y) δ_y` of the Hurwitz formula: for
`t ↦ t²` on the projective line over `F₃`, with `U = V = G_m` and `G` the constant sheaf `F₅`,
both Swan sums vanish, while the different has degree `2`.

## `GaloisCoverInductionStatement`

Let `X`, `U`, `k` be as above, `Q` a finite group, `c` a Galois cover of `U` with group `Q` and
connected total space, and `H ≤ Q`. There exist a proper smooth integral curve `Y` over `k`, a
finite morphism `f : Y ⟶ X` with `f⁻¹(U)` nonempty and `f.left ∣_ U` étale, and a Galois cover
`c'` of `f⁻¹(U)` with group `H` and connected total space, such that for every commutative ring
`Λ` (in `Type (u + 1)`) and every representation `N` of `H` over `Λ`, the sheaf attached by `c` to
`Ind_H^Q N` is isomorphic to `(f|_U)_*` of the sheaf attached by `c'` to `N`.

Source: Raynaud, §4, p. 137 ("Si `L` est le corps des invariants de `H`, `C'` la normalisée de
`C` dans `L` et `f` le morphisme `C' → C`, `A` est donc de la forme `f_* A'`"). Mathematically,
`c.P / H` is a connected finite étale cover of `U`; `Y` is the normalization of `X` in its
function field, a proper normal curve over the perfect field `k`, hence smooth; `f⁻¹(U)` is
`c.P / H`, and `c'` is `c.P → c.P / H`. Since `H` has finite index, `Ind_H^Q N ≅ Coind_H^Q N`, and
a `Q`-equivariant section with values in `Coind_H^Q N` is the same as an `H`-equivariant section
with values in `N` (evaluate at `1`).

## `TorsionPrimeToCharGaloisCoverStatement`

Let `X`, `U`, `k` be as above, `Λ` a finite field with `ringChar Λ ≠ ringChar k`, `Q` a finite
group whose order is not divisible by `ringChar Λ`, `c` a Galois cover of `U` with group `Q` and
connected total space, and `F` a finite locally constant étale sheaf of `Λ`-modules on `U` whose
pullback to `c.P` is isomorphic to a constant sheaf. Then
`TorsionEulerPoincareFormulaHolds k X U Λ F`.

Source: Raynaud, §4, Lemme 2, pp. 134–136, and the last paragraph of the proof of Théorème 1,
p. 137. Lemme 2 concerns the proper curve: for the normalization `f : C' → C` of `C` in a
Galois extension with group `G` and a constant sheaf `A'` on `C'` on which `G` acts compatibly
with its action on `C'`, formula (2) holds for the direct image `Ā = f_* A'` in the
Grothendieck group of `F_ℓ[G]`-modules (deduced from Weil's formula for the characters of `G`
on the `ℓ`-adic cohomology of `C'`, reduced modulo `ℓ`). Raynaud's argument, adapted to the open
curve `U`: let `Y` be the normalization of `X` in the function field of `c.P`, and `A'` the
constant sheaf on `Y` with value the module trivializing `F`, with the action of `Q`
combining its actions on the module and on `Y`; Lemme 2 gives formula (2) for `Ā`. The extension
by zero to `X` of the direct image to `U` of the pullback of `F` to `c.P` is a `Q`-stable
subsheaf of `Ā` whose quotient is concentrated at the finitely many points outside `U`. Formula
(2) is additive and trivially true for such punctual sheaves (Raynaud, p. 136), so the
compact-support formula holds, in the Grothendieck group of `Λ[Q]`-modules, for the direct
image to `U` of the pullback of `F`. Since the order of `Q` is prime to `ℓ`, the averaging
idempotent `|Q|⁻¹ Σ_{q ∈ Q} q` splits off the `Q`-invariants, so taking `Q`-invariants commutes
with additive functors; the `Q`-invariants of that direct image are `F`, which gives the
formula for `F`.

## `TorsionEulerPoincareFormulaReductionInputStatement`

The conjunction
`TorsionFinitePushforwardStatement ∧ GaloisCoverInductionStatement ∧ TorsionPrimeToCharGaloisCoverStatement`,
at the universe `u` of the curves and groups (the coefficient rings and sheaf values live in
`Type (u + 1)`).

## How the steps combine (Raynaud, §4, pp. 136–137)

A finite locally constant `F` on `U` is trivialized by a connected Galois cover `c` with finite
group `Q`, and is the sheaf attached to a finite-dimensional representation `M` of `Q`. The
defect `χ_c(U_k̄, F) - rank(F) · χ_c(U_k̄, Λ) + Σ_{z ∉ U} deg(z) · sw_z(F)`, as a function of the
representation, is additive on short exact sequences. For a cyclic subgroup `H` of order prime
to `ℓ` and a representation `N` of `H`, `GaloisCoverInductionStatement` writes the sheaf attached
to `Ind_H^Q N` as `(f|_U)_* G`, the formula holds for `G` by
`TorsionPrimeToCharGaloisCoverStatement` (the group `H` of `c'` has order prime to `ℓ`), and so
for `(f|_U)_* G` by `TorsionFinitePushforwardStatement`. The induction theorem for modular
representations, in the form with cyclic subgroups of order prime to `ℓ` described above, then
gives the formula for `F`. This module contains none of this argument; it only states the three
steps.
