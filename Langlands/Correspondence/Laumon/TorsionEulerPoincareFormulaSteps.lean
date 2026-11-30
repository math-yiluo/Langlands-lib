import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.AlgebraicGeometry.Morphisms.FiniteRingTorsorAssociatedModule

/-!
# Three steps of Raynaud's proof of the finite-coefficient Euler characteristic formula

The last clause of `TorsionEulerPoincareStatement` (in `EulerPoincare`) is the
Grothendieck–Ogg–Shafarevich formula
`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)` for a finite locally constant
sheaf `F` of vector spaces over a finite field `Λ` on a nonempty open `U` of a proper smooth
integral curve `X` over a finite field `k` of characteristic different from that of `Λ`.
`TorsionEulerPoincareFormulaHolds k X U Λ F` is this formula for one sheaf `F`.

This module states, in that setting, three steps of Raynaud's proof of the formula (Raynaud
1965, §4, pp. 133–137) as propositions; it does not prove them:

* `TorsionFinitePushforwardStatement`: the formula holds for a sheaf on a finite cover of `X`,
  étale over `U`, if and only if it holds for its direct image (Raynaud, §4, Lemme 1,
  pp. 133–134);
* `GaloisCoverInductionStatement`: the sheaf attached to a representation induced from a
  subgroup `H` of the group of a Galois cover of `U` is the direct image of the sheaf attached
  to the representation of `H` on the quotient cover (Raynaud, §4, p. 137);
* `TorsionPrimeToCharGaloisCoverStatement`: the formula holds for sheaves trivialized by a
  Galois cover of order prime to the characteristic of `Λ` (Raynaud, §4, Lemme 2, pp. 134–136,
  and the last step of the proof, p. 137).

`TorsionEulerPoincareFormulaReductionInputStatement` is their conjunction. Raynaud's proof
derives the formula from these three steps together with the additivity of both sides on short
exact sequences (§1, Proposition 1 (a), p. 131) and Artin's induction theorem for modular
representations, which Raynaud quotes on p. 136 from R. G. Swan, *Induced representations and
projective modules*, Ann. of Math. 71 (1960), 552–578 (his reference [10]): the representations
induced from all cyclic subgroups span a subgroup of finite index of the Grothendieck group of
`F_ℓ[G]`-modules (a later reference is Serre, *Linear Representations of Finite Groups*, §17.2,
Theorem 40, p. 140). On p. 137 Raynaud reduces further to a cyclic group acting simply and
faithfully, hence of order prime to `ℓ`. Equivalently, after tensoring with `ℚ`, one may induce
from cyclic subgroups of order prime to `ℓ` only: the `ℓ`-primary factor of a cyclic group acts
trivially on its simple modules, and inducing a simple module from the prime-to-`ℓ` factor
multiplies its class by the order of the `ℓ`-primary factor.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

open Etale

set_option synthInstance.maxHeartbeats 400000 in
/-- The Euler characteristic formula
`χ_c(U_k̄, F) = rank(F) · χ_c(U_k̄, Λ) - Σ_{z ∉ U} deg(z) · sw_z(F)` for one étale sheaf `F` of
`Λ`-modules on a nonempty open `U` of a proper smooth integral curve `X` over a finite field
`k`, the sum over the closed points of `X` outside `U`: the last clause of
`TorsionEulerPoincareStatement`, for the sheaf `F`. -/
def TorsionEulerPoincareFormulaHolds (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ]
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) : Prop :=
  (torsionCompactEulerCharacteristic Λ (openOver X U).hom F : ℝ) =
    (torsionGenericRank Λ U F : ℝ) *
        torsionCompactEulerCharacteristic Λ (openOver X U).hom (constantTorsionSheaf Λ U) -
      ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
        (X.hom.degreeOver z.1 : ℝ) * torsionPointSwan Λ U F z

set_option synthInstance.maxHeartbeats 400000 in
/-- **The formula and finite direct images** (Raynaud 1965, §4, Lemme 1, pp. 133–134). Let
`f : Y ⟶ X` be a finite morphism of proper smooth integral curves over a finite field `k`,
`U ⊆ X` a nonempty open over which `f` is étale, `Λ` a finite field whose characteristic differs
from that of `k`, and `G` a finite locally constant étale sheaf of `Λ`-modules on `f⁻¹(U)`. The
Euler characteristic formula holds for `G` on `f⁻¹(U) ⊆ Y` if and only if it holds for the
direct image `(f|_U)_* G` on `U ⊆ X`.

Raynaud's proof: the Leray spectral sequence of the finite morphism `f` degenerates, so `G`
and `(f|_U)_* G` have the same compactly supported cohomology, and the rank of `(f|_U)_* G` is
`n · rank(G)` with `n = [K(Y) : K(X)]`. Write `V = f⁻¹(U)`, and for a closed point `y` of `Y`
let `e_y` be the ramification index and `δ_y` the exponent of the different of `f` at `y`. By
the formula for the Swan conductor of an induced module (Raynaud, §1, Proposition 1 (c),
p. 131: the correction is the degree of the discriminant plus `1` minus the local degree), the
Swan sum of `(f|_U)_* G` on `X` minus the Swan sum of `G` on `Y` is
`rank(G) · Σ_{y ∉ V} deg(y) · (δ_y + 1 - e_y)`. By the Hurwitz formula, after removing the
points outside `U` and `V`, `n · χ_c(U_k̄, Λ) - χ_c(V_k̄, Λ)` is the same sum
`Σ_{y ∉ V} deg(y) · (δ_y + 1 - e_y)`. Hence the defect
`χ_c(F) - rank(F) · χ_c(Λ) + (Swan sum of F)` of `(f|_U)_* G` on `U` equals that of `G` on `V`. -/
def TorsionFinitePushforwardStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X Y : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    [SmoothOfRelativeDimension 1 Y.hom] [IsProper Y.hom] [IsIntegral Y.left]
    (f : Y ⟶ X) [IsFinite f.left] (U : X.left.Opens) [Nonempty U] [Nonempty (f.left ⁻¹ᵁ U)]
    [Etale (f.left ∣_ U)] (Λ : Type (u + 1)) [Field Λ] [Finite Λ],
    ringChar Λ ≠ ringChar k →
    ∀ (G : Sheaf (Scheme.smallEtaleTopology (f.left ⁻¹ᵁ U)) (ModuleCat.{u + 1} Λ))
      [Scheme.IsFiniteLocallyConstantSheaf G],
      TorsionEulerPoincareFormulaHolds k Y (f.left ⁻¹ᵁ U) Λ G ↔
        TorsionEulerPoincareFormulaHolds k X U Λ ((f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj G)

set_option synthInstance.maxHeartbeats 400000 in
/-- **Induced representations and direct images** (Raynaud 1965, §4, p. 137). Let `X` be a
proper smooth integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `c` a finite
étale Galois cover of `U` with group `Q` and connected total space, and `H ≤ Q` a subgroup.
There are a proper smooth integral curve `Y` over `k`, a finite morphism `f : Y ⟶ X` étale over
`U` and a Galois cover `c'` of `f⁻¹(U)` with group `H` and connected total space such that, for
every commutative ring `Λ` and every representation `N` of `H` over `Λ`, the sheaf attached by
`c` to the induced representation `Ind_H^Q N` is isomorphic to `(f|_U)_*` of the sheaf attached
by `c'` to `N`. The sheaf attached to a representation is
`Scheme.GaloisCover.associatedModuleFunctorOver`, the sheaf of equivariant locally constant
sections.

Mathematically, `c.P / H` is a connected finite étale cover of `U`, `Y` is the normalization of
`X` in its function field (smooth, since `k` is perfect), `f⁻¹(U) ≅ c.P / H`, and `c'` is
`c.P ⟶ c.P / H`; a `Q`-equivariant section with values in `Ind_H^Q N ≅ Coind_H^Q N` is the same
as an `H`-equivariant section with values in `N`. -/
def GaloisCoverInductionStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Q : Type u) [Group Q] [Finite Q]
    (c : Scheme.GaloisCover (ULift.{u + 1} Q) U) [ConnectedSpace c.P] (H : Subgroup Q),
    ∃ (Y : Over (Spec (.of k))) (_ : SmoothOfRelativeDimension 1 Y.hom) (_ : IsProper Y.hom)
      (_ : IsIntegral Y.left) (f : Y ⟶ X) (_ : IsFinite f.left) (_ : Nonempty (f.left ⁻¹ᵁ U))
      (_ : Etale (f.left ∣_ U)) (c' : Scheme.GaloisCover (ULift.{u + 1} H) (f.left ⁻¹ᵁ U))
      (_ : ConnectedSpace c'.P),
      ∀ (Λ : Type (u + 1)) [CommRing Λ] (N : Rep.{u + 1} Λ H),
        Nonempty ((c.associatedModuleFunctorOver Λ).obj ((Rep.indFunctor Λ H.subtype).obj N) ≅
          (f.left ∣_ U)_*[ModuleCat.{u + 1} Λ].obj ((c'.associatedModuleFunctorOver Λ).obj N))

set_option synthInstance.maxHeartbeats 400000 in
/-- **Sheaves trivialized by a Galois cover of order prime to `ℓ`** (Raynaud 1965, §4, Lemme 2,
pp. 134–136, and the last step of the proof of Théorème 1, p. 137). Let `X` be a proper smooth
integral curve over a finite field `k`, `U ⊆ X` a nonempty open, `Λ` a finite field of
characteristic `ℓ` different from that of `k`, `c` a finite étale Galois cover of `U` with group
`Q` of order prime to `ℓ` and connected total space, and `F` a finite locally constant étale
sheaf of `Λ`-modules on `U` whose pullback to the cover is constant. Then the Euler
characteristic formula holds for `F`.

Raynaud's proof, adapted to the open curve: let `Y` be the normalization of `X` in the function
field of the cover (a proper curve) and `A'` the constant sheaf on `Y` with value the module
trivializing `F`, on which `Q` acts through its action on the module and on `Y`. Lemme 2 gives
Raynaud's formula (2) for the direct image `Ā` of `A'` to `X`, in the Grothendieck group of
`Λ[Q]`-modules (from Weil's formula for the characters of `Q` on the `ℓ`-adic cohomology of
`Y`, reduced modulo `ℓ`). The extension by zero to `X` of the direct image to `U` of the
pullback of `F` is a `Q`-stable subsheaf of `Ā` with quotient concentrated at the finitely many
points outside `U`; since (2) is additive and holds for such punctual sheaves, the
compact-support formula holds `Q`-equivariantly for the direct image to `U` of the pullback of
`F`. Since the order of `Q` is prime to `ℓ`, the averaging idempotent splits off the
`Q`-invariants, so taking `Q`-invariants commutes with additive functors, and the
`Q`-invariants of that direct image are `F`. -/
def TorsionPrimeToCharGaloisCoverStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (X : Over (Spec (.of k)))
    [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom] [IsIntegral X.left]
    (U : X.left.Opens) [Nonempty U] (Λ : Type (u + 1)) [Field Λ] [Finite Λ],
    ringChar Λ ≠ ringChar k →
    ∀ (Q : Type u) [Group Q] [Finite Q] (c : Scheme.GaloisCover (ULift.{u + 1} Q) U)
      [ConnectedSpace c.P], ¬ ringChar Λ ∣ Nat.card Q →
    ∀ (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
      [Scheme.IsFiniteLocallyConstantSheaf F],
      (∃ A : ModuleCat.{u + 1} Λ, Nonempty ((c.π)^*[ModuleCat.{u + 1} Λ].obj F ≅
        (constantSheaf c.P.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj A)) →
      TorsionEulerPoincareFormulaHolds k X U Λ F

/-- The three steps `TorsionFinitePushforwardStatement`, `GaloisCoverInductionStatement` and
`TorsionPrimeToCharGaloisCoverStatement` of Raynaud's proof together. -/
def TorsionEulerPoincareFormulaReductionInputStatement : Prop :=
  TorsionFinitePushforwardStatement.{u} ∧ GaloisCoverInductionStatement.{u} ∧
    TorsionPrimeToCharGaloisCoverStatement.{u}

end Langlands.Henniart.Laumon
