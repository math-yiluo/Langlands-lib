import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare

/-!
# The inputs of the ℓ-adic Grothendieck–Ogg–Shafarevich formula

`Langlands.Henniart.Laumon.AdicEulerPoincareStatement` (Laumon 1987, (2.2.1.2), p. 156) has two
parts: the compact-support formula for a lisse sheaf on a nonempty open `U` of a proper smooth
curve `X`, and the formula for the Euler characteristic of a constructible complex on `X`. This
module states the two inputs of that formula that the module `EulerPoincare` does not state, and
the reduction of the whole formula to them and to the three inputs stated there:

* `LisseTorsionModelStatement`: a lisse `ℓ`-adic sheaf on `U` has a finite coefficient model, a
  finite locally constant sheaf of modules over a finite field of characteristic `ℓ` with the
  same rank, the same compact-support Euler characteristic and the same Swan conductors; and the
  constant sheaves of finite fields of characteristic `ℓ` have the Euler characteristic of `ℚ̄_ℓ`.
* `CurveLocalizationEulerCharacteristicStatement`: on a smooth curve, the complement of a
  nonempty open is a finite set of closed points, every constructible complex has lisse
  cohomology sheaves on some nonempty open, generic ranks do not change under restriction to a
  nonempty open, and the Euler characteristic of a complex decomposes along a nonempty open on
  which its cohomology sheaves are lisse and its complement.
* `AdicEulerPoincareReductionStatement`: `TorsionEulerPoincareStatement`, `LocalTermsStatement`,
  `ZeroExtensionLocalTermsStatement` and the two statements above imply
  `AdicEulerPoincareStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

set_option synthInstance.maxHeartbeats 400000 in
/-- **A finite coefficient model of a lisse sheaf** (the passage from the finite coefficient
formula of Raynaud 1965, §3, Théorème 1, p. 133, to the `ℓ`-adic formula of Laumon 1987,
Théorème (2.2.1.2), p. 156; Raynaud 1965, §4, pp. 135–136, compares lattices through their
reductions modulo `ℓ` and `ℓ`-adic cohomology with cohomology modulo `ℓ`). Let `X` be a smooth
integral curve over a finite field `k`,
`ℓ ≠ char k` a prime and `U ⊆ X` a nonempty open.

1. For every lisse sheaf `F` on `U` there are a finite field `Λ` of characteristic `ℓ` and a
   finite locally constant étale sheaf `F₀` of `Λ`-modules on `U` with `rank F₀ = rank F`,
   `χ_c(U_k̄, F₀) = χ_c(U_k̄, F)` and, at every completion choice at a point of `X`, the same
   Swan conductor `sw(F₀) = sw(F)`.
2. For every finite field `Λ` of characteristic `ℓ`, `χ_c(U_k̄, Λ) = χ_c(U_k̄, ℚ̄_ℓ)`.

The model is the reduction `T / 𝔪 T` of a lattice `T` stable under the monodromy, over the ring
of integers of a finite extension `E` of `ℚ_ℓ` over which `F` is defined, with `Λ` the residue
field of `E`. The cohomology `RΓ_c(U_k̄, T)` is perfect and `RΓ_c(U_k̄, T) ⊗^L Λ = RΓ_c(U_k̄, T / 𝔪 T)`,
so the Euler characteristics agree; the same computation with `T = 𝒪_E` gives the second clause.
The upper ramification groups `G^v`, `v > 0`, are pro-`p` with `p = char k ≠ ℓ`, so taking their
invariants commutes with reduction modulo `𝔪`, by averaging over a finite quotient of order prime
to `ℓ`; hence the Swan conductors agree. -/
def LisseTorsionModelStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left] (U : X.left.Opens) [Nonempty U],
    (∀ F : ProEtale.LisseSheaf ℓ U,
      ∃ (Λ : Type (u + 1)) (_ : Field Λ) (_ : Finite Λ), ringChar Λ = ℓ ∧
        ∃ F₀ : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ),
          Scheme.IsFiniteLocallyConstantSheaf F₀ ∧
          torsionGenericRank Λ U F₀ = lisseRank ℓ U F ∧
          torsionCompactEulerCharacteristic Λ (openOver X U).hom F₀ =
            compactEulerCharacteristic k ℓ (openOver X U) (lisseComplex ℓ U F) ∧
          ∀ (z : X.left) (c : PointCompletionChoice X.left z),
            torsionCompletionSwan Λ F₀ c.datum = completionSwan U ℓ F c.datum) ∧
    ∀ (Λ : Type (u + 1)) [Field Λ] [Finite Λ], ringChar Λ = ℓ →
      torsionCompactEulerCharacteristic Λ (openOver X U).hom (constantTorsionSheaf Λ U) =
        compactEulerCharacteristic k ℓ (openOver X U)
          (𝟙_ (Dᵇc((openOver X U).left)⟦Profinite.padicAlgClRingObj ℓ⟧))

set_option synthInstance.maxHeartbeats 400000 in
/-- **Localization of Euler characteristics on a curve** (Raynaud 1965, §3, p. 133, the exact
sequence of cohomology relative to a closed subset, and §4, p. 136, the additivity of both sides of
the formula and the case of sheaves concentrated at finitely many points; Laumon 1987, (2.2.1),
p. 155, which defines the local terms of a complex by additivity). Let `X` be a smooth integral
curve over a finite field `k` and `ℓ ≠ char k` a prime.

1. For a nonempty open `U ⊆ X`, only finitely many closed points of `X` lie outside `U`, and
   `χ_c(X_k̄, ℚ̄_ℓ) = χ_c(U_k̄, ℚ̄_ℓ) + Σ_{z ∉ U} deg(z)`.
2. For an `ℓ`-adic sheaf `G` on `X` and a nonempty open `U`, the generic geometric stalks of `G`
   and of its restriction to `U` have the same dimension.
3. For a constructible complex `K` on `X`, all cohomology sheaves `𝓗^i K` are lisse on some
   nonempty open `U`; and for every nonempty open `U` on which they are all lisse, with
   `j : U → X` the inclusion,
   `χ_c(X_k̄, K) = Σ_i (-1)^i χ_c(X_k̄, j_! j^* 𝓗^i K) + Σ_{z ∉ U} deg(z) · r_z(K)`.

The last formula is the additivity of `χ_c` along the truncation triangles of `K` and along the
open–closed sequences `0 → j_! j^* 𝓗^i K → 𝓗^i K → i_* i^* 𝓗^i K → 0`; the complement of `U` is a
finite set of closed points `z`, and `H^0((z)_k̄, i^* 𝓗^i K)` is the sum of `deg(z)` copies of the
geometric stalk of `𝓗^i K` at `z`. The first clause is the case `K = ℚ̄_ℓ`. -/
def CurveLocalizationEulerCharacteristicStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left],
    (∀ (U : X.left.Opens) [Nonempty U],
      {z : X.left.finitePoints | z.1 ∉ U}.Finite ∧
      compactEulerCharacteristic k ℓ X (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) =
        compactEulerCharacteristic k ℓ (openOver X U)
            (𝟙_ (Dᵇc((openOver X U).left)⟦Profinite.padicAlgClRingObj ℓ⟧)) +
          ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U), (X.hom.degreeOver z.1 : ℤ)) ∧
    (∀ (G : ProEtale.AdicSheaf ℓ X.left) (U : X.left.Opens) [Nonempty U],
      Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ U ((U.ι)^*ᵃ[ℓ].obj G)) =
        Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X.left G)) ∧
    ∀ K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧,
      (∃ U : X.left.Opens, Nonempty U ∧
        ∀ i : ℤ, ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))) ∧
      ∀ (U : X.left.Opens) [Nonempty U]
        (hU : ∀ i : ℤ,
          ProEtale.IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))),
        compactEulerCharacteristic k ℓ X K =
          ∑ᶠ i : ℤ, (i.negOnePow : ℤ) *
              compactEulerCharacteristic k ℓ X (zeroExtendedLisse k ℓ X U ⟨_, hU i⟩) +
            ∑ᶠ (z : X.left.finitePoints) (_ : z.1 ∉ U),
              (X.hom.degreeOver z.1 : ℤ) * stalkRank k ℓ X K z

/-- **The reduction of the ℓ-adic Grothendieck–Ogg–Shafarevich formula** (Laumon 1987,
(2.2.1.2), p. 156). The finite coefficient formula `TorsionEulerPoincareStatement`, the local
terms `LocalTermsStatement`, the local terms of an extension by zero
`ZeroExtensionLocalTermsStatement`, the finite coefficient model `LisseTorsionModelStatement`
and the localization `CurveLocalizationEulerCharacteristicStatement` imply
`AdicEulerPoincareStatement`. -/
def AdicEulerPoincareReductionStatement : Prop :=
  TorsionEulerPoincareStatement.{u} → LocalTermsStatement.{u} →
    ZeroExtensionLocalTermsStatement.{u} → LisseTorsionModelStatement.{u} →
    CurveLocalizationEulerCharacteristicStatement.{u} → AdicEulerPoincareStatement.{u}

end Langlands.Henniart.Laumon
