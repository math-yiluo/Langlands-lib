import Langlands.Correspondence.Laumon.EulerPoincare

/-!
# Inputs of Laumon's lissity criterion for perverse sheaves on a curve

Laumon 1987, Lemme (2.2.1.1), p. 155. Two facts about the cohomology sheaves of a bounded
constructible complex `K` on a curve `X` over a finite field, stated as propositions:

* `ClosedStalkVanishingStatement`: if the geometric stalks of `𝓗ⁱ` of the Weil realization of
  `K` vanish at all closed points of an open `U`, then `𝓗ⁱK` restricts to zero on `U`;
* `PunctualFreeSpecializationStatement`: if `𝓗ⁱ` of the Weil realization has no nonzero
  subsheaf of finite support, then its stalk at a closed point has at most the generic rank,
  and `𝓗ⁱK` is lisse near a closed point where the two dimensions agree.

`CurvePerverseLissityInputStatement` is their conjunction. The module
`Langlands.Correspondence.Laumon.CurvePerverseLissityReduction` proves that, together with
`LocalTermsStatement`, they imply `CurvePerverseLissityStatement`. The statements are not proved
here.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **Closed points detect vanishing.** Let `K` be a bounded constructible complex on a separated
scheme `X` of finite type over a finite field `k`, `i` an integer and `U` an open subset of `X`.
If at every closed point `z ∈ U` the geometric stalk of `𝓗ⁱ` of the Weil realization of `K` on
`X_k̄` vanishes, then the restriction of the cohomology sheaf `𝓗ⁱK` to `U` is zero. -/
def ClosedStalkVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) (U : X.left.Opens),
    (∀ z : X.left.finitePoints, z.1 ∈ U → stalkDimension k ℓ X K i z = 0) →
    IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i))

/-- **Specialization for a sheaf without punctual sections** (Laumon (2.2.1), p. 155;
[B-B-D] (4.0)). Let `K` be a bounded constructible complex on a smooth curve `X` over a finite
field and `i` an integer such that `𝓗ⁱ` of the Weil realization of `K` has no nonzero subsheaf of
finite support. Then at every closed point `z`, the geometric stalk of `𝓗ⁱ` at `z` has dimension
at most the generic rank of `𝓗ⁱK`; and if the two agree, then `𝓗ⁱK` is lisse on an open
neighbourhood of `z`. -/
def PunctualFreeSpecializationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [SmoothOfRelativeDimension 1 X.hom] [LocallyOfFiniteType X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] [IsIntegral X.left]
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ),
    (letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
      ∀ (G : WeilSheaf k ℓ X.left)
        (ι : G ⟶ (WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)),
        Mono ι → (WeilSheaf.support G).Finite → IsZero G) →
    ∀ z : X.left.finitePoints,
      stalkDimension k ℓ X K i z ≤
          Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) ∧
        (stalkDimension k ℓ X K i z =
            Module.finrank (PadicAlgCl ℓ)
              (genericStalk ℓ X.left (curveCohomologySheaf ℓ X.left K i)) →
          ∃ U : X.left.Opens, z.1 ∈ U ∧
            IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)))

/-- **The inputs of the lissity criterion**: `ClosedStalkVanishingStatement` and
`PunctualFreeSpecializationStatement` together. -/
def CurvePerverseLissityInputStatement : Prop :=
  ClosedStalkVanishingStatement.{u} ∧ PunctualFreeSpecializationStatement.{u}

end Langlands.Henniart.Laumon
