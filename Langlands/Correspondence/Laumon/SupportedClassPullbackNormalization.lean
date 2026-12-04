import Langlands.Correspondence.Laumon.RelativeSupportedSpecialization

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D" V => Dᵇc(Over.left V)⟦Λ⟧
local notation "L" => boundedConstructibleUpperStar Λ ℓ
local notation "R" => boundedConstructibleUpperShriek ℓ

variable {W A Z X Z' V : Over (Spec (.of k))}
  [LocallyOfFiniteType W.hom] [QuasiCompact W.hom] [IsSeparated W.hom]
  [LocallyOfFiniteType A.hom] [QuasiCompact A.hom] [IsSeparated A.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z'.hom] [QuasiCompact Z'.hom] [IsSeparated Z'.hom]
  [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]
  {i : Z ⟶ X} {t : V ⟶ X} {i' : Z' ⟶ V} {v : Z' ⟶ Z}

/-- Convert the ordinary pullback of a dualizing complex to the dualizing complex
of the source through a fixed complex on the base point. -/
def dualizingPullbackComparison (t : V ⟶ X) {H : D (point k)}
    (φ : (L (toPoint X)).obj H ≅ dualizingComplex' ℓ X)
    (ψ : (L (toPoint V)).obj H ⟶ dualizingComplex' ℓ V) :
    (L t).obj (dualizingComplex' ℓ X) ⟶ dualizingComplex' ℓ V :=
  (L t).map φ.inv ≫ (upperStarFromPointIso ℓ H t).hom ≫ ψ

set_option maxHeartbeats 1000000 in
/-- Pulling a supported Borel–Moore section back through a cartesian support square
uses the chosen normalization on the source of the ambient map. -/
theorem supportedBorelMooreSection_pullback
    {z : W ⟶ A} {F : X ⟶ A} {d : Z ⟶ W} (sz : IsPullback d i z F)
    (sq : IsPullback v i' i t) {C : D A} {H : D (point k)}
    (γ : 𝟙_ (D W) ⟶ (R z).obj C) (ρ : C ⟶ (L (toPoint A)).obj H)
    (φ : (L (toPoint X)).obj H ≅ dualizingComplex' ℓ X)
    (ψ : (L (toPoint V)).obj H ⟶ dualizingComplex' ℓ V) :
    borelMooreOfSupportedTranspose ℓ i' (supportedClassPullback ℓ sq
        (supportedDualizingTranspose ℓ i (supportedBorelMooreSection ℓ sz γ ρ φ.hom)) ≫
        dualizingPullbackComparison ℓ t φ ψ) =
      supportedBorelMooreSection ℓ (sq.paste_horiz sz) γ ρ ψ := by
  let ζ := supportedTranspose ℓ z γ ≫ ρ
  unfold supportedBorelMooreSection
  rw [supportedDualizingTranspose_borelMooreOfSupportedTranspose, supportedClassPullback_comp]
  simp only [dualizingPullbackComparison, Category.assoc]
  rw [← (L t).map_comp_assoc φ.hom φ.inv, Iso.hom_inv_id, (L t).map_id, Category.id_comp,
    ← reassoc_of% (supportedClassPullbackFromPoint_apply ℓ H sq
      (supportedClassPullbackFromPoint ℓ H sz ζ)),
    supportedClassPullbackFromPoint_paste ℓ H sq sz]

end Langlands.Henniart.Laumon
