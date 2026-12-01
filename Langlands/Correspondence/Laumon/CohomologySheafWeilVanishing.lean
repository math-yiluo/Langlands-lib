import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.LisseStalkDimension
import WeilConjectures.AlgebraicGeometry.GeometricFrobenius.Irreducible
import WeilConjectures.SixFunctors.ProEtale.Adic.ClosedImmersion
import WeilConjectures.WeilSheaf.CondensedModelDescent

/-!
# Vanishing of a cohomology sheaf and of its Weil realization

Let `K` be a bounded constructible complex on a scheme `X` of finite type over a finite field `k`
and `p : X_k̄ → X` the projection of the geometric fibre. The `i`-th cohomology sheaf of the Weil
realization of `K` is the pullback `p^* 𝓗ⁱK` with its canonical Weil structure
(`weilRealizationHomologySheafIso`), and `p^*` detects zero `ℓ`-adic sheaves, `p` being
quasi-compact and surjective. Hence the cohomology sheaf `𝓗ⁱK` vanishes after pullback along a
morphism `φ : Y ⟶ X` of `k`-schemes exactly when the Weil pullback along `φ` of `𝓗ⁱ` of the Weil
realization does (`isZero_upperStar_homologySheaf_weilRealization_iff`); in particular on an open
`U` of `X` (`isZero_restrict_curveCohomologySheaf_iff`) and on `X` itself
(`isZero_homologySheaf_weilRealization_iff`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale

variable {l : ℕ} [Fact l.Prime] {k : Type u} [Field k] {Y : Scheme.{u}}

/-- **The geometric fibre detects zero `ℓ`-adic sheaves.** For a scheme `Y` over a finite
field `k`, an `ℓ`-adic sheaf `H` on `Y` vanishes if and only if its pullback to the geometric
fibre `Y_k̄` does: the projection `Y_k̄ → Y` is quasi-compact and surjective. -/
theorem isZero_adicUpperStar_geometricFiberProj_iff (f : Y ⟶ Spec (.of k)) (H : AdicSheaf l Y) :
    IsZero ((f.geometricFiberProj)^*ᵃ[l].obj H) ↔ IsZero H := by
  refine ⟨fun h ↦ ?_, fun h ↦ Functor.map_isZero _ h⟩
  refine isZero_of_forall_isZero_adicUpperStar (κ := PUnit.{1}) (fun _ ↦ f.geometricFiberProj)
    (fun y ↦ ?_) H fun _ ↦ h
  obtain ⟨x, hx⟩ := f.geometricFiberProj_surjective y
  exact ⟨PUnit.unit, x, hx⟩

end AlgebraicGeometry.ProEtale

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The underlying `ℓ`-adic sheaf on `X_k̄` of `𝓗ⁱ` of the Weil realization of `K` is the pullback
`p^* 𝓗ⁱK` along the projection `p : X_k̄ → X` (`weilRealizationHomologySheafIso`). -/
def weilRealizationHomologySheafCarrierIso (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (i : ℤ) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)).obj.carrier ≅
      ((X.left ↘ Spec (.of k)).geometricFiberProj)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i) :=
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  (Endofunctor.IsoAlgebra.forget (WeilSheaf.frobeniusPullback k ℓ X.left)).mapIso
    (weilRealizationHomologySheafIso k ℓ X K i)

/-- **`𝓗ⁱK` vanishes exactly when `𝓗ⁱ` of its Weil realization does.** -/
theorem isZero_homologySheaf_weilRealization_iff
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    IsZero ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)) ↔
      IsZero (curveCohomologySheaf ℓ X.left K i) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  rw [WeilSheaf.isZero_iff_isZero_carrier,
    ← isZero_adicUpperStar_geometricFiberProj_iff (X.left ↘ Spec (.of k))]
  exact ⟨fun h ↦ h.of_iso (weilRealizationHomologySheafCarrierIso k ℓ X K i).symm,
    fun h ↦ h.of_iso (weilRealizationHomologySheafCarrierIso k ℓ X K i)⟩

/-- **Vanishing after pullback.** For a morphism `φ : Y ⟶ X` of `k`-schemes, the pullback
`φ^* 𝓗ⁱK` of the `i`-th cohomology sheaf of `K` vanishes exactly when the Weil pullback along `φ`
of `𝓗ⁱ` of the Weil realization of `K` does. The underlying sheaf of the latter is
`φ̄^* p_X^* 𝓗ⁱK ≅ p_Y^* φ^* 𝓗ⁱK`, `φ̄ : Y_k̄ → X_k̄` the base change of `φ`, and `p_Y^*`
detects zero sheaves. -/
theorem isZero_upperStar_homologySheaf_weilRealization_iff
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) {Y : Scheme.{u}}
    [Y.Over (Spec (.of k))] (φ : Y ⟶ X.left) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    ∀ [φ.IsOver (Spec (.of k))],
    IsZero ((WeilSheaf.upperStar φ).obj
        ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K))) ↔
      IsZero ((φ)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  intro _
  rw [WeilSheaf.isZero_iff_isZero_carrier,
    ← isZero_adicUpperStar_geometricFiberProj_iff (Y ↘ Spec (.of k))]
  let e : ((WeilSheaf.upperStar φ).obj
        ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K))).obj.carrier ≅
      ((Y ↘ Spec (.of k)).geometricFiberProj)^*ᵃ[ℓ].obj
        ((φ)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) :=
    (Scheme.Hom.geometricFiberMap φ (comp_over φ _))^*ᵃ[ℓ].mapIso
        (weilRealizationHomologySheafCarrierIso k ℓ X K i) ≪≫
      (adicUpperStarCompIso ℓ (Scheme.Hom.geometricFiberMap_comp_geometricFiberProj φ
        (comp_over φ _))).app _
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

/-- **Vanishing on an open.** On an open `U` of `X`, a `k`-scheme through `U → X → Spec k`, the
restriction of `𝓗ⁱK` vanishes exactly when the restriction to `U` of `𝓗ⁱ` of the Weil
realization of `K` does. This is `isZero_upperStar_homologySheaf_weilRealization_iff` for the
inclusion `U.ι`, proved by the same argument. -/
theorem isZero_restrict_curveCohomologySheaf_iff
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) (U : X.left.Opens) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    IsZero ((WeilSheaf.upperStar U.ι).obj
        ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K))) ↔
      IsZero ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  rw [WeilSheaf.isZero_iff_isZero_carrier,
    ← isZero_adicUpperStar_geometricFiberProj_iff (U.toScheme ↘ Spec (.of k))]
  let e : ((WeilSheaf.upperStar U.ι).obj
        ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K))).obj.carrier ≅
      ((U.toScheme ↘ Spec (.of k)).geometricFiberProj)^*ᵃ[ℓ].obj
        ((U.ι)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ X.left K i)) :=
    (Scheme.Hom.geometricFiberMap U.ι (comp_over U.ι _))^*ᵃ[ℓ].mapIso
        (weilRealizationHomologySheafCarrierIso k ℓ X K i) ≪≫
      (adicUpperStarCompIso ℓ (Scheme.Hom.geometricFiberMap_comp_geometricFiberProj U.ι
        (comp_over U.ι _))).app _
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

end Langlands.Henniart.Laumon
