import Langlands.GroupScheme.UnramifiedSubgroupCosetStatement
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothDescentProof
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery

/-! # Correcting a transporter by an integral subgroup -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme

open Langlands.LocalGalois.Separable GaloisPointComparison GaloisPoint

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section
variable {k : Type u} [Field k] {H G : GroupScheme (Spec (CommRingCat.of k))}
    (j : H ⟶ G) (E K : Type u) [Field E] [Field K] [Algebra k E] [Algebra k K]
    [Algebra E K] [IsScalarTower k E K]

private theorem target_conjugate (σ : E ≃ₐ[k] E) (x : H.affinePoints (CommAlgCat.of k E)) :
    H.affinePointsTarget j (CommAlgCat.of k E) (conjugate k E H σ x) =
    conjugate k E G σ (H.affinePointsTarget j (CommAlgCat.of k E) x) :=
  (DFunLike.congr_fun
    (affinePointsTarget_naturality H j (CommAlgCat.ofHom σ.toAlgHom)) x).symm

private theorem target_extend (x : H.affinePoints (CommAlgCat.of k E)) :
    H.affinePointsTarget j (CommAlgCat.of k K) (relativeExtend k E K H x) =
    relativeExtend k E K G (H.affinePointsTarget j (CommAlgCat.of k E) x) :=
  (DFunLike.congr_fun
    (affinePointsTarget_naturality H j (CommAlgCat.ofHom (IsScalarTower.toAlgHom k E K))) x).symm

/-- An ambient point defined over `E` has its unique subgroup lift defined over `E`. -/
private theorem lift_over_field [Mono j.hom.hom] [IsAffine G.X.left] [IsAffine H.X.left]
    [IsGalois E K] (z : G.affinePoints (CommAlgCat.of k E))
    (x : H.affinePoints (CommAlgCat.of k K))
    (hx : H.affinePointsTarget j (CommAlgCat.of k K) x = relativeExtend k E K G z) :
    ∃ y : H.affinePoints (CommAlgCat.of k E),
      H.affinePointsTarget j (CommAlgCat.of k E) y = z ∧ relativeExtend k E K H y = x := by
  have hfixed : x ∈ relativeFixedSubgroup k E K H := by
    intro σ
    apply (cancel_mono j.hom.hom).mp
    change H.affinePointsTarget j (CommAlgCat.of k K) (conjugate k K H (σ.restrictScalars k) x) =
      H.affinePointsTarget j (CommAlgCat.of k K) x
    rw [target_conjugate, hx]
    exact relativeConjugate_extend k E K G σ z
  let y := relativeAlgebraicDescend k E K H ⟨x, hfixed⟩
  have hy : relativeExtend k E K H y = x := relativeExtend_relativeAlgebraicDescend k E K H _
  refine ⟨y, relativeExtend_injective k E K G ?_, hy⟩
  rw [← target_extend, hy, hx]

end

set_option maxHeartbeats 1200000 in
/-- Descend the model, lift the discrepancies at a finite level, and correct there. -/
theorem unramifiedSubgroupCoset : UnramifiedSubgroupCosetStatement.{u} := by
  intro F _ _ _ _ G _ _ H _ j _ N hN hconn hstable
  obtain ⟨M, hM, ⟨e⟩⟩ := IntegralModel.unramifiedSmoothModelDescent F H N hN hstable
  have hMc := M.hasConnectedSpecialFibre_of_unramified_iso e hconn
  rw [← e.integralPoints_eq]
  intro g hg
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let x := baseChangeCoeffEquiv F (inertiaFixedField F) G g
  obtain ⟨E, hfin, hgal, hE, xE, hxE⟩ := GaloisPoint.exists_finiteUnramified_definition G x
  let := hfin
  let := hgal
  let : Algebra E (inertiaFixedField F) := (IntermediateField.inclusion hE).toAlgebra
  have : IsScalarTower F E (inertiaFixedField F) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsGalois E (inertiaFixedField F) := IsGalois.tower_top_of_isGalois F E _
  have hxE' : relativeExtend F E (inertiaFixedField F) G xE = x := hxE
  let z : (E ≃ₐ[F] E) → G.affinePoints (CommAlgCat.of F E) :=
    fun σ => xE⁻¹ * conjugate F E G σ xE
  have hlift : ∀ σ, ∃ y : H.affinePoints (CommAlgCat.of F E),
      H.affinePointsTarget j (CommAlgCat.of F E) y = z σ ∧ M.HasIntegralCoordinates E y := by
    intro σ
    obtain ⟨u, hu, huj⟩ := hg (σ.liftNormal (inertiaFixedField F))
    have hj := congrArg (baseChangeCoeffEquiv F (inertiaFixedField F) G) huj
    rw [baseChangeCoeffEquiv_map, map_mul, map_inv, baseChangeCoeffEquiv_rationalConjugate] at hj
    obtain ⟨y, hy, hyu⟩ := lift_over_field j E (inertiaFixedField F) (z σ)
      (baseChangeCoeffEquiv F (inertiaFixedField F) H u) (by
        unfold z
        rw [hj, map_mul, map_inv, relativeExtend_conjugate_lift, hxE'])
    refine ⟨y, hy, IntegralModel.hasIntegralCoordinates_of_relativeExtend M
      (L := inertiaFixedField F) y ?_⟩
    rw [hyu, ← M.mem_baseChangeUnramified_integralPoints_iff, MulEquiv.symm_apply_apply]
    exact hu
  choose c hcj hcint using hlift
  have hc : ∀ σ τ, c (σ * τ) = c σ * conjugate F E H σ (c τ) := by
    intro σ τ
    apply (cancel_mono j.hom.hom).mp
    change H.affinePointsTarget j (CommAlgCat.of F E) (c (σ * τ)) =
      H.affinePointsTarget j (CommAlgCat.of F E) (c σ * conjugate F E H σ (c τ))
    rw [map_mul, target_conjugate, hcj, hcj, hcj]
    simp only [z, conjugate_mul, map_mul, map_inv]
    group
  obtain ⟨f, hf, hcf⟩ := localUnramifiedIntegralCocycleVanishing F H M hM hMc E hE c hc hcint
  let fG := H.affinePointsTarget j (CommAlgCat.of F E) f
  have hfixed : xE * fG ∈ fixedSubgroup F E G := by
    intro σ
    have he := hcj σ
    rw [hcf σ, map_mul, map_inv, target_conjugate] at he
    change fG * (conjugate F E G σ fG)⁻¹ = xE⁻¹ * conjugate F E G σ xE at he
    rw [map_mul]
    calc
      _ = xE * ((xE⁻¹ * conjugate F E G σ xE) * conjugate F E G σ fG) := by group
      _ = xE * fG := by rw [← he]; group
  let y := descend F E G ⟨xE * fG, hfixed⟩
  have hy : extend F E G y = xE * fG := extend_descend F E G _
  let h := relativeExtend F E (inertiaFixedField F) H f
  have hh : M.HasIntegralCoordinates (inertiaFixedField F) h := by
    intro a
    have hi := hf a
    rw [← coordinates_apply] at hi ⊢
    rw [coordinates_relativeExtend]
    exact hi.map ((IsScalarTower.toAlgHom F E (inertiaFixedField F)).restrictScalars 𝒪[F])
  let u := (baseChangeCoeffEquiv F (inertiaFixedField F) H).symm h
  refine ⟨_, ⟨u, (M.mem_baseChangeUnramified_integralPoints_iff h).mpr hh, rfl⟩,
    (rationalCoeffEquiv F G).symm y, ?_⟩
  apply (baseChangeCoeffEquiv F (inertiaFixedField F) G).injective
  rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply, map_mul,
    baseChangeCoeffEquiv_map, ← relativeExtend_extend F E (inertiaFixedField F), hy, map_mul, hxE']
  unfold u h
  rw [MulEquiv.apply_symm_apply, target_extend]

end Langlands.GroupScheme
