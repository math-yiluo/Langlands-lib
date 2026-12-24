import Langlands.GroupTheory.ContinuousH1Finiteness
import Langlands.Endoscopy.LocalDuality.InnerFormH1FiniteStatement
import Langlands.Endoscopy.Rigid.ArchimedeanGalois
import Langlands.LocalField.FiniteGaloisCocyclesProof
import Langlands.GroupScheme.ComponentGaloisContinuityProof

/-! # The Galois group and the twisted action on `K`-points of an inner form -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality.InnerFormGalois

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj
open Langlands.GroupTheory.ContinuousH1 Langlands.AlgebraicGeometry.PointTopology

universe u

section Cocycles

variable (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- For `F` a nonarchimedean local field of characteristic `0`, or `F ≅ ℝ`, or `F ≅ ℂ`, and `K`
a separable closure of `F`, every smooth action of `Gal(K/F)` on a finite group has finitely many
locally constant cocycles. -/
theorem hasFiniteCocycles
    (hF : (∃ (v : ValuativeRel F) (t : TopologicalSpace F),
        @IsNonarchimedeanLocalField F _ v t ∧ CharZero F) ∨
      Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) :
    HasFiniteCocycles.{u, u} (K ≃ₐ[F] K) := by
  intro W _ _ act hact
  rcases hF with ⟨v, t, hloc, hchar⟩ | hF
  · let := v
    let := t
    have := hloc
    have := hchar
    let : TopologicalSpace W := ⊥
    have : DiscreteTopology W := ⟨rfl⟩
    refine (Langlands.LocalField.finiteContinuousGaloisCocycles F K W act
      fun x => (hact x).continuous).subset ?_
    rintro b ⟨hbl, hb⟩
    exact ⟨hb, hbl.continuous⟩
  · have := Langlands.Endoscopy.Rigid.ArchimedeanGalois.finite_of_archimedean
      (F := F) (K := K) hF
    exact Set.toFinite _

end Cocycles

section Smooth

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The Galois action on `G(K)` is the coefficient action `σ • g`. -/
theorem smul_def (σ : K ≃ₐ[F] K) (g : G.affinePoints (CommAlgCat.of F K)) :
    σ • g = GaloisPoint.conjugate F K G σ g := rfl

/-- For an affine group of finite type, every `K`-point is fixed by the fixing subgroup of a
finite subextension, so its Galois orbit map is locally constant. -/
theorem isLocallyConstant_smul [Algebra.IsAlgebraic F K] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (g : G.affinePoints (CommAlgCat.of F K)) :
    IsLocallyConstant fun σ : K ≃ₐ[F] K => σ • g := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Algebra.FiniteType F (AffineCoordinateRing F G.X) :=
    (affineCoordinate_finiteType_iff F G.X).mpr
      inferInstance
  obtain ⟨E, hE, hfix⟩ := Langlands.GroupScheme.IdentityComponent.exists_finite_fixing_algHoms
    F K (Index := PUnit.{u + 1}) fun _ => GaloisPoint.coordinates F G K g
  have hfixg : ∀ σ ∈ E.fixingSubgroup, σ • g = g := by
    intro σ hσ
    apply (GaloisPoint.coordinates F G K).injective
    ext a
    rw [smul_def, GaloisPoint.coordinates_conjugate]
    exact DFunLike.congr_fun (hfix σ hσ PUnit.unit) a
  have := hE
  rw [IsLocallyConstant.iff_exists_open]
  intro τ
  refine ⟨(τ * ·) '' (E.fixingSubgroup : Set (K ≃ₐ[F] K)),
    (Homeomorph.mulLeft τ).isOpenMap _ E.fixingSubgroup_isOpen,
    ⟨1, E.fixingSubgroup.one_mem, mul_one τ⟩, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  change (τ * σ) • g = τ • g
  rw [mul_smul, hfixg σ hσ]

end Smooth

section Inner

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G Z : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ G)

/-- The image of a `K`-point under a central homomorphism commutes with every `K`-point. -/
theorem commute_target (hz : IsCentral z) (x : Z.affinePoints (CommAlgCat.of F K))
    (h : G.affinePoints (CommAlgCat.of F K)) :
    Commute (Z.affinePointsTarget z (CommAlgCat.of F K) x) h := by
  rw [affinePointsTarget_apply]
  exact commute_of_mem_center (hz _ x) h

variable (c : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K))

/-- The defect of `c` is central. -/
theorem defect_commute (hz : IsCentral z)
    (hc : ∀ σ τ : K ≃ₐ[F] K, ∃ x : Z.affinePoints (CommAlgCat.of F K),
      Z.affinePointsTarget z (CommAlgCat.of F K) x = (c (σ * τ))⁻¹ * (c σ * σ • c τ))
    (σ τ : K ≃ₐ[F] K) (h : G.affinePoints (CommAlgCat.of F K)) :
    Commute ((c (σ * τ))⁻¹ * (c σ * σ • c τ)) h := by
  obtain ⟨x, hx⟩ := hc σ τ
  rw [← hx]
  exact commute_target z hz x h

/-- The twisted action `σ ⋆ g = c(σ) σ(g) c(σ)⁻¹` of `Gal(K/F)` on `G(K)`, a homomorphism to
the automorphism group because the defect of `c` is central. -/
def innerAct (hz : IsCentral z)
    (hc : ∀ σ τ : K ≃ₐ[F] K, ∃ x : Z.affinePoints (CommAlgCat.of F K),
      Z.affinePointsTarget z (CommAlgCat.of F K) x = (c (σ * τ))⁻¹ * (c σ * σ • c τ)) :
    (K ≃ₐ[F] K) →* MulAut (G.affinePoints (CommAlgCat.of F K)) where
  toFun σ := MulAut.conj (c σ) * MulDistribMulAction.toMulAut (K ≃ₐ[F] K) _ σ
  map_one' := by
    refine MulEquiv.ext fun g => ?_
    have h1 := (defect_commute z c hz hc 1 1 g).eq
    simp only [mul_one, one_smul, inv_mul_cancel_left] at h1
    change c 1 * (1 : K ≃ₐ[F] K) • g * (c 1)⁻¹ = g
    rw [one_smul, h1, mul_inv_cancel_right]
  map_mul' σ τ := by
    refine MulEquiv.ext fun g => ?_
    have hd := (defect_commute z c hz hc σ τ ((σ * τ) • g)).eq
    change c (σ * τ) * (σ * τ) • g * (c (σ * τ))⁻¹ =
      c σ * σ • (c τ * τ • g * (c τ)⁻¹) * (c σ)⁻¹
    rw [smul_mul', smul_mul', smul_inv', ← mul_smul]
    have ha : c σ * σ • c τ = c (σ * τ) * ((c (σ * τ))⁻¹ * (c σ * σ • c τ)) := by group
    calc c (σ * τ) * (σ * τ) • g * (c (σ * τ))⁻¹
        = c (σ * τ) * (((c (σ * τ))⁻¹ * (c σ * σ • c τ)) * (σ * τ) • g *
            ((c (σ * τ))⁻¹ * (c σ * σ • c τ))⁻¹) * (c (σ * τ))⁻¹ := by
          rw [hd]; group
      _ = (c σ * σ • c τ) * (σ * τ) • g * (c σ * σ • c τ)⁻¹ := by group
      _ = c σ * (σ • c τ * (σ * τ) • g * (σ • c τ)⁻¹) * (c σ)⁻¹ := by group

variable (hz : IsCentral z)
  (hc : ∀ σ τ : K ≃ₐ[F] K, ∃ x : Z.affinePoints (CommAlgCat.of F K),
    Z.affinePointsTarget z (CommAlgCat.of F K) x = (c (σ * τ))⁻¹ * (c σ * σ • c τ))

theorem innerAct_apply (σ : K ≃ₐ[F] K) (g : G.affinePoints (CommAlgCat.of F K)) :
    innerAct z c hz hc σ g = c σ * σ • g * (c σ)⁻¹ := rfl

/-- The twisted action is smooth when `c` is locally constant and `G` is affine of finite
type. -/
theorem innerAct_isSmooth [Algebra.IsAlgebraic F K] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hcl : IsLocallyConstant c) :
    Langlands.GroupTheory.ContinuousH1.IsSmooth (innerAct z c hz hc) := by
  intro g
  show IsLocallyConstant fun σ => c σ * σ • g * (c σ)⁻¹
  exact (hcl.comp₂ (isLocallyConstant_smul g) (· * ·)).comp₂ (hcl.comp (·⁻¹)) (· * ·)

/-- Finiteness of `H¹` for the twisted action is the conclusion of the target statement. -/
theorem conclusion_of_hasFiniteH1 (h : HasFiniteH1 (innerAct z c hz hc)) :
    ∃ (n : ℕ) (r : Fin n → (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K)),
      ∀ b : (K ≃ₐ[F] K) → G.affinePoints (CommAlgCat.of F K), IsLocallyConstant b →
        (∀ σ τ, b (σ * τ) = b σ * (c σ * σ • b τ * (c σ)⁻¹)) →
        ∃ (i : Fin n) (g : G.affinePoints (CommAlgCat.of F K)),
          ∀ σ, b σ = g⁻¹ * r i σ * (c σ * σ • g * (c σ)⁻¹) :=
  h

end Inner

end Langlands.Endoscopy.LocalDuality.InnerFormGalois
