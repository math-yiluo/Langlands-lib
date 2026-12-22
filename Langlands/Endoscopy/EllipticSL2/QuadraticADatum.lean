import Langlands.Endoscopy.EllipticSL2.SplittingBoundary
import Langlands.Endoscopy.LocalDuality.QuadraticCharacter
import Langlands.Endoscopy.TransferFactor.MaximalTorus

/-! # Quadratic a-data oriented by the transported simple root -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 250000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TransferFactor
open scoped _root_.CategoryTheory.MonObj Classical MatrixGroups QuadraticAlgebra

variable {F K : Type} [Field F] [CharZero F] [Field K] [CharZero K] [Algebra F K]
  [IsSepClosure F K] {d : F} [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K)

local notation "H" => schemeTorus d
local notation "X" => splitCharacters F K (H)
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)
local notation "coord" => quadraticCharacterCoordinate F (Extension d) K (deg) τ
local notation "u" => τ ω

omit [CharZero F] [IsSepClosure F K] in
/-- The unit assigned to the positive character. -/
def positiveUnit (s : Fˣ) : Kˣ :=
  Units.mk0 (2 * (u) * algebraMap F K s) (mul_ne_zero
    (mul_ne_zero (by norm_num) (eval_omega_ne_zero τ))
    ((map_ne_zero_iff _ (algebraMap F K).injective).mpr s.ne_zero))

/-- Give the characters on the same side of zero as `α` the value `2τ(ω)s`.
On the opposite side take its negative. Only nonzero characters enter the laws. -/
def orientedADatum (s : Fˣ) (α β : X) : Kˣ :=
  if 0 < coord β ↔ 0 < coord α then positiveUnit τ s else -(positiveUnit τ s)

theorem orientedADatum_self (s : Fˣ) (α : X) :
    (orientedADatum τ s α α : K) = 2 * (u) * algebraMap F K s := by
  rw [orientedADatum, ite_eq_left Iff.rfl]
  rfl

theorem orientedADatum_neg (s : Fˣ) (α β : X) (hβ : β ≠ 0) :
    (orientedADatum τ s α (-β) : K) = -(orientedADatum τ s α β : K) := by
  have hn : coord β ≠ 0 := fun he => hβ ((coord).injective (he.trans (coord).map_zero.symm))
  have hi : (0 < coord (-β) ↔ 0 < coord α) ↔ ¬ (0 < coord β ↔ 0 < coord α) := by
    rw [AddEquiv.map_neg]
    omega
  unfold orientedADatum
  by_cases h : 0 < coord β ↔ 0 < coord α
  · rw [ite_eq_right (fun e => hi.mp e h), ite_eq_left h, Units.val_neg]
  · rw [ite_eq_left (hi.mpr h), ite_eq_right h, Units.val_neg, neg_neg]

theorem orientedADatum_galois (s : Fˣ) (α β : X) (hβ : β ≠ 0) (σ : K ≃ₐ[F] K) :
    (orientedADatum τ s α (characterLattice.galoisRepresentation F K H σ β) : K) =
      σ (orientedADatum τ s α β : K) := by
  have h := quadratic_character_action F (Extension d) K (deg) τ σ⁻¹ β
  rw [inv_inv, fixes_embedding_iff τ σ⁻¹] at h
  have he : σ⁻¹ (u) = u ↔ σ (u) = u := by
    change σ.symm (u) = u ↔ _
    rw [σ.symm_apply_eq, eq_comm]
  rw [h]
  by_cases hs : σ (u) = u
  · rw [ite_eq_left (he.mpr hs)]
    unfold orientedADatum
    split <;> simp only [positiveUnit, Units.val_neg, Units.val_mk0, map_neg, map_mul,
      map_ofNat, hs, σ.commutes]
  · have hs' : σ (u) = -(u) := by
      have hsq : σ (u) ^ 2 = (u) ^ 2 := by rw [← map_pow, eval_omega_sq, σ.commutes]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hsq).resolve_left hs
    rw [ite_eq_right (mt he.mp hs), orientedADatum_neg τ s α β hβ]
    unfold orientedADatum
    split <;> simp only [positiveUnit, Units.val_neg, Units.val_mk0, map_neg, map_mul,
      map_ofNat, hs', σ.commutes, mul_neg, neg_mul, neg_neg]

theorem isADatum_oriented (s : Fˣ) (α : X)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] (i : (H).toGrp ⟶ G) :
    IsADatum (characterLattice.galoisRepresentation F K H)
      (rootFinset K (T := H) i) (orientedADatum τ s α) := by
  have hn : ∀ β ∈ rootFinset K (T := H) i, β ≠ 0 := by
    intro β hβ
    unfold rootFinset at hβ
    split at hβ
    · rw [Set.Finite.mem_toFinset] at hβ
      exact hβ.1
    · exact False.elim (Finset.notMem_empty _ hβ)
  exact ⟨fun σ β hβ => orientedADatum_galois τ s α β (hn β hβ) σ,
    fun β hβ => orientedADatum_neg τ s α β (hn β hβ)⟩

end Langlands.Endoscopy.EllipticSL2
