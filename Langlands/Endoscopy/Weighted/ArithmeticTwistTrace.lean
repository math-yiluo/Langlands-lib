import Langlands.Endoscopy.Weighted.CharacterTwistAverage

/-! # Arithmetic Frobenius twists and traces on simultaneous character spaces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TwistAverage
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.GroupScheme GaloisPoint
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Counting
open scoped CategoryTheory.MonObj Classical
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

section Reversal
variable {P M : Type*} [CommGroup P] [MulAction P M] (σ : P ≃* P) (τ : M ≃ M)

/-- Reverse the direction of Frobenius in the fixed-point equation. -/
def reverseTwist (he : ∀ p m, τ (p • m) = σ p • τ m) (p : P) : FixedTwist p τ.symm ≃ FixedTwist (σ p)⁻¹ τ :=
  Equiv.subtypeEquivRight fun x => by
    rw [← τ.injective.eq_iff, he, τ.apply_symm_apply, inv_smul_eq_iff, eq_comm]

end Reversal

variable {S : Type*} [AddCommGroup S] [Fintype S]

theorem coefficient_neg (f : S → ℂ) (ψ : AddChar S ℂ) :
    coefficient (fun l => f (-l)) (-ψ) = coefficient f ψ := by
  unfold coefficient
  congr 1
  refine Fintype.sum_equiv (Equiv.neg S) _ _ fun l => ?_
  rfl

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (a : SchemeAction G.toGrp X) (j : PadicAlgCl ℓ ≃+* ℂ)
  (idx : Classes k G ≃* Multiplicative S)
local notation "σ₀" => geometricFrobeniusOnPoints k G.toGrp
local notation "cl" => Langlands.GroupTheory.twistClass (σ₀)

/-- The pullback character in the convention with arithmetic Frobenius on points. -/
def arithmeticCharacter (ψ : AddChar S ℂ) : geometricPoints k G →* (PadicAlgCl ℓ)ˣ :=
  (projectorCharacter j (idx.toMonoidHom.comp (classMap k G)) (-ψ)).comp (componentProjection k G)

omit [Fintype S] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    [QuasiCompact G.X.hom] in
theorem arithmeticCharacter_apply (ψ : AddChar S ℂ) (p : geometricPoints k G) :
    j (arithmeticCharacter ℓ k G j idx ψ p : PadicAlgCl ℓ) = ψ (idx ((cl) p)).toAdd := by
  unfold arithmeticCharacter
  rw [MonoidHom.comp_apply, projectorCharacter_apply, AddChar.neg_apply, neg_neg]
  rfl

/-- The number of points fixed by the translate of arithmetic Frobenius. -/
def arithmeticCount (p : geometricPoints k G) : ℂ :=
  letI := geometricAction k G a
  Nat.card (FixedTwist p (pointFrobenius k X).symm)

variable (r : S → geometricPoints k G)
  (hr : ∀ l, (idx (Langlands.GroupTheory.twistClass
    (geometricFrobeniusOnPoints k G.toGrp) (r l))).toAdd = l)

include hr in
theorem arithmetic_character (ψ : AddChar S ℂ) :
    let χ := arithmeticCharacter ℓ k G j idx ψ
    ∃ F : CharacterOperators ℓ k G a χ, IsCharacterFrobenius ℓ k G a χ F ∧
      coefficient (fun l => arithmeticCount k G a (r l)) ψ = j (characterTrace ℓ k G a χ F) := by
  let := geometricAction k G a
  let g (l : S) := ((σ₀) (r (-l)))⁻¹
  have hg : ∀ l, (idx ((cl) (g l))).toAdd = l := by
    intro l
    have h : (cl) ((σ₀) (r (-l))) = (cl) (r (-l)) := classMap_fixed k G _
    unfold g
    rw [map_inv, h, map_inv]
    change -(idx ((cl) (r (-l)))).toAdd = l
    rw [hr, neg_neg]
  rw [← coefficient_neg]
  exact character_of_representatives (fun l => arithmeticCount k G a (r (-l))) ℓ k G a j idx g hg
    (fun l => congrArg Nat.cast (Nat.card_congr
      (reverseTwist (σ₀) (pointFrobenius k X) (geometricAction_frobenius k G a) (r (-l))).symm)) (-ψ)

include hr in
/-- The action character in each degree has Frobenius operators whose alternating traces
expand the arithmetic twist counts. -/
theorem arithmetic_expansion :
    ∃ F : ∀ ψ, CharacterOperators ℓ k G a (arithmeticCharacter ℓ k G j idx ψ),
      (∀ ψ, IsCharacterFrobenius ℓ k G a (arithmeticCharacter ℓ k G j idx ψ) (F ψ)) ∧
      ∀ l, ∑ ψ : AddChar S ℂ, ψ l * j (characterTrace ℓ k G a
        (arithmeticCharacter ℓ k G j idx ψ) (F ψ)) = arithmeticCount k G a (r l) := by
  choose F hF he using fun ψ => arithmetic_character ℓ k G a j idx r hr ψ
  refine ⟨F, hF, fun l => ?_⟩
  simp_rw [← he]
  exact evaluate (fun l => arithmeticCount k G a (r l)) l

end Langlands.Endoscopy.Weighted.TwistAverage
