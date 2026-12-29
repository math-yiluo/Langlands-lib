import Langlands.Endoscopy.TransferFactor.WhittakerSign
import Langlands.Representation.LatticeSelfDualityProof
import Langlands.Endoscopy.GenericIntertwining.ContragredientProductProof

/-! # Proof of the determinant sign in the Whittaker normalization -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Langlands.Endoscopy.TransferFactor.Whittaker

open GroupScheme VirtualRepresentation ExactGrothendieckGroup
open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.NonabelianSystem.DeligneHenniart

universe u

private theorem invariant_form {Γ X : Type u} [Group Γ] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : Representation ℤ Γ X)
    [ρ.asGroupHom.ker.FiniteIndex] :
    ∃ b : (ℂ ⊗[ℤ] X) ≃ₗ[ℂ] Module.Dual ℂ (ℂ ⊗[ℤ] X),
      ∀ (g : Γ) (x y : ℂ ⊗[ℤ] X), b (complexAction ρ g x) (complexAction ρ g y) = b x y := by
  let R := ρ.asGroupHom.range
  let : Finite R := Finite.of_surjective _
    (QuotientGroup.quotientKerEquivRange ρ.asGroupHom).surjective
  let τ : R →* (X ≃ₗ[ℤ] X) :=
    (LinearMap.GeneralLinearGroup.generalLinearEquiv ℤ X).toMonoidHom.comp R.subtype
  have hcard : (Nat.card R : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  obtain ⟨b, hb⟩ := Langlands.Representation.latticeSelfDuality ℂ R hcard X τ
  exact ⟨b, fun g => hb (ρ.asGroupHom.rangeRestrict g)⟩

private theorem selfDual_pullback {Γ X W : Type u} [Group Γ] [Group W]
    [TopologicalSpace W] [IsTopologicalGroup W] [AddCommGroup X]
    [Module.Free ℤ X] [Module.Finite ℤ X] (ρ : Representation ℤ Γ X)
    [ρ.asGroupHom.ker.FiniteIndex] (q : W →* Γ)
    (ho : IsOpen ((Representation.asGroupHom (ρ.comp q)).ker : Set W)) :
    let V : Classes W := ofRepresentation _ (continuousAction (ρ.comp q) ho)
    continuousDual V = V := by
  obtain ⟨b, hb⟩ := invariant_form ρ
  dsimp only
  rw [continuousDual_ofRepresentation]
  symm
  apply ofRepresentation_eq_of_equiv
  refine { toLinearEquiv := b, isIntertwining' := ?_ }
  intro w
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change b (complexAction ρ (q w) x) y = b x (complexAction ρ (q w⁻¹) y)
  have hi := hb (q w) x (complexAction ρ (q w⁻¹) y)
  have hc : complexAction ρ (q w) * complexAction ρ (q w⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one]
  have hy : complexAction ρ (q w) (complexAction ρ (q w⁻¹) y) = y :=
    DFunLike.congr_fun hc y
  exact (congrArg (b (complexAction ρ (q w) x)) hy).symm.trans hi

private theorem torus_selfDual {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
    (q : W →* (K ≃ₐ[F] K)) (hq : Continuous q)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (d : GaloisPinningData F K G) :
    continuousDual (torusClass q hq d) = torusClass q hq d := by
  obtain ⟨hfr, hfin⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite d.isSplitTorus
  have ht : IsTorus d.torus.toGrp := ⟨K, inferInstance, inferInstance, d.isSplitTorus⟩
  obtain ⟨E, hE, hfix⟩ :=
    characterLattice.exists_finiteDimensional_galoisRepresentation_eq_self (K := K) d.torus ht
  let ρ := characterLattice.galoisRepresentation F K d.torus
  have : E.fixingSubgroup.FiniteIndex := by
    rw [Subgroup.finiteIndex_iff, ← IntermediateField.finrank_eq_fixingSubgroup_index]
    exact Module.finrank_pos.ne'
  have : ρ.asGroupHom.ker.FiniteIndex := by
    apply Subgroup.finiteIndex_of_le (H := E.fixingSubgroup)
    intro g hg
    exact MonoidHom.mem_ker.mpr (Units.ext (LinearMap.ext (hfix g hg)))
  exact selfDual_pullback ρ q (openKernel q d.torus ht hq)

private theorem selfDual_sign {p : ℕ} [Fact p.Prime] (B : PadicField.{u} p)
    (e : ReciprocityFamily B) (ε : NonabelianSystem.Assignment.{u,u} B)
    (hε : NonabelianSystem.IsSystem B e ε) (E : Extension B)
    (ψ : AdditiveCharacter B E) (μ : SelfDualMeasure B E ψ)
    (V : Virtual.{u,u} B E) (hdual : continuousDual V = V) :
    let δ := fieldDeterminant B e E V (-1)
    conditionalLanglandsConstant B e ε hε E ψ μ V ^ 2 = δ ∧ (δ = 1 ∨ δ = -1) := by
  let := (fieldData B E).topology
  let := (fieldData B E).valuativeRel
  let := (fieldData B E).localField
  obtain ⟨w, hw⟩ := exists_reciprocityUnits_eq B e E (-1)
  have he := GenericIntertwining.contragredientProduct.{u,u} B e ε hε E ψ μ w hw V
  rw [hdual] at he
  have hd := fieldDeterminant_reciprocityUnits B e E V w
  rw [hw] at hd
  constructor
  · rw [sq]
    exact he.trans hd.symm
  · let δ := fieldDeterminant B e E V
    have hsq : δ (-1) ^ 2 = 1 := by rw [← map_pow, neg_one_sq, map_one]
    have hc : (δ (-1) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hsq, Units.val_one]
    exact (sq_eq_one_iff.mp hc).imp (fun h => Units.ext h) (fun h => Units.ext h)

theorem epsilonSign : EpsilonSignStatement := by
  intro p _ B e ε hε E ψ μ K _ _ _ q hq G H _ _ dG dH
  have hdual : continuousDual (virtualClass q hq dG dH) = virtualClass q hq dG dH := by
    rw [virtualClass, map_sub, torus_selfDual, torus_selfDual]
  exact selfDual_sign B e ε hε E ψ μ (virtualClass q hq dG dH) hdual

end Langlands.Endoscopy.TransferFactor.Whittaker
