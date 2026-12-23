import Langlands.Endoscopy.LieTrace.OrdinaryGeometry

/-! # Change of the Weil index on symmetric root orbits -/

namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieTrace HarmonicAnalysis TransferFactor
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

open Classical in
/-- The Cartan contributes its own change of Weil index. Each symmetric Galois
orbit of roots contributes the norm character at the ratio of root values. -/
def WeilRootChangeStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [CharZero K]
    [Algebra F K] [IsAlgClosure F K] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (ψ ψ' : UnitaryAdditiveCharacter F) (P : Kernel G ψ) (Q : Kernel G ψ')
      (τ : Space G ≃ₗ[F] Space G),
      (∀ v w, ψ'.complex (Q.pairing.form v w) = ψ.complex (P.pairing.form v (τ w))) →
      ∀ x : Space G, Regular G x → Nonempty (RegularChart x) ∧
      ∀ X : RegularChart x,
        let ρ := characterLattice.galoisRepresentation F K X.T
        let R := rootFinset K X.i
        let value := fun (v : lieKernel X.T.toGrp F) (α : splitCharacters F K X.T) =>
          let T := X.T.toGrp
          let w := (Lie.kernelBaseChangeEquiv F K T K).symm
            (lieKernelMap T (Algebra.ofId F K) v)
          (Lie.characterValue α w.val : DualNumber K).snd
        let cartanIndex := Theta.weilIndex
          (fun v : Cartan G x => ψ.complex (P.pairing.form v.val v.val / 2))
        let cartanIndex' := Theta.weilIndex
          (fun v : Cartan G x => ψ'.complex (Q.pairing.form v.val v.val / 2))
        ∃ (t' : lieKernel X.T.toGrp F) (a a' : splitCharacters F K X.T → Kˣ),
          Lie.targetMap X.i F t' = (τ x).toMul ∧
          IsADatum ρ R a ∧ IsADatum ρ R a' ∧
          (∀ α ∈ R, (a α : K) = value X.t α ∧ (a' α : K) = value t' α) ∧
          ‖cartanIndex‖ = 1 ∧ ‖cartanIndex'‖ = 1 ∧
          Q.gamma * cartanIndex = P.gamma * cartanIndex' *
            ∏ O ∈ (orbits ρ R).filter (fun O => IsSymmetric ρ O.out),
              if IsRootNorm ρ O.out (a' O.out / a O.out) then (1 : ℂ) else -1

end Langlands.Endoscopy.LieKernel
