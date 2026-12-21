import Langlands.Stabilization.Local.Weighted.Expansions.Rho
import Langlands.Stabilization.Local.Weighted.CorrectionLimit

/-! # From corrected rows to a tensor expansion on a semisimple fibre -/

open Classical Filter Langlands.GMFamily Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.LogGerm Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w z s y

/-- The linear and analytic implication in MW II.3.2(ii). The restrictions `r`
fix the induction kernels. Each `w L` acts on the corresponding quotient. -/
def OrbitalExpansionStatement : Prop :=
  ∀ (A : Tests.{u,v}) (p : Filter A.Index) (ι : Type z)
    (B : Module.Basis ι ℂ (geometricAt A p))
    (F : Type s) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ {E : Type y} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
      ∀ (q : ι → a → ℝ) (χ : a → I → ℤ) (e : (I → ℝ) →ₗ[ℝ] a),
        let X := fun β : I → ℤ => e (fun i => (β i : ℝ))
        (∀ α ∈ (restrictedRoots a R).erase 0, χ α ∈ S ∧ X (χ α) = α) →
        ∀ (T : Submodule ℝ E → Type w) [∀ L, AddCommGroup (T L)] [∀ L, Module ℂ (T L)]
          (r : ∀ L, T L →ₗ[ℂ] A.Q)
          (w : ∀ L, Module.Dual ℂ (geometricAt A p ⧸ orbitalAnn p (r L)))
          (f : Submodule ℝ E → geometricAt A p →ₗ[ℂ] (Torus F I → ℂ)),
          let c := fun i t => correctionFamily a (fun α => q i α • α) (perturbationBase a F χ t)
          let roots := fun L : Submodule ℝ E => R.filter fun β => restrictedRoot L β = 0
          let C := fun L => ((restrictedRoots a (roots L)).erase 0).image χ
          let n := fun L : Submodule ℝ E => Module.finrank ℝ a - Module.finrank ℝ L
          let b := fun L i D => (2 : ℝ)⁻¹ ^ n L *
            basisWeight (fun β => innerₗ a (X β)) (fun β => q i (X β) • X β) D
          (∀ i L, L ∈ leviSpaces R a →
            Equivalent S d (fun _ => w L ((orbitalAnn p (r L)).mkQ (B i))) (fun t =>
              ∑ K ∈ leviSpaces R L,
                familyZeroValue (roots K) L (inducedFamily (roots K) L a (c i t)) * f K (B i) t)) →
          ∃ hb : ∀ L J i, germ F I (classSum F (C L) (n L) J (b L i)) ∈ U F (C L) (n L) J,
            ∀ γ, ∃ g, Equivalent S d (f a γ) g ∧ germ F I g =
              ∑ L ∈ leviSpaces R a, ∑ J ∈ classes (C L) (n L),
                let V := U F (C L) (n L) J
                let ρ := inverseRhoJ p (r L) B F (C L) (n L) J (b L) (hb L J)
                (TensorProduct.rid ℂ V ((w L).lTensor V (ρ γ))).val

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.OrbitalExpansionStatement
