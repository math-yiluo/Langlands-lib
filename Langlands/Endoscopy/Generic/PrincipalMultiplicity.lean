import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Generic.PrincipalDescent
import Langlands.Endoscopy.Generic.OuterExpansion

/-! # Whittaker multiplicity from the principal character relation -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker Tempered ECR
open scoped _root_.Topology

universe u v w i g r o t a h x k l j m n p q

/-- Apply the principal relation to the sum over the entire connected family.
The comparison may use a projected matching relation and averaged charts. -/
def PrincipalMultiplicityStatement : Prop :=
  ∀ {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {P : ECR.Parameter.{u,v,w,i} C}
    (packet : Spectrum.PacketAt.{u,v,w,i,g,r,o} S P) (L : Principal.{u,v,w,i,g,r,t,a} S P)
    {H : Type h} [TopologicalSpace H] {X : Type x} [TopologicalSpace X]
    {O : Type k} [Fintype O] (A : RegularChart H X O) (D : Distribution H)
    (c : O → ℂ) (d : ℝ) (z : ℂ) (Δ : O → ℂ)
    {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type l} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    {I : Type j} [Fintype I] {ρ : CharacterFamily.{l,j,m} G I} {J : Type n} [Fintype J]
    (M : GermModel.{l,j,m,n,p} ψ μ ρ J) [ContinuousSMul G M.Y]
    {b : ℕ} (f : M.Y → Fin b → F) (s : ℕ → Fˣ) (B : ℕ → SchwartzBruhat M.Y → SchwartzBruhat G)
    (π : Module.End ℂ (SchwartzBruhat G)) (R : PrincipalTests L H G),
    let T := ∑ i, Character.distribution μ (ρ.rep i) (ρ.adm i)
    let B₀ : RegularChart G M.Y J :=
      ⟨B, fun j => (M.D.regular j).comp (pairingFourierSB ψ M.symm M.nondeg M.dY)⟩
    M.OrbitFiber f → M.Orbital → Tendsto (fun n => (s n : F)) atTop (𝓝 0) → M.Scaled s B →
    (π = 1 ∨ ∃ (a : G ≃ₜ* G) (τ : Module.End ℂ (SchwartzBruhat M.Y)),
      π = outerAverage a ∧ OuterCompatible (M.expansion s B) a τ) →
    R.Realizes packet D T → ECR1Statement packet L → A.HasLimit D c →
    LinearIndependent ℂ A.regular → (B₀.projected π).AdjointTests R.Matches →
    A.Transfers (B₀.projected π) R.Matches d z Δ → (∃ r, ‖c r‖ = d) →
    ∀ j, ‖∑ i, M.D.coeff i j‖ = 1 ∧
      ∀ (U : Subgroup G) (χ : U →* ℂˣ),
        WhittakerLattices.{l,0,0,q} μ U χ ψ M.symm M.nondeg M.dY M.e (M.x j)
          (M.D.regular j) M.D.dim →
        GermModel.AtOrbit.{l,j,m,n,p,q} M j U χ ∧
        (∀ i, M.D.coeff i j = indicator (Nontrivial (functionals U χ (ρ.rep i)))) ∧
        ∃! i, Nontrivial (functionals U χ (ρ.rep i))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.PrincipalMultiplicityStatement
