import Langlands.Endoscopy.Tempered.ResidualClassesStatement
import Langlands.Endoscopy.Tempered.LeviFixedClassesStatement
import Langlands.Endoscopy.Tempered.CycleNormalizationStatement

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange Whittaker
open Langlands.Endoscopy.Classification Packet
universe u v w i g r o l e m y d h b x

/-- From the component of the residual packet and the GL cycles to the fixed
classes and the weighted sum in the connected Levi coordinates. -/
def ClassicalClassesStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K),
    0 < x.G.degree → B.Paired x → (B.packet x).MultiplicityFree →
    ∀ (s : Packet.A (B.P x).I) (ε : (B.group x).X), ResidualComponent B x s ε →
    (∀ b, IsAdmissible (residualRep B x b)) ∧
    ∃ (S : ∀ b, Splitting.{g,r,r,0} (residualRep B x b))
      (q : ℕ) (R : CharacterFamily.{g,0,r} (residualGroup B x) (Fin q))
      (tag : ∀ b, (S b).I → Fin q) (label : Fin q → ConnectedElements B x → ℂ),
      (Pairwise fun a d => ¬ Nonempty ((R.rep a).Equiv (R.rep d))) ∧
      (∀ a, ∃ b k, tag b k = a) ∧
      (∀ b k, Nonempty (((S b).rep k).Equiv (R.rep (tag b k)))) ∧
      (∀ b k z, label (tag b k) z = B.sign x b z.val) ∧
    ∀ {M : Type h} [Group M] [TopologicalSpace M] (w : M ≃* M)
      {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
      {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι) (n len : ι → ℕ) (sign : ι → ZMod 2)
      {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
      [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
      [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
      (α : M ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
      (∀ h i, α (w h) i = θ i (α h i)) →
    ∀ (β : H r ≃ₜ* residualGroup B x),
      (∀ h, (β (θ r h) : (B.group x).X) = ε * (β h : (B.group x).X) * ε⁻¹) →
    ∀ {V : Fin q → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
      (ρ : ∀ a i, Representation ℂ (H i) (V a i)),
      (∀ a i, IsAdmissible (ρ a i) ∧ (ρ a i).IsIrreducible) →
      (∀ a, Nonempty ((ρ a r).Equiv ((R.rep a).comp β.toMonoidHom))) →
    ∀ (N : ∀ i, Subgroup (H i)) (ψ : ∀ i, N i →* ℂˣ) (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
      (∀ i, i ≠ r → ∀ a, IsGLCycle.{l,e,m,d,y} σ hσ (n i) (len i) (sign i) (μ i)
        (θ i) (N i) (ψ i) (ρ a i) (Match i)) →
    let Y := fun a => (FiniteTensor.external (ρ a)).comp α.toMonoidHom
    (∃ L : CharacterFamily.{h,0,max b y} M (Fin q), ∀ a, Nonempty ((L.rep a).Equiv (Y a))) ∧
    ∀ L : CharacterFamily.{h,0,x} M (Fin q), (∀ a, Nonempty ((L.rep a).Equiv (Y a))) →
      (Pairwise fun a d => ¬ Nonempty ((L.rep a).Equiv (L.rep d))) ∧
      ∃ e : Fin q ≃ FixedClass L w, (∀ a, (e a).val = a) ∧
      let tag' := fun b k => e (tag b k)
      (∀ a, ∃ b k, tag' b k = a) ∧
      (∀ b k, Nonempty (((S b).rep k).Equiv (R.rep (tag' b k).val))) ∧
      (∀ b k z, label (tag' b k).val z = B.sign x b z.val) ∧
      let z := (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹
      let c := fun a => z * ∑ b, ∑ k : (S b).I, if tag' b k = a then (1 : ℂ) else 0
      ∀ F : FixedClass L w → ℂ, ∑ a, c a * F a = z * ∑ b, ∑ k : (S b).I, F (tag' b k)

end Langlands.Endoscopy.Tempered
