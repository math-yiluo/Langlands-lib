import Langlands.Endoscopy.Tempered.LeviNormalizationStatement
import Langlands.Endoscopy.Tempered.ResidualSlotStatement
import Langlands.Endoscopy.Tempered.CycleNormalizationStatement
import Langlands.Endoscopy.Tempered.SelfMapFixesGenericStatement
import Langlands.Endoscopy.GenericIntertwining.Equations
import Langlands.Endoscopy.GenericIntertwining.OpenCellComparisonStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification

universe u v w i g r o a j t m y l e d h b x s k

/-- A value at zero of a continued Jacquet integral. Two such values may use
independent lines through the respective inducing representations. -/
def JacquetValue {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {U : Subgroup G} (C : JacquetCell U)
    (χ : U →* ℂˣ) (P : Parabolic G) {X : Type x} [AddCommGroup X] [Module ℂ X]
    (τ : Representation ℂ P.M X) (ω : Module.Dual ℂ X) (Λ : functionals U χ (P.ind τ)) : Prop :=
  ∃ (L : Subgroup G) (π : ℂ → Representation ℂ P.M X)
    (Ω : ∀ z, functionals U χ (P.ind (π z))) (S A : Set ℂ),
    C.long ∈ L ∧ C.Continues χ P L π ω Ω S A ∧ π 0 = τ ∧ HEq (Ω 0) Λ

/-- The connected generic-action comparison for a proper tempered Levi in
product coordinates. The analytic input is the Whittaker equation of §1.8.
The endoscopic input on the Levi is a single weighted identity on product tests. -/
def ClassicalGenericActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G₀ : Index (Quadratic W)) (M : G₀.ProperLevi) (allowed : ℕ → Prop),
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ → D.ECR2 q) →
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ →
      ∀ z n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet q) (D.E q z) n) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
      {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      (P : Parabolic G) (w : Lift P P)
      [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
      [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
      {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι) (n len : ι → ℕ) (sign : ι → ZMod 2)
      (pos : (Σ i : {i // i ≠ r}, Fin (len i.val + 1)) ≃ Fin M.blocks.length),
      (∀ i k, M.blocks.get (pos ⟨i,k⟩) = n i.val) →
    ∀ {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
      [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
      [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
      [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
      (α : P.M ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
      ν.map α = Measure.pi μ →
      (∀ h i, α (w.levi h) i = θ i (α h i)) →
      (∃ z : ℕ, 0 < z ∧ ∀ h, (⇑w.levi)^[z] h = h) →
    ∀ {J : Type j} [Fintype J] [DecidableEq J] [Nonempty J]
      {X : J → Type x} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
      (π : ∀ a, Representation ℂ P.M (X a)) (hπ : ∀ a, IsAdmissible (π a))
      (A : ∀ a, (w.act (π a)).Equiv (π a))
      {V : J → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
      (ρ : ∀ a i, Representation ℂ (H i) (V a i))
      (e : ∀ a, (π a).Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom)),
      (∀ a i, IsAdmissible (ρ a i) ∧ (ρ a i).IsIrreducible) →
      (Pairwise fun a d => ¬ Nonempty ((FiniteTensor.external (ρ a)).Equiv
        (FiniteTensor.external (ρ d)))) →
    ∀ (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ) (N : ∀ i, Subgroup (H i))
      (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U₀),
      (∀ i h, α (axis i h) = Pi.mulSingle i (h : H i)) →
      (∀ i h, χ₀ (axis i h) = ψ i h) →
    ∀ (c : J → ℂ) (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
      IsResidualSlot.{u,v,w,i,g,r,o,a,j,t,m,y} B D M allowed (μ r) (θ r) (N r) (ψ r)
        (fun a => ρ a r) c (Match r) →
      (∀ i, i ≠ r → ∀ a, IsGLCycle.{l,e,m,d,y} σ hσ (n i) (len i) (sign i) (μ i)
        (θ i) (N i) (ψ i) (ρ a i) (Match i)) →
      (∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
        ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A a).toLinearMap
          (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
            ∏ i, z i) →
      M.residual.Smaller G₀ ∧ (∀ i, i ≠ r → n i < G₀.degree) ∧
      (∃ (p : J → ℂˣ) (T : ∀ a i, Extension (θ i) (ρ a i)),
        (∀ a i (ℓ : functionals (N i) (ψ i) (ρ a i)),
          ℓ.val.comp ((if i = r then (p a : ℂ) else 1) • (T a i).toLinearMap) = ℓ.val) ∧
        ∀ a y, e a (A a y) =
          (p a : ℂ) • PiTensorProduct.map (fun i => (T a i).toLinearMap) (e a y)) ∧
      (∀ (w' : Lift P P) (A' : ∀ a, (w'.act (π a)).Equiv (π a)),
        (∃ z : P.M, z ∈ Subgroup.center P.M ∧ w'.rep = w.rep * z) →
        (∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
          ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A' a).toLinearMap
            (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
              ∏ i, z i) →
        w'.levi = w.levi ∧ ∀ a, (A' a).toLinearMap = (A a).toLinearMap) ∧
      (∀ a (ω : functionals U₀ χ₀ (π a)), ω.val.comp (A a).toLinearMap = ω.val) ∧
      ∀ (U : Subgroup G) (χ : U →* ℂˣ) (C : JacquetCell U)
        (R : ∀ a, (P.ind (π a)).IntertwiningMap (P.ind (w.act (π a))))
        (Δ : ∀ a, Splitting.{h, max h x, s, k} (P.ind (π a))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        (∀ a, Nontrivial (functionals U χ (P.ind (π a))) →
          Module.finrank ℂ (functionals U χ (P.ind (π a))) = 1 ∧
          Module.finrank ℂ (functionals U χ (P.ind (w.act (π a)))) = 1 ∧
          IsSmooth ((w.act (π a)).comp P.split.projection) ∧
          ∃ (ω : functionals U₀ χ₀ (π a)) (Ω : functionals U χ (P.ind (π a)))
            (Ωw : functionals U χ (P.ind (w.act (π a)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π a) ω.val Ω ∧
            JacquetValue C χ P (w.act (π a)) ω.val Ωw ∧
            w.WhittakerEquation (π a) (R a) Ω Ωw) →
        FixesGeneric (fun a => w.selfMap (π a) (R a) (A a)) Δ U χ

end Langlands.Endoscopy.Tempered
