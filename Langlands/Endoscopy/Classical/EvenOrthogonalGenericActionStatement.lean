import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement
import Langlands.Endoscopy.Classical.EvenOrthogonalOpenCellStatement

/-! # The generic-action comparison for p-adic quasi-split `SO_{2m+2}`

`Tempered.ClassicalGenericActionStatement` specialized to the standard parabolic subgroups,
Jacquet cells and Whittaker data of the matrix model of quasi-split `SO_{2m+2}` over a p-adic
field.
The hypotheses on the open Bruhat cell and the smoothness of the inflated translated
representation are omitted.
-/

noncomputable section

namespace Langlands.Endoscopy.EvenOrthogonal.MatrixModel

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker Tempered
open Langlands.Endoscopy.Classification
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w i g r o a j t m y l e d h b x s k

/-- `Tempered.ClassicalGenericActionStatement` for `P = standardParabolic Fp flag`,
`C = jacquetCell Fp flag` and the Whittaker character `whittaker rank disc ψW.complex` of the
unipotent radical `unipotent rank disc` of the standard Borel subgroup. -/
def GenericActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G₀ : Classification.Index (Quadratic W)) (M : G₀.ProperLevi) (allowed : ℕ → Prop),
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ → D.ECR2 q) →
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ →
      ∀ z n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet q) (D.E q z) n) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
      {p : ℕ} [Fact p.Prime] (Fp : PadicField.{h} p) (rank : ℕ) (disc : Fp.Carrierˣ)
      (flag : StandardFlag rank disc) (ψW : UnitaryAdditiveCharacter Fp.Carrier)
      (w : Lift (standardParabolic Fp flag) (standardParabolic Fp flag))
      [LocallyCompactSpace (standardParabolic Fp flag).M]
      [TotallyDisconnectedSpace (standardParabolic Fp flag).M]
      [MeasurableSpace (standardParabolic Fp flag).M]
      [BorelSpace (standardParabolic Fp flag).M]
      (ν : Measure (standardParabolic Fp flag).M) [ν.IsHaarMeasure]
      {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι) (n len : ι → ℕ) (sign : ι → ZMod 2)
      (pos : (Σ i : {i // i ≠ r}, Fin (len i.val + 1)) ≃ Fin M.blocks.length),
      (∀ i k, M.blocks.get (pos ⟨i,k⟩) = n i.val) →
    ∀ {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
      [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
      [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
      [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
      (α : (standardParabolic Fp flag).M ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
      ν.map α = Measure.pi μ →
      (∀ h i, α (w.levi h) i = θ i (α h i)) →
      (∃ z : ℕ, 0 < z ∧ ∀ h, (⇑w.levi)^[z] h = h) →
    ∀ {J : Type j} [Fintype J] [DecidableEq J] [Nonempty J]
      {X : J → Type x} [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)]
      (π : ∀ a, Representation ℂ (standardParabolic Fp flag).M (X a))
      (hπ : ∀ a, IsAdmissible (π a))
      (A : ∀ a, (w.act (π a)).Equiv (π a))
      {V : J → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
      (ρ : ∀ a i, Representation ℂ (H i) (V a i))
      (e : ∀ a, (π a).Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom)),
      (∀ a i, IsAdmissible (ρ a i) ∧ (ρ a i).IsIrreducible) →
      (Pairwise fun a d => ¬ Nonempty ((FiniteTensor.external (ρ a)).Equiv
        (FiniteTensor.external (ρ d)))) →
    ∀ (U₀ : Subgroup (standardParabolic Fp flag).M) (χ₀ : U₀ →* ℂˣ)
      (N : ∀ i, Subgroup (H i)) (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U₀),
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
        (∀ a i (ℓ : Whittaker.functionals (N i) (ψ i) (ρ a i)),
          ℓ.val.comp ((if i = r then (p a : ℂ) else 1) • (T a i).toLinearMap) = ℓ.val) ∧
        ∀ a y, e a (A a y) =
          (p a : ℂ) • PiTensorProduct.map (fun i => (T a i).toLinearMap) (e a y)) ∧
      (∀ (w' : Lift (standardParabolic Fp flag) (standardParabolic Fp flag))
          (A' : ∀ a, (w'.act (π a)).Equiv (π a)),
        (∃ z : (standardParabolic Fp flag).M,
          z ∈ Subgroup.center (standardParabolic Fp flag).M ∧ w'.rep = w.rep * z) →
        (∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
          ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A' a).toLinearMap
            (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
              ∏ i, z i) →
        w'.levi = w.levi ∧ ∀ a, (A' a).toLinearMap = (A a).toLinearMap) ∧
      (∀ a (ω : Whittaker.functionals U₀ χ₀ (π a)), ω.val.comp (A a).toLinearMap = ω.val) ∧
      ∀ (R : ∀ a, ((standardParabolic Fp flag).ind (π a)).IntertwiningMap
          ((standardParabolic Fp flag).ind (w.act (π a))))
        (Δ : ∀ a, Splitting.{h, max h x, s, k} ((standardParabolic Fp flag).ind (π a))),
        (∀ a, Nontrivial (Whittaker.functionals (unipotent rank disc)
            (whittaker rank disc ψW.complex) ((standardParabolic Fp flag).ind (π a))) →
          Module.finrank ℂ (Whittaker.functionals (unipotent rank disc)
            (whittaker rank disc ψW.complex)
            ((standardParabolic Fp flag).ind (π a))) = 1 ∧
          Module.finrank ℂ (Whittaker.functionals (unipotent rank disc)
            (whittaker rank disc ψW.complex)
            ((standardParabolic Fp flag).ind (w.act (π a)))) = 1 ∧
          ∃ (ω : Whittaker.functionals U₀ χ₀ (π a))
            (Ω : Whittaker.functionals (unipotent rank disc) (whittaker rank disc ψW.complex)
              ((standardParabolic Fp flag).ind (π a)))
            (Ωw : Whittaker.functionals (unipotent rank disc) (whittaker rank disc ψW.complex)
              ((standardParabolic Fp flag).ind (w.act (π a)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧
            JacquetValue (jacquetCell Fp flag) (whittaker rank disc ψW.complex)
              (standardParabolic Fp flag) (π a) ω.val Ω ∧
            JacquetValue (jacquetCell Fp flag) (whittaker rank disc ψW.complex)
              (standardParabolic Fp flag) (w.act (π a)) ω.val Ωw ∧
            w.WhittakerEquation (π a) (R a) Ω Ωw) →
        FixesGeneric (fun a => w.selfMap (π a) (R a) (A a)) Δ (unipotent rank disc)
          (whittaker rank disc ψW.complex)

end Langlands.Endoscopy.EvenOrthogonal.MatrixModel
