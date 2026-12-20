import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement
import Langlands.Endoscopy.Tempered.EvenSignedLiftStatement
import Langlands.Endoscopy.Tempered.EvenWhittakerRestrictionStatement
import Langlands.Endoscopy.Tempered.BlockRegroupingStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open GeneralLinear EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v x y s k

/-- The connected split chart with all positions paired. A permutation can
move the final hyperbolic pair. The product relation is imposed on one fixed
inducing class and is compared with the Whittaker equation at zero. -/
def WingGenericActionStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ), 0 < m →
    ∀ (d : F.Carrierˣ) (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
      (ψ : UnitaryAdditiveCharacter F.Carrier),
    let flag : StandardFlag m d := ⟨c, some r⟩
    let P := standardParabolic F flag
    let U := unipotent m d
    let χ := whittaker m d ψ.complex
    let U₀ := U.comap P.M.subtype
    let χ₀ := χ.comp (P.M.subtype.subgroupComap U)
    ∀ (e : c.finish.Blocks F.Carrier ≃ₜ* P.M) (D : SignedBlocks c.finish.width)
      (w : Lift P P),
      IsEvenWingChart F (d := d) c r e → IsEvenWingLift F (d := d) c r e D w →
    ∀ (C : CycleCoordinates c.finish.ends) (n : Fin C.n → ℕ),
      (∀ i j, c.finish.width (C.pos ⟨i,j⟩) = n i) →
    let H := fun i => Fin (C.m i + 1) → GeneralLinear (n i) F.Carrier
    let N := fun i => cycleSubgroup (upperUnipotent (n i) F.Carrier) (C.m i)
    let ξ := fun i => cycleCharacter (upperUnipotent (n i) F.Carrier) (C.m i)
      (entrywiseCharacter ψ.complex (n i))
    ∀ [LocallyCompactSpace P.M] [MeasurableSpace P.M] [BorelSpace P.M]
      (ν : Measure P.M) [ν.IsHaarMeasure]
      [∀ i, LocallyCompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
      [∀ i, SecondCountableTopology (H i)] [∀ i, MeasurableSpace (H i)]
      [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
      (β : c.finish.Blocks F.Carrier ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
    let α := e.symm.trans β
    ν.map α = Measure.pi μ →
    (∀ a i, β (D.act a) i = θ i (β a i)) →
    (∀ i, ∃ axis : N i →* (∀ j, ↥(upperUnipotent (c.finish.width j) F.Carrier)),
      ∀ h, β (fun j => (axis h j).val) = Pi.mulSingle i h.val ∧
        ∏ j, entrywiseCharacter ψ.complex (c.finish.width j) (axis h j) = ξ i h) →
    ∀ {X : Type x} [AddCommGroup X] [Module ℂ X]
      (π : Representation ℂ P.M X) (hπ : IsAdmissible π) (A : (w.act π).Equiv π)
      {V : Fin C.n → Type y} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ (H i) (V i))
      (b : π.Equiv ((FiniteTensor.external ρ).comp α.toMonoidHom))
      (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
      (∀ i, IsAdmissible (ρ i) ∧ (ρ i).IsIrreducible) →
      (∀ i, IsGLCycle.{u,u,u,v,y} (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier) (one_mul 1)
        (n i) (C.m i) (C.sign i) (μ i) (θ i) (N i) (ξ i) (ρ i) (Match i)) →
    let paired := fun T : Module.End ℂ X =>
      ∀ (f : ∀ i, SchwartzBruhat (H i)) (z : Fin C.n → ℂ), (∀ i, Match i (f i) (z i)) →
        twistedDistribution ν π hπ T
          (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) = ∏ i, z i
    paired A.toLinearMap →
      (∀ i, n i < 2 * (m + 1)) ∧
      (∃ T : ∀ i, Extension (θ i) (ρ i),
        (∀ i (ℓ : functionals (N i) (ξ i) (ρ i)), ℓ.val.comp (T i).toLinearMap = ℓ.val) ∧
        ∀ y, b (A y) = PiTensorProduct.map (fun i => (T i).toLinearMap) (b y)) ∧
      (∀ (w' : Lift P P) (A' : (w'.act π).Equiv π),
        IsEvenWingLift F (d := d) c r e D w' → paired A'.toLinearMap →
          w'.levi = w.levi ∧ A'.toLinearMap = A.toLinearMap) ∧
      (∀ ω : functionals U₀ χ₀ π, ω.val.comp A.toLinearMap = ω.val) ∧
      ∀ (R : (P.ind π).IntertwiningMap (P.ind (w.act π)))
        (Δ : Splitting.{u, max u x, s, k} (P.ind π)),
        (Nontrivial (functionals U χ (P.ind π)) →
          Module.finrank ℂ (functionals U χ (P.ind π)) = 1 ∧
          Module.finrank ℂ (functionals U χ (P.ind (w.act π))) = 1 ∧
          ∃ (ω : functionals U₀ χ₀ π) (Ω : functionals U χ (P.ind π))
            (Ωw : functionals U χ (P.ind (w.act π))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue (jacquetCell F flag) χ P π ω.val Ω ∧
            JacquetValue (jacquetCell F flag) χ P (w.act π) ω.val Ωw ∧
            w.WhittakerEquation π R Ω Ωw) →
        FixesGeneric (fun _ : Unit => w.selfMap π R A) (fun _ => Δ) U χ

end Langlands.Endoscopy.Tempered
