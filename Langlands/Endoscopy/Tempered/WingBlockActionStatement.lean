import Langlands.Endoscopy.Tempered.WingGenericActionStatement
import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Endoscopy.Tempered.GLCycleSourceStatement
import Langlands.Endoscopy.Tempered.CycleFactorTransferStatement
import Langlands.Endoscopy.Tempered.SignedCycleModelsStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Representation.RankinSelberg.AnalyticTemperedLFactor

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open GeneralLinear EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

open Langlands.Endoscopy.Classification

universe u v x s k w₀ v₀ w₁ i₀ g₀ r₀ o₀ a₀ d₀ d₁ a₁ l₁ e₁ k₁ v₁

open scoped Classical
set_option maxHeartbeats 6000000 in
/-- Split even wing action starting with the original tempered inducing blocks.
The paired extension is tested by the full product character identity. -/
def WingBlockActionStatement : Prop :=
  ∀ {W : Type w₀} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{w₀,v₀,w₁,i₀,g₀,r₀,o₀} K) (D₀ : B.Transfers.{w₀,v₀,w₁,i₀,g₀,r₀,o₀,a₀}),
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ), 0 < m →
    (∀ y : Key K, y.G.Smaller (.splitEven (m + 1)) → y.G.Tempered y.ψ → D₀.ECR1 y) →
    ∀ (d : F.Carrierˣ) (c : Cuts m) (r : {r : F.Carrier // r ^ 2 = d.val})
      (ψ : UnitaryAdditiveCharacter F.Carrier),
    let flag : StandardFlag m d := ⟨c, some r⟩
    let P := standardParabolic F flag
    let U := unipotent m d
    let χ := whittaker m d ψ.complex
    let U₀ := U.comap P.M.subtype
    let χ₀ := χ.comp (P.M.subtype.subgroupComap U)
    let σ := (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier)
    let G := fun n => GeneralLinear n F.Carrier
    ∀ [∀ n, LocallyCompactSpace (G n)] [∀ n, TotallyDisconnectedSpace (G n)]
      [∀ n, SecondCountableTopology (G n)] [∀ n, MeasurableSpace (G n)] [∀ n, BorelSpace (G n)],
    ∃ e : c.finish.Blocks F.Carrier ≃ₜ* P.M, IsEvenWingChart F (d := d) c r e ∧
    ∀ D : SignedBlocks c.finish.width,
      ((∃ w, IsEvenWingLift F (d := d) c r e D w) ↔ D.parity = 0) ∧
    ∃ (C : CycleCoordinates c.finish.ends) (n : Fin C.n → ℕ)
      (hn : ∀ i j, c.finish.width (C.pos ⟨i,j⟩) = n i)
      (β : c.finish.Blocks F.Carrier ≃ₜ* (∀ i, Fin (C.m i + 1) → G (n i)))
      (θ : ∀ i, (Fin (C.m i + 1) → G (n i)) ≃* (Fin (C.m i + 1) → G (n i)))
      (b₀ : ∀ i, G (n i) ≃ₜ* G (c.finish.width (C.pos ⟨i,0⟩))),
      (∀ i, 0 < n i ∧ n i < 2 * (m + 1)) ∧
      (∀ i, C.change i 0 = 0 ∧ C.sign i = ∑ j, D.sign (C.pos ⟨i,j⟩)) ∧
      (∀ i j, D.perm (C.pos ⟨i,j⟩) = C.pos ⟨i,finRotate (C.m i + 1) j⟩) ∧
      D.parity = ∑ i, C.sign i * (n i : ZMod 2) ∧
      (∀ i x, cast (congrArg G (hn i 0)) (b₀ i x) = x) ∧
      (∀ a i j, β a i j = flipBy (glTwist σ (n i) (one_mul 1)) (C.change i j)
        (cast (congrArg G (hn i j)) (a (C.pos ⟨i,j⟩)))) ∧
      (∀ a i, β (D.act a) i = θ i (β a i)) ∧
      (∀ i a j, θ i a j = if j = Fin.last (C.m i) then
        cycleTwist σ (one_mul 1) (n i) (C.sign i) (a (finRotate (C.m i + 1) j))
        else a (finRotate (C.m i + 1) j)) ∧
    let H := fun i => Fin (C.m i + 1) → GeneralLinear (n i) F.Carrier
    let N := fun i => cycleSubgroup (upperUnipotent (n i) F.Carrier) (C.m i)
    let ξ := fun i => cycleCharacter (upperUnipotent (n i) F.Carrier) (C.m i)
      (entrywiseCharacter ψ.complex (n i))
    let N₀ := fun i => upperUnipotent (n i) F.Carrier
    let ξ₀ := fun i => entrywiseCharacter ψ.complex (n i)
    let α := e.symm.trans β
    ∀ [LocallyCompactSpace P.M] [MeasurableSpace P.M] [BorelSpace P.M]
      (ν : Measure P.M) [ν.IsHaarMeasure]
      (μ₀ : ∀ n, Measure (G n)) [∀ n, (μ₀ n).IsHaarMeasure],
    let μ := fun i => Measure.pi (fun _ : Fin (C.m i + 1) => μ₀ (n i))
    ν.map e.symm = (Measure.pi fun k => μ₀ (c.finish.width k)) →
    ∀ w : Lift P P, IsEvenWingLift F (d := d) c r e D w →
    ∀ {X : Type x} [AddCommGroup X] [Module ℂ X]
      (π : Representation ℂ P.M X) (hπ : IsAdmissible π) (A : (w.act π).Equiv π)
      {V : c.finish.ends → Type v} [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
      (ρ : ∀ k, Representation ℂ (G (c.finish.width k)) (V k)),
      IsWingInducingModel F (d := d) c r π ρ →
      (∀ k, (ρ k).IsIrreducible ∧ F.canonicalTopologicalData.IsTempered (ρ k)) →
    let π₀ : ∀ i, Representation ℂ (G (n i)) (V (C.pos ⟨i,0⟩)) :=
      fun i => (ρ (C.pos ⟨i,0⟩)).comp (b₀ i).toMonoidHom
    let Y := fun i => FiniteTensor.external (fun _ : Fin (C.m i + 1) => π₀ i)
    ∃ (b : π.Equiv ((FiniteTensor.external Y).comp α.toMonoidHom)) (ha₀ : ∀ i, IsAdmissible (π₀ i)),
      (∀ i, Module.finrank ℂ (functionals (N₀ i) (ξ₀ i) (π₀ i)) = 1 ∧
        Nonempty (Extension (cycleTwist σ (one_mul 1) (n i) (C.sign i)) (π₀ i))) ∧
    ∀ Single : ∀ i, SchwartzBruhat (G (n i)) → ℂ → Prop,
      (∀ i, IsBlockCharacterSource.{w₀,v₀,w₁,i₀,g₀,r₀,o₀,a₀,u,u,v,d₀} D₀ (n i) σ (one_mul 1)
        (C.sign i) (μ₀ (n i)) (π₀ i) (ha₀ i) (N₀ i) (ξ₀ i) (Single i)) →
    ∀ {Z : Fin C.n → Type e₁} [∀ i, Group (Z i)] [∀ i, TopologicalSpace (Z i)]
      [∀ i, IsTopologicalGroup (Z i)] [∀ i, SecondCountableTopology (Z i)]
      [∀ i, T2Space (Z i)] [∀ i, LocallyCompactSpace (Z i)]
      [∀ i, TotallyDisconnectedSpace (Z i)] [∀ i, MeasurableSpace (Z i)]
      [∀ i, BorelSpace (Z i)] (κ : ∀ i, Measure (Z i)) [∀ i, (κ i).IsHaarMeasure]
      (Γ : Fin C.n → Type a₁)
      (O : LeviOrbitFamily.{0,u,d₁,a₁} Γ μ (fun i => (θ i).toMonoidHom))
      (E : LeviOrbitFamily.{0,e₁,l₁,a₁} Γ κ (fun i => MonoidHom.id (Z i)))
      {L : Fin C.n → Type k₁} [∀ i, Fintype (L i)] (q : ∀ i, L i → ℂ)
      {R₀ : ∀ i, L i → Type v₁} [∀ i b, AddCommGroup (R₀ i b)] [∀ i b, Module ℂ (R₀ i b)]
      (τ : ∀ i b, Representation ℂ (Z i) (R₀ i b)) (ha : ∀ i b, IsAdmissible (τ i b)),
      (∀ i, HasSingleTransfer O E i (μ₀ (n i))
        (cycleTwist σ (one_mul 1) (n i) (C.sign i)).toMonoidHom (C.m i)
        (ContinuousMulEquiv.refl (H i)) (Single i)
        (∑ a, q i a • Character.distribution (κ i) (τ i a) (ha i a))) →
    let paired := fun T : Module.End ℂ X =>
      ∀ (f : SchwartzBruhat (∀ i, H i)) (g : SchwartzBruhat (∀ i, Z i)),
        (∀ γ, O.productSum γ f = E.productSum γ g) →
        twistedDistribution ν π hπ T (Hecke.TestFunction.pullback α.toHomeomorph f) =
        ∑ a : ∀ i, L i, (∏ i, q i (a i)) *
          Character.distribution (Measure.pi κ) (FiniteTensor.external (fun i => τ i (a i)))
            (FiniteTensor.isAdmissible_external (fun i => τ i (a i)) (fun i => ha i (a i))) g
    paired A.toLinearMap →
      (∃ T : ∀ i, Extension (θ i) (Y i),
        (∀ i (ℓ : functionals (N i) (ξ i) (Y i)), ℓ.val.comp (T i).toLinearMap = ℓ.val) ∧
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
