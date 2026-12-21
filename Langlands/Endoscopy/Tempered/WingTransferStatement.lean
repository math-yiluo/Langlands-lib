import Langlands.Endoscopy.Tempered.WingGenericActionStatement
import Langlands.Endoscopy.Tempered.GenericCoefficientStatement
import Langlands.Endoscopy.Tempered.GLCycleSourceStatement
import Langlands.Endoscopy.Tempered.CycleFactorTransferStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open GeneralLinear EvenOrthogonal EvenOrthogonal.MatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

open Langlands.Endoscopy.Classification

universe u v x y s k w₀ v₀ w₁ i₀ g₀ r₀ o₀ a₀ d₀ d₁ a₁ l₁ e₁ k₁ v₁

open scoped Classical
set_option maxHeartbeats 6000000 in
/-- Generic coefficient for a split even wing from the product character identity. -/
def WingTransferStatement : Prop :=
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
      [∀ i, LocallyCompactSpace (GeneralLinear (n i) F.Carrier)]
      [∀ i, TotallyDisconnectedSpace (GeneralLinear (n i) F.Carrier)]
      [∀ i, SecondCountableTopology (GeneralLinear (n i) F.Carrier)]
      [∀ i, MeasurableSpace (GeneralLinear (n i) F.Carrier)]
      [∀ i, BorelSpace (GeneralLinear (n i) F.Carrier)]
      (μ₀ : ∀ i, Measure (GeneralLinear (n i) F.Carrier)) [∀ i, (μ₀ i).IsHaarMeasure]
      (β : c.finish.Blocks F.Carrier ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
    let α := e.symm.trans β
    let μ := fun i => Measure.pi (fun _ : Fin (C.m i + 1) => μ₀ i)
    ν.map α = Measure.pi μ →
    (∀ a i, β (D.act a) i = θ i (β a i)) →
    (∀ i, ∃ axis : N i →* (∀ j, ↥(upperUnipotent (c.finish.width j) F.Carrier)),
      ∀ h, β (fun j => (axis h j).val) = Pi.mulSingle i h.val ∧
        ∏ j, entrywiseCharacter ψ.complex (c.finish.width j) (axis h j) = ξ i h) →
    ∀ {X : Type x} [AddCommGroup X] [Module ℂ X]
      (π : Representation ℂ P.M X) (hπ : IsAdmissible π) (A : (w.act π).Equiv π)
      {V : Fin C.n → Type y} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ (H i) (V i))
      (_b : π.Equiv ((FiniteTensor.external ρ).comp α.toMonoidHom)),
      (∀ i, IsAdmissible (ρ i) ∧ (ρ i).IsIrreducible) →
    let σ := (1 : F.Carrier ≃ₐ[F.Carrier] F.Carrier)
    let N₀ := fun i => upperUnipotent (n i) F.Carrier
    let ξ₀ := fun i => entrywiseCharacter ψ.complex (n i)
    ∀ {V₀ : Fin C.n → Type v} [∀ i, AddCommGroup (V₀ i)] [∀ i, Module ℂ (V₀ i)]
      (π₀ : ∀ i, Representation ℂ (GeneralLinear (n i) F.Carrier) (V₀ i))
      (ha₀ : ∀ i, IsAdmissible (π₀ i)) (ω₀ : ∀ i, functionals (N₀ i) (ξ₀ i) (π₀ i))
      (Single : ∀ i, SchwartzBruhat (GeneralLinear (n i) F.Carrier) → ℂ → Prop),
      (∀ i, ω₀ i ≠ 0 ∧ ∀ ℓ : functionals (N₀ i) (ξ₀ i) (π₀ i), ∃ z : ℂ, ℓ = z • ω₀ i) →
      (∀ i, IsBlockCharacterSource.{w₀,v₀,w₁,i₀,g₀,r₀,o₀,a₀,u,u,v,d₀} D₀ (n i) σ (one_mul 1)
        (C.sign i) (μ₀ i) (π₀ i) (ha₀ i) (N₀ i) (ξ₀ i) (Single i)) →
      (∀ i a j, θ i a j = if j = Fin.last (C.m i) then
        cycleTwist σ (one_mul 1) (n i) (C.sign i) (a (finRotate (C.m i + 1) j))
        else a (finRotate (C.m i + 1) j)) →
      (∀ i, Nonempty ((ρ i).Equiv (FiniteTensor.external (fun _ : Fin (C.m i + 1) => π₀ i)))) →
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
      (∀ i, HasSingleTransfer O E i (μ₀ i)
        (cycleTwist σ (one_mul 1) (n i) (C.sign i)).toMonoidHom (C.m i)
        (ContinuousMulEquiv.refl (H i)) (Single i)
        (∑ a, q i a • Character.distribution (κ i) (τ i a) (ha i a))) →
      (∀ (f : SchwartzBruhat (∀ i, H i)) (g : SchwartzBruhat (∀ i, Z i)),
        (∀ γ, O.productSum γ f = E.productSum γ g) →
        twistedDistribution ν π hπ A.toLinearMap (Hecke.TestFunction.pullback α.toHomeomorph f) =
        ∑ a : ∀ i, L i, (∏ i, q i (a i)) *
          Character.distribution (Measure.pi κ) (FiniteTensor.external (fun i => τ i (a i)))
            (FiniteTensor.isAdmissible_external (fun i => τ i (a i)) (fun i => ha i (a i))) g) →
      ∀ (R : (P.ind π).IntertwiningMap (P.ind (w.act π)))
        (Δ : Splitting.{u, max u x, s, k} (P.ind π)),
        (
          Module.finrank ℂ (functionals U χ (P.ind π)) = 1 ∧
          Module.finrank ℂ (functionals U χ (P.ind (w.act π))) = 1 ∧
          ∃ (ω : functionals U₀ χ₀ π) (Ω : functionals U χ (P.ind π))
            (Ωw : functionals U χ (P.ind (w.act π))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue (jacquetCell F flag) χ P π ω.val Ω ∧
            JacquetValue (jacquetCell F flag) χ P (w.act π) ω.val Ωw ∧
            w.WhittakerEquation π R Ω Ωw) →
        ∀ (dg : Measure (points m d)) [dg.IsHaarMeasure] (hadm : IsAdmissible (P.ind π)),
        let Y := fun _ : Unit => P.ind π
        let T := fun _ : Unit => w.selfMap π R A
        let S := fun _ : Unit => Δ
        ∃ z : Occ S → ℂ, Diagonal T S z ∧
          (∃ a : Occ S, Generic S U χ a ∧ (∀ a', Generic S U χ a' → a' = a) ∧ z a = 1) ∧
          ∃ f : SchwartzBruhat (points m d), f ≠ 0 ∧ operatorSum dg Y (fun _ => hadm) T f = 1

end Langlands.Endoscopy.Tempered
