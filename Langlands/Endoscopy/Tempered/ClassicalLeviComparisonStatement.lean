import Langlands.Endoscopy.Tempered.FullLeviComparisonStatement
import Langlands.Endoscopy.Tempered.LeviTargetRestrictionStatement
import Langlands.Endoscopy.Tempered.ClassicalTransferStatement

/-! # Full character identities in the classical Levi coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
open scoped Classical

universe u v w i g r o a j t m h b x d₁ a₁ l₁ e₁ k₁ v₁ m₀ v₀ k₀ y₀ z₀

set_option maxHeartbeats 3000000 in
/-- Full transfer implies the connected character comparison in signed cycle
coordinates with the indicated multiplier. On a nonempty packet the multiplier
cannot be discarded unless the orbital scaling compensates the two indices. -/
def ClassicalLeviComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (x : Key K) (s : Packet.A (B.P x).I) (Sᵣ : ∀ b, Splitting.{g,r,r,t} (residualRep B x b)),
    let idx := (B.C.kind (B.P x).group).index
    let E := D.E x s
    let Lp := B.Y.group E.split.pos.param.group
    let Lm := B.Y.group E.split.neg.param.group
    let tp := (B.C.kind E.split.pos.param.group).index
    let tm := (B.C.kind E.split.neg.param.group).index
    ∀ {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] (P : Parabolic G) (w : Lift P P)
      [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
      [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
      {I : Type j} [Fintype I] (L : CharacterFamily.{h,j,x} P.M I),
    let J := FixedClass L w.levi.toMulEquiv
    let π := fun a : J => L.rep a.val
    let hπ := fun a : J => L.adm a.val
    ∀ (tag : ∀ b, (Sᵣ b).I → J), (∀ d, ∃ b k, tag b k = d) →
    ∀ {M : Type m₀} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
      [MeasurableSpace M] [BorelSpace M] (ν₀ : Measure M) [ν₀.IsHaarMeasure]
      (N : Subgroup M) (hN : IsOpen (N : Set M)) [LocallyCompactSpace N]
      [MeasurableSpace N] [BorelSpace N] (β : P.M ≃ₜ* N),
      ν.map β = ν₀.comap ((↑) : N → M) →
    ∀ (χ : M →* ℂˣ), IsLocallyConstant (fun g => (χ g : ℂ)) →
      (∀ g, (χ g : ℂ) = if g ∈ N then 1 else -1) →
    ∀ (θ₀ : M ≃* M), Continuous θ₀ → (∃ n : ℕ, 0 < n ∧ ∀ g, (⇑θ₀)^[n] g = g) →
      (∀ g, χ (θ₀ g) = χ g) → (∀ l, θ₀ (β l : M) = (β (w.levi l) : M)) →
    ∀ {V : (B.packet x).Occ → Type v₀} [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
      (ρ : ∀ c, Representation ℂ M (V c)) (hρ : ∀ c, IsAdmissible (ρ c)),
      (∀ c, (ρ c).IsIrreducible) → (Pairwise fun c d => ¬ Nonempty ((ρ c).Equiv (ρ d))) →
    ∀ (perm : Equiv.Perm (B.packet x).Occ),
      (∀ c, Nonempty ((ρ c).Equiv (twist χ (ρ (perm c))))) →
    let R := fun c => ((ρ c).comp N.subtype).comp β.toMonoidHom
    ∀ (A : ∀ c, Extension θ₀ (ρ c)) (S : ∀ c, Splitting.{h,v₀,v₀,k₀} (R c))
      (e : ∀ c, (Sᵣ c).I ≃ (S c).I),
      (∀ c k, Nonempty (((S c).rep (e c k)).Equiv (π (tag c k)))) →
    ∀ {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι)
      {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
      [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
      [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
      [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
      [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
      (α : P.M ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
      (∀ l i, α (w.levi l) i = θ i (α l i)) →
    ∀ {Z : ι → Type e₁} [∀ i, Group (Z i)] [∀ i, TopologicalSpace (Z i)]
      [∀ i, IsTopologicalGroup (Z i)] [∀ i, SecondCountableTopology (Z i)]
      [∀ i, T2Space (Z i)] [∀ i, LocallyCompactSpace (Z i)]
      [∀ i, TotallyDisconnectedSpace (Z i)] [∀ i, MeasurableSpace (Z i)]
      [∀ i, BorelSpace (Z i)] (κ : ∀ i, Measure (Z i)) [∀ i, (κ i).IsHaarMeasure]
      (Γ : ι → Type a₁)
      (O : LeviOrbitFamily.{b,m,d₁,a₁} Γ μ (fun i => (θ i).toMonoidHom))
      (E₁ : LeviOrbitFamily.{b,e₁,l₁,a₁} Γ κ (fun i => MonoidHom.id (Z i))),
      (∀ i f, ∃ g, ∀ γ, O.factorSum i γ f = E₁.factorSum i γ g) →
    ∀ {L₁ : ι → Type k₁} [∀ i, Fintype (L₁ i)] (q : ∀ i, L₁ i → ℂ)
      {R₀ : ∀ i, L₁ i → Type v₁} [∀ i c, AddCommGroup (R₀ i c)] [∀ i c, Module ℂ (R₀ i c)]
      (τ : ∀ i c, Representation ℂ (Z i) (R₀ i c)) (ha : ∀ i c, IsAdmissible (τ i c)),
    let Q := fun i f => ∑ c, q i c * Character.distribution (κ i) (τ i c) (ha i c) f
    ∀ (δ : Z r ≃ₜ* connectedPair Lp Lm),
      (∀ f, Q r f = Distribution.tensor (packetAtZero B E.split.pos.param E.posPacket)
        (packetAtZero B E.split.neg.param E.negPacket) (pairExtension Lp Lm δ f)) →
    ∀ {Y : ι → Type y₀} [∀ i, TopologicalSpace (Y i)] [∀ i, T2Space (Y i)]
      (U : ∀ i, Set (Y i)) (hU : ∀ i, IsOpen (U i)) (ζ : ∀ i, Z i ≃ₜ U i)
      (F : ∀ i, Distribution (Y i)) (T : Distribution (∀ i, Y i)) (t : ι → ℕ),
      (∀ i, 0 < t i) → t r = tp * tm →
      (∀ f, T (SchwartzBruhat.piTensor f) = ∏ i, F i (f i)) →
      (∀ i, i ≠ r → ∀ f, Q i f = (t i : ℂ)⁻¹ * F i (chartExtension (hU i) (ζ i) f)) →
      (∀ f, F r (chartExtension (hU r) (ζ r) f) = Distribution.tensor
        (barePacketAtZero B E.split.pos.param E.posPacket)
        (barePacketAtZero B E.split.neg.param E.negPacket) (pairExtension Lp Lm δ f)) →
    let pull := Hecke.TestFunction.pullback α.toHomeomorph
    let src := fun f => cosetTest N hN 1 (Hecke.TestFunction.pullback β.symm.toHomeomorph (pull f))
    let tgt := productExtension U hU ζ
    ∀ {Ξ : Type z₀} (A₀ : Ξ → Distribution M) (D₀ : Ξ → Distribution (∀ i, Y i))
      (Λ : Ξ → ((∀ i, Γ i) → ℂ) →ₗ[ℂ] ℂ) (u : ℂ),
      (∀ ξ (f g : SchwartzBruhat M), (∀ n : N, f (n : M) = g (n : M)) → A₀ ξ f = A₀ ξ g) →
      (∀ ξ f, A₀ ξ (src f) = u * Λ ξ (fun γ => O.productSum γ f)) →
      (∀ ξ g, D₀ ξ (tgt g) = Λ ξ (fun γ => E₁.productSum γ g)) →
      (∀ f g, (∀ ξ, A₀ ξ f = D₀ ξ g) →
        ∑ c, twistedDistribution ν₀ (ρ c) (hρ c) (A c).toLinearMap f = T g) →
    ∃ C : ∀ d, (w.act (π d)).Equiv (π d),
      (∀ d c (p : (π d).IntertwiningMap (R c)) z, p (C d z) = A c (p z)) ∧
      let Defines := fun (l : ℂ) => ∀ f g, (∀ γ, O.productSum γ f = E₁.productSum γ g) →
        (idx : ℂ)⁻¹ * ∑ c, ∑ k : (Sᵣ c).I,
          twistedDistribution ν (π (tag c k)) (hπ (tag c k)) (C (tag c k)).toLinearMap (pull f) =
        l * ∑ a : ∀ i, L₁ i, (∏ i, q i (a i)) * Character.distribution (Measure.pi κ)
          (FiniteTensor.external (fun i => τ i (a i)))
          (FiniteTensor.isAdmissible_external (fun i => τ i (a i)) (fun i => ha i (a i))) g
      Defines (u * ↑(∏ i, t i) / idx) ∧
      (u * ↑(∏ i, t i) = (idx : ℂ) → Defines 1) ∧
      (Nonempty (B.packet x).Occ → Defines 1 → u * ↑(∏ i, t i) = (idx : ℂ))

end Langlands.Endoscopy.Tempered
