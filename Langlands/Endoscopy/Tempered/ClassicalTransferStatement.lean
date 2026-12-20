import Langlands.Endoscopy.Tempered.ClassicalRemovalStatement
import Langlands.Endoscopy.Tempered.ResidualAssemblyStatement
import Langlands.Endoscopy.Tempered.ResidualFactorTransferStatement
import Langlands.Endoscopy.Tempered.GLCycleSourceStatement
import Langlands.Endoscopy.Tempered.CycleFactorTransferStatement
import Langlands.Endoscopy.Tempered.LeviGenericMemberStatement

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Generic
open Packet

section
universe u v w i g r o a l e d m y b d₀ d₁ a₁ l₁ e₁ h j₀ x
/-- A single spectral source, transfer and cycle chart for a Levi factor. -/
def HasCycleBlock {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} (D : B.Transfers.{u,v,w,i,g,r,o,a})
    {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
    {ι : Type b} [Fintype ι] [DecidableEq ι]
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    {Z : ι → Type e₁} [∀ i, Group (Z i)] [∀ i, TopologicalSpace (Z i)]
    [∀ i, IsTopologicalGroup (Z i)] [∀ i, SecondCountableTopology (Z i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, BorelSpace (Z i)]
    {Γ : ι → Type a₁} {μ : ∀ i, Measure (H i)} {κ : ∀ i, Measure (Z i)}
    (θ : ∀ i, H i ≃* H i)
    (O : LeviOrbitFamily.{b,m,d₁,a₁} Γ μ (fun i => (θ i).toMonoidHom))
    (L : LeviOrbitFamily.{b,e₁,l₁,a₁} Γ κ (fun i => MonoidHom.id (Z i)))
    (j : ι) (n len : ℕ) (t : ZMod 2) (N : Subgroup (H j)) (ψ : N →* ℂˣ)
    {X : Type y} [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ (H j) X)
    (Match : SchwartzBruhat (H j) → ℂ → Prop) (S : SchwartzBruhat (Z j) →ₗ[ℂ] ℂ) : Prop :=
  ∃ (_ : LocallyCompactSpace (GeneralLinear n E)) (_ : TotallyDisconnectedSpace (GeneralLinear n E))
    (_ : SecondCountableTopology (GeneralLinear n E)) (_ : MeasurableSpace (GeneralLinear n E))
    (_ : BorelSpace (GeneralLinear n E)) (ν : Measure (GeneralLinear n E)) (_ : ν.IsHaarMeasure)
    (V : Type d) (_ : AddCommGroup V) (_ : Module ℂ V)
    (π : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible π)
    (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ) (ω : functionals U χ π)
    (Single : SchwartzBruhat (GeneralLinear n E) → ℂ → Prop)
    (α : H j ≃ₜ* (Fin (len + 1) → GeneralLinear n E)) (axis : cycleSubgroup U len →* N),
    ω ≠ 0 ∧ (∀ ℓ : functionals U χ π, ∃ c : ℂ, ℓ = c • ω) ∧
    IsBlockCharacterSource.{u,v,w,i,g,r,o,a,e,l,d,d₀} D n σ hσ t ν π ha U χ Single ∧
    Nonempty (Representation.Equiv (ρ.comp α.symm.toMonoidHom)
      (FiniteTensor.external (fun _ : Fin (len + 1) => π))) ∧
    (∀ h, α (axis h) = (h : Fin (len + 1) → GeneralLinear n E)) ∧
    (∀ h, ψ (axis h) = cycleCharacter U len χ h) ∧ (∀ h : N, α h ∈ cycleSubgroup U len) ∧
    (∀ f z, Match f z ↔ CycleMatch ν len Single (Hecke.TestFunction.pullback α.symm.toHomeomorph f) z) ∧
    HasSingleTransfer O L j ν (cycleTwist σ hσ n t).toMonoidHom len α Single S

end

universe u v w i g r o a j t m y l e d h b x s k
universe d₀ d₁ a₁ l₁ e₁ k₁ v₁ p

/-- For positive-degree residual data, compare paired operators on the full
fixed family and extract the scalar on the selected connected family. -/
def ClassicalTransferStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (D : B.Transfers.{u,v,w,i,g,r,o,a})
    (G₀ : Index (Quadratic W)) (M : G₀.ProperLevi) (allowed : ℕ → Prop),
    (∀ q : Key K, q.G.Smaller G₀ → q.G.Tempered q.ψ → D.ECR1 q) →
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ → D.ECR2 q) →
    (∀ q : Key K, q.G = M.residual → q.G.Smaller G₀ → q.G.Tempered q.ψ →
      ∀ z n, n ≠ 1 → allowed n → ECR.Parabolic.TensorRelation (B.packet q) (D.E q z) n) →
    ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
      [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
      (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1)
      {G : Type h} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
      [NonarchimedeanGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
      [TotallyDisconnectedSpace G] (dg : Measure G) [dg.IsHaarMeasure]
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
    ∀ {I : Type j} [Fintype I] (L : CharacterFamily.{h,j,x} P.M I),
    let Wₘ := w.levi.toMulEquiv
    let J := FixedClass L Wₘ
    let π := fun a : J => L.rep a.val
    let hπ := fun a : J => L.adm a.val
    ∀ (A : ∀ a, (w.act (π a)).Equiv (π a))
      {V : J → ι → Type y} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
      (ρ : ∀ a i, Representation ℂ (H i) (V a i))
      (e : ∀ a, (π a).Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom)),
      (∀ a i, IsAdmissible (ρ a i) ∧ (ρ a i).IsIrreducible) →
      (Pairwise fun a d => ¬ Nonempty ((L.rep a).Equiv (L.rep d))) →
    ∀ (U₀ : Subgroup P.M) (χ₀ : U₀ →* ℂˣ) (N : ∀ i, Subgroup (H i))
      (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U₀),
      (∀ i h, α (axis i h) = Pi.mulSingle i (h : H i)) →
      (∀ i h, χ₀ (axis i h) = ψ i h) →
      (∀ u : U₀, ∀ i, α u i ∈ N i) →
    ∀ (x : Key K), x.G = M.residual → 0 < x.G.degree → x.G.Tempered x.ψ →
    B.Paired x → (B.P x).sArthur = 0 → (B.packet x).MultiplicityFree →
    Function.Injective (B.packet x).pairing →
    ∀ (s : Packet.A (B.P x).I) (ε : (B.group x).X), ResidualComponent B x s ε →
    (∀ f : B.S.Test (B.P x).group, B.S.Support (B.P x) s f →
      ∃ (n : ℕ) (y : Fin n → (D.E x s).Tests), (n = 1 ∨ allowed n) ∧
        ECR.Parabolic.MatchesSum (D.E x s) f y) →
    ∀ [LocallyCompactSpace (residualGroup B x)] [MeasurableSpace (residualGroup B x)]
      [BorelSpace (residualGroup B x)] (ν₀ : Measure (residualGroup B x)) [ν₀.IsHaarMeasure],
    ν₀ = (B.group x).haar.comap ((↑) : residualGroup B x → (B.group x).X) →
    ∀ (Uᵣ : Subgroup (residualGroup B x)) (χᵣ : Uᵣ →* ℂˣ),
    (ε ≠ 1 → ∃ (L : Subgroup (B.group x).X) (ξ : L →* ℂˣ) (h : L →* Uᵣ),
      Function.Surjective h ∧ (∀ n, ((h n : residualGroup B x) : (B.group x).X) = n) ∧
      (∀ n, χᵣ (h n) = ξ n) ∧ DetectsOuterGeneric B x D s ε L ξ) →
    (∀ b, IsAdmissible (residualRep B x b)) →
    ∀ (Sᵣ : ∀ b, Splitting.{g,r,r,t} (residualRep B x b))
        {Vᵣ : J → Type r} [∀ d, AddCommGroup (Vᵣ d)] [∀ d, Module ℂ (Vᵣ d)]
      (ρᵣ : ∀ d, Representation ℂ (residualGroup B x) (Vᵣ d))
      (tag : ∀ b, (Sᵣ b).I → J) (label : J → ConnectedElements B x → ℂ),
    (∀ d, IsAdmissible (ρᵣ d)) → (∀ d, ∃ b k, tag b k = d) →
    (∀ b k, Nonempty (((Sᵣ b).rep k).Equiv (ρᵣ (tag b k)))) →
    (∀ b k z, label (tag b k) z = B.sign x b z.val) →
    (∀ y : (B.group x).X, ∃ (e : (B.group x).X) (h : residualGroup B x),
      y = e * h ∧ ∀ u : Uᵣ, ∃ u' : Uᵣ, χᵣ u' = χᵣ u ∧
        e * (u.val : (B.group x).X) = (u'.val : (B.group x).X) * e) →
    ∀ {J' : Type p} [Fintype J'] (pick : J' → J), (∀ b, ∃ k a, tag b k = pick a) →
    Generic.SmoothStrong Uᵣ χᵣ (fun a => ρᵣ (pick a)) (fun a => label (pick a)) →
    (∀ d, Nontrivial (functionals Uᵣ χᵣ (ρᵣ d)) → Module.finrank ℂ (functionals Uᵣ χᵣ (ρᵣ d)) = 1) →
    ∀ (β : H r ≃ₜ* residualGroup B x) (axisᵣ : Uᵣ →* N r),
      (μ r).map β = ν₀ →
      (∀ h, (β (θ r h) : (B.group x).X) = ε * (β h : (B.group x).X) * ε⁻¹) →
      (∀ u, β (axisᵣ u) = (u : residualGroup B x)) → (∀ u, ψ r (axisᵣ u) = χᵣ u) →
      (∀ n : N r, β n ∈ Uᵣ) → (∀ a, Nonempty ((ρ a r).Equiv ((ρᵣ a).comp β.toMonoidHom))) →
    ∀ (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
      Match r = (fun f z => ResidualMatch B x D allowed s ε
        (Hecke.TestFunction.pullback β.symm.toHomeomorph f) z) →
    ∀ {Z : ι → Type e₁} [∀ i, Group (Z i)] [∀ i, TopologicalSpace (Z i)]
      [∀ i, IsTopologicalGroup (Z i)] [∀ i, SecondCountableTopology (Z i)]
      [∀ i, T2Space (Z i)] [∀ i, LocallyCompactSpace (Z i)]
      [∀ i, TotallyDisconnectedSpace (Z i)] [∀ i, MeasurableSpace (Z i)]
      [∀ i, BorelSpace (Z i)] (κ : ∀ i, Measure (Z i)) [∀ i, (κ i).IsHaarMeasure]
      (Γ : ι → Type a₁)
      (O : LeviOrbitFamily.{b,m,d₁,a₁} Γ μ (fun i => (θ i).toMonoidHom))
      (E₁ : LeviOrbitFamily.{b,e₁,l₁,a₁} Γ κ (fun i => MonoidHom.id (Z i)))
      {L₁ : ι → Type k₁} [∀ i, Fintype (L₁ i)] (q : ∀ i, L₁ i → ℂ)
      {R₀ : ∀ i, L₁ i → Type v₁} [∀ i b, AddCommGroup (R₀ i b)] [∀ i b, Module ℂ (R₀ i b)]
      (τ : ∀ i b, Representation ℂ (Z i) (R₀ i b)) (ha : ∀ i b, IsAdmissible (τ i b)),
      (∀ i, i ≠ r → ∀ a, HasCycleBlock.{u,v,w,i,g,r,o,a,l,e,d,m,y,b,d₀,d₁,a₁,l₁,e₁}
        D σ hσ θ O E₁ i (n i) (len i) (sign i) (N i) (ψ i) (ρ a i) (Match i)
        (∑ b, q i b • Character.distribution (κ i) (τ i b) (ha i b))) →
    let Eᵣ := D.E x s
    let Lp := B.Y.group Eᵣ.split.pos.param.group
    let Lm := B.Y.group Eᵣ.split.neg.param.group
    let S₀ := Distribution.tensor (packetAtZero B Eᵣ.split.pos.param Eᵣ.posPacket)
      (packetAtZero B Eᵣ.split.neg.param Eᵣ.negPacket)
    ∀ (δ : Z r ≃ₜ* connectedPair Lp Lm)
      (Fᵣ : Γ r → Distribution (B.group x).X) (Gᵣ : Γ r → Distribution (Lp.X × Lm.X)),
      (∀ φ : SchwartzBruhat (B.group x).X, B.S.Support (B.P x) s φ →
        ∀ h : SchwartzBruhat (Lp.X × Lm.X),
          Eᵣ.transfer.matching _ _ _ Eᵣ.xi φ h → ∀ γ, Fᵣ γ φ = Gᵣ γ h) →
      (∀ γ f, O.factorSum r γ f = Fᵣ γ (cosetTest (residualGroup B x)
        (B.group x).identity.isOpen ε (Hecke.TestFunction.pullback β.symm.toHomeomorph f))) →
      (∀ γ h, E₁.factorSum r γ h = Gᵣ γ (pairExtension Lp Lm δ h)) →
      (∀ h, ∑ a, q r a * Character.distribution (κ r) (τ r a) (ha r a) h =
        S₀ (pairExtension Lp Lm δ h)) →
    let Defines := fun (w' : Lift P P) (A' : ∀ a, (w'.act (π a)).Equiv (π a)) =>
      ∀ (f : SchwartzBruhat (∀ i, H i)) (g : SchwartzBruhat (∀ i, Z i)),
        (∀ γ, O.productSum γ f = E₁.productSum γ g) →
        (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ∑ b, ∑ k : (Sᵣ b).I,
          twistedDistribution ν (π (tag b k)) (hπ (tag b k)) (A' (tag b k)).toLinearMap
          (Hecke.TestFunction.pullback α.toHomeomorph f) =
        ∑ a : ∀ i, L₁ i, (∏ i, q i (a i)) *
          Character.distribution (Measure.pi κ) (FiniteTensor.external (fun i => τ i (a i)))
            (FiniteTensor.isAdmissible_external (fun i => τ i (a i)) (fun i => ha i (a i))) g
    Defines w A →
    ∀ (U : Subgroup G) (χ : U →* ℂˣ) (C : JacquetCell U)
      (R : ∀ a, (P.ind (π a)).IntertwiningMap (P.ind (w.act (π a))))
      (Δ : ∀ a, Splitting.{h, max h x, s, k} (P.ind (π a))),
        IsClosed (P.P : Set G) → IsClosed (C.domain : Set G) →
        Topology.IsOpenEmbedding
          (fun q : P.P × C.domain => (q.1 : G) * C.long⁻¹ * (q.2 : G)) →
        IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) →
        IsClosed (U : Set G) → IsOpen (χ.ker : Set U) →
        (∃ K : Set G, IsCompact K ∧ ∀ x : G, ∃ p : P.P, ∃ y ∈ K, (p : G) * y = x) →
        Jacquet.Localization.IsLimitOfCompactSubgroups U →
        HeredityGeometry P.P U P.split.projection P.half χ U₀ χ₀ →
        (∀ b, IsSmooth ((π b).comp P.split.projection)) →
        (∀ a, Nontrivial (functionals U₀ χ₀ (π a)) →
          ∃ (ω : functionals U₀ χ₀ (π a)) (Ω : functionals U χ (P.ind (π a)))
            (Ωw : functionals U χ (P.ind (w.act (π a)))),
            ω ≠ 0 ∧ Ω ≠ 0 ∧ JacquetValue C χ P (π a) ω.val Ω ∧
            JacquetValue C χ P (w.act (π a)) ω.val Ωw ∧
            w.WhittakerEquation (π a) (R a) Ω Ωw) →
    let Y := fun a => P.ind (π (pick a))
    let T := fun a => w.selfMap (π (pick a)) (R (pick a)) (A (pick a))
    let Δ' := fun a => Δ (pick a)
    ∀ (hY : ∀ a, IsAdmissible (Y a)),
      M.residual.Smaller G₀ ∧ (∀ i, i ≠ r → n i < G₀.degree) ∧
      (∃ (p : J → ℂˣ) (T : ∀ a i, Extension (θ i) (ρ a i)),
        (∀ a i (ℓ : functionals (N i) (ψ i) (ρ a i)),
          ℓ.val.comp ((if i = r then (p a : ℂ) else 1) • (T a i).toLinearMap) = ℓ.val) ∧
        ∀ a y, e a (A a y) =
          (p a : ℂ) • PiTensorProduct.map (fun i => (T a i).toLinearMap) (e a y)) ∧
      (∀ (w' : Lift P P) (A' : ∀ a, (w'.act (π a)).Equiv (π a)),
        (∃ z : P.M, z ∈ Subgroup.center P.M ∧ w'.rep = w.rep * z) →
        Defines w' A' → w'.levi = w.levi ∧ ∀ a, (A' a).toLinearMap = (A a).toLinearMap) ∧
      SmoothStrong U₀ χ₀ (fun a => π (pick a)) (fun a => label (pick a)) ∧
      (∀ a (ω : functionals U₀ χ₀ (π a)), ω.val.comp (A a).toLinearMap = ω.val) ∧
      FixesGeneric (fun a => w.selfMap (π a) (R a) (A a)) Δ U χ ∧
      ∃ z : Occ Δ' → ℂ, Diagonal T Δ' z ∧
        (∃ a : Occ Δ', Generic Δ' U χ a ∧ (∀ a', Generic Δ' U χ a' → a' = a) ∧ z a = 1 ∧
          ∀ s, label (pick a.1) s = 1) ∧
        ∃ f : SchwartzBruhat G, f ≠ 0 ∧ operatorSum dg Y hY T f = 1

end Langlands.Endoscopy.Tempered
