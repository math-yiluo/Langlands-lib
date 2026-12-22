import Langlands.Endoscopy.CoTempered.Initial.ChosenSign
import Langlands.Endoscopy.CoTempered.StarPacketFamily
import Langlands.Endoscopy.CoTempered.JacquetOddRule

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR
open Langlands.LocalFactor CommonClosure
open scoped Classical

universe u g r i o w t v k e a l m b f p₁ p₂ r₁ r₂ o₁ o₂

private theorem packetNA (G : Type g) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    NonarchimedeanGroup G where
  is_nonarchimedean := by
    intro V hV
    obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 V hV
    exact ⟨K,hK⟩

variable {W : Type w}

def recoveryParameter {S : DerivativeSystem.{w,e} W} (M : Setting.{w,e,b} S) :=
  if Even M.n then M.φ₀ else M.φ₀ + Multiset.replicate 2 (M.b,1)

structure SameTypeData (X : StarCaseData.{u,g,r,i,o,w} W) (P : X.Parabolics) where
  S : DerivativeSystem.{w,e} W
  M : Setting.{w,e,b} S
  φ : M.φ₀ = X.φ₀
  weil : M.b = X.block
  len : M.n = X.D.b
  π : M.Summand
  hnt : M.IsHNT π
  ambient : M.p π M.b M.n = X.D.ambientValue
  U : Type m
  j : S.Rep ↪ U
  A : Equiv.Perm U
  D : W → ℕ → Module.End ℕ (U →₀ ℕ)
  D' : W → ℕ → Module.End ℕ (U →₀ ℕ)
  base : ∀ σ c d, d ≤ 1 → (c,d) ∈ S.param σ → AtGenerator.{i} (S.gen σ c d)
  read : ∀ σ c d, 2 ≤ d → (c,d) ∈ S.param σ →
    S.deriv c d σ = readJacquet j ((D c d ^ (S.param σ).count (c,d)) (Finsupp.single (j σ) 1))
  tables : ∀ σ c d, 2 ≤ d → (c,d) ∈ S.param σ →
    ∃ B : FullBlock.{w,e,m,p₁,p₂,r₁,r₂,o₁,o₂} S σ (j σ) (D c d) c d,
      FullBlock.Labels (S := S) (σ := σ) j B
  dual : ∀ c d, 2 ≤ d → AubertDerivative A (D c d) (D' c d)
  previous : ∀ c d, 2 ≤ d → (c,d) ∈ M.φ₀ → 2 ≤ M.φ₀.count (c,d) →
    S.deriv c d M.σ₀ = none →
    Nonempty (PreviousDerivative (D c d) (j M.σ₀) (M.φ₀.count (c,d)))
  jacquet : letI := (fieldData X.D.factors.F X.D.factors.E).topology
            letI := packetNA X.D.G₀
            ∀ c d, 2 ≤ d → (c,d) ∈ M.φ₀ →
              JacquetExpansion.{u,g,r,m,f} (fieldData X.D.factors.F X.D.factors.E) P X.D.π₀
                (X.dim c) (-(((d : ℝ) - 1) / 2)) (D' c d (Finsupp.single (A (j M.σ₀)) 1))
  three : ∀ σ c d, 3 ≤ d → (S.param σ).count (c,d) = 3 → S.deriv c d σ = none →
    Nonempty ((JacquetSpectrum.mk S.Rep S.param S.gen U j D).OddPrevious σ c d)
  res : U → S.Rep
  residual : ¬Even M.n → X.D.residualValue = S.gen (res (A (j (M.dual π)))) M.b 1
  I : W → Module.End ℕ (U →₀ ℕ)
  seg : U → Multiset (W × ℤ × ℕ)
  emb : U → List (W × ℤ × ℕ) → S.Rep → Prop
  opposite : ¬Even M.n → InitialOpposite D' res seg emb
  standard : InitialStandardStep S j A D' I res seg
  zero : ∀ c ∈ initialOnes (recoveryParameter M),
    InitialZero S j (D c 1) c ∧
    AubertDerivative A (D c 1) (D' c 1) ∧
    ∀ t, PairRestriction S j t (I c) (Multiset.replicate 2 (c,1))
  rankOne : ∀ c ∈ initialGaps (recoveryParameter M),
    AubertDerivative A (I c) (I c) ∧ InitialRankOne S j A c (D c 1) (I c)

theorem SameTypeData.top {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData.{u,g,r,i,o,w,e,m,b,f,p₁,p₂,r₁,r₂,o₁,o₂} X P)
    (σ : Z.S.Rep) (c : W) (d : ℕ) (hd : 2 ≤ d) (hm : (c,d) ∈ Z.S.param σ) :
    ∃ B : FullBlock.{w,e,m,p₁,p₂,r₁,r₂,o₁,o₂} Z.S σ (Z.j σ) (Z.D c d) c d, B.Output Z.j := by
  obtain ⟨B,L⟩ := Z.tables σ c d hd hm
  exact ⟨B,L.output (Z.read σ c d hd hm)⟩

private theorem oddIntermediate {S : DerivativeSystem.{w,e} W} (M : Setting.{w,e,b} S)
    (hn : ¬Even M.n) (ho : ∀ c d, (c,1) ∈ M.φ₀ → (c,d) ∈ M.φ₀ → Odd d) :
    ∀ c d, (c,1) ∈ M.φ₀ + Multiset.replicate 2 (M.b,1) →
      (c,d) ∈ M.φ₀ + Multiset.replicate 2 (M.b,1) → Odd d := by
  intro c d h1 hd
  simp only [Multiset.mem_add, Multiset.mem_replicate, Prod.mk.injEq] at h1 hd
  rcases hd with h | ⟨_,_,rfl⟩
  · rcases h1 with h1 | ⟨_,rfl,_⟩
    · exact ho c d h1 h
    exact Nat.not_even_iff_odd.mp (fun he => hn ((M.parity d h).mp he))
  exact odd_one

def SameTypeData.Matches {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData X P) {Λ : Type l} {L : StandardModules.{g,r,l} Λ} {ρ : Λ}
    (H : HNTRealization X.D L ρ) : Prop :=
  ∃ f : Λ → W, f ρ = Z.M.b ∧
    Z.seg (Z.A (Z.j Z.M.σ₀)) = H.m₀.map (recordSegment f) ∧
    (¬Even Z.M.n → Z.seg (Z.A (Z.j (Z.M.dual Z.π))) =
      (H.m₀.hnt ρ X.D.factors.a X.D.factors.b).map (recordSegment f)) ∧
    (Even Z.M.n → ¬(∃ d, (Z.M.b,d) ∈ Z.M.φ₀ ∧ Z.M.n ≤ d) → 0 < (Z.M.n-Z.M.dLow)/2 →
      ∃ emb, HalfPull Z.D' emb ∧ emb (Z.A (Z.j (Z.M.dual Z.π)))
        (List.ofFn (recordSegment f ∘ H.induced.seg)))

theorem SameTypeData.rules {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData X P) (hS : Z.S.Criterion) :
    InitialRecoveryRules Z.S Z.j Z.A Z.D Z.D' Z.I (recoveryParameter Z.M) := by
  refine ⟨hS,(checkFullCoefficients Z.S Z.j Z.D Z.top).1,fun c hc => (Z.zero c hc).1,
    ?_, fun c hc => (Z.zero c hc).2.2, fun c hc => (Z.rankOne c hc).1,
    fun c hc => (Z.rankOne c hc).2⟩
  intro c hc d hd
  by_cases h : d = 1
  · subst d; exact (Z.zero c hc).2.1
  exact Z.dual c d (by omega)

theorem SameTypeData.inducing {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData X P) (hS : Z.S.Criterion)
    (ho : ∀ c d, (c,1) ∈ Z.M.φ₀ → (c,d) ∈ Z.M.φ₀ → Odd d) (hr : Z.M.initialBlocks) :
    Z.seg (Z.A (Z.j Z.M.σ₀)) = initialStandard Z.M.φ₀ := by
  have R := Z.rules hS
  have hsub : initialOnes Z.M.φ₀ ⊆ initialOnes (Z.M.φ₀ + Multiset.replicate 2 (Z.M.b,1)) :=
    fun _ h => mem_initialOnes.mpr (Multiset.mem_add.mpr (.inl (mem_initialOnes.mp h)))
  have R₀ : InitialRecoveryRules Z.S Z.j Z.A Z.D Z.D' Z.I (Z.S.param Z.M.σ₀) := by
    rw [Z.M.param₀]
    unfold recoveryParameter at R
    split at R
    · exact R
    exact ⟨R.criterion, R.full, fun c h => R.zero c (hsub h),fun c h => R.transport c (hsub h),
      fun c h => R.restrict c (hsub h),fun c h => R.commute c (gaps_mono _ _ h),
      fun c h => R.split c (gaps_mono _ _ h)⟩
  have hred : InitialReduced Z.S Z.M.σ₀ := by
    unfold InitialReduced; rw [Z.M.param₀]; exact hr
  have hs := (initialRecovery _ _ _ _ _ _ _ _ Z.standard Z.M.σ₀ R₀ hred
    (by rw [Z.M.param₀]; exact ho)).1
  rwa [Z.M.param₀] at hs

theorem SameTypeData.peel {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData X P) {Λ : Type l} {L : StandardModules.{g,r,l} Λ} {ρ : Λ}
    {H : HNTRealization X.D L ρ} (hz : Z.Matches H) (hn : ¬Even Z.M.n)
    (hs : Z.seg (Z.A (Z.j Z.M.σ₀)) = initialStandard Z.M.φ₀) :
    ∃ q, Finsupp.single q 1 ≤ pairJacquet Z.D' Z.M.b (Z.M.n/2)
        (Finsupp.single (Z.A (Z.j (Z.M.dual Z.π))) 1) ∧
      Z.res q = Z.res (Z.A (Z.j (Z.M.dual Z.π))) := by
  obtain ⟨f,hf,hind,hamb,_⟩ := hz
  specialize hamb hn
  have hn' : ¬Even X.D.b := by rw [← Z.len]; exact hn
  rw [hind] at hs
  rw [recordHnt f ρ _ _ X.gl hn',hf,hs] at hamb
  rw [Z.len]
  obtain ⟨q,hq,_,he⟩ := initialPeel _ _ _ _ (Z.opposite hn) _ _ _ _ (by
    intro x hx
    obtain ⟨c,hc,hx⟩ := Multiset.mem_sum.mp hx
    exact ⟨c,_,(Finset.mem_filter.mp hc).2,Multiset.mem_singleton.mp hx⟩) hamb
  exact ⟨q,hq,he⟩

theorem SameTypeData.move {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData X P) {Λ : Type l} {L : StandardModules.{g,r,l} Λ} {ρ : Λ}
    {H : HNTRealization X.D L ρ} (hz : Z.Matches H) (hn : ¬Even Z.M.n)
    (hs : Z.seg (Z.A (Z.j Z.M.σ₀)) = initialStandard Z.M.φ₀)
    (q : Z.U) (h : pairJacquet Z.D' Z.M.b (Z.M.n/2) (Finsupp.single (Z.A (Z.j (Z.M.dual Z.π))) 1) =
      Finsupp.single q (2 ^ (Z.M.n/2))) : Z.res q = Z.res (Z.A (Z.j (Z.M.dual Z.π))) := by
  obtain ⟨p,hp,he⟩ := Z.peel hz hn hs
  have hq : p = q := by
    by_contra hne
    rw [h,Finsupp.single_le_iff,Finsupp.single_eq_of_ne hne] at hp
    omega
  exact hq ▸ he

theorem SameTypeData.intermediate {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData X P) (hn : ¬Even Z.M.n) (hS : Z.S.Criterion)
    (ho : ∀ c d, (c,1) ∈ Z.M.φ₀ → (c,d) ∈ Z.M.φ₀ → Odd d)
    (σ : Z.S.Rep) (hp : Z.S.param σ = Z.M.φ₀ + Multiset.replicate 2 (Z.M.b,1))
    (hr : InitialReduced Z.S σ) (hmem : (Z.M.b,1) ∈ Z.S.param σ) :
    Z.S.gen (Z.res (Z.A (Z.j σ))) Z.M.b 1 =
      if Even ((Z.S.param σ).count (Z.M.b,1)) then -Z.S.gen σ Z.M.b 1 else Z.S.gen σ Z.M.b 1 := by
  have R : InitialRecoveryRules Z.S Z.j Z.A Z.D Z.D' Z.I (Z.S.param σ) := by
    rw [hp]; simpa [recoveryParameter,hn] using Z.rules hS
  obtain ⟨_,hpar,hg⟩ := initialRecovery _ _ _ _ _ _ _ _ Z.standard σ R hr
    (by rw [hp]; exact oddIntermediate Z.M hn ho)
  rw [hg _ _ (by rw [hpar,mem_initialRest_one]; exact hmem)]
  simp only [mem_initialEven,hmem,true_and]

theorem SameTypeData.pairRules {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData X P) : InitialPairRules Z.S Z.j Z.D := by
  obtain ⟨_,h2,h3⟩ := checkFullCoefficients Z.S Z.j Z.D Z.top
  refine ⟨h2,?_⟩
  intro σ φ b d hd hp hc hz
  have hk : (Z.S.param σ).count (b,d) = 3 := by
    rw [hp, Multiset.count_add, hc, Multiset.count_replicate_self]
  obtain ⟨H⟩ := Z.three σ b d hd hk hz
  have he := H.D.odd (show Odd ((Z.S.param σ).count (b,d)) by rw [hk]; exact ⟨1,rfl⟩)
    (h3 σ b d hd hk hz)
  rw [H.lower] at he
  have ht : Z.S.param H.τ = φ + Multiset.replicate 2 (b,d-2) := by
    have ht : Z.S.param H.τ =
      JacquetBlocks.residualB (Z.S.param σ) b d ((Z.S.param σ).count (b,d)) := H.param
    rw [ht,hk,hp,JacquetBlocks.residualB,JacquetBlocks.added,ite_eq_left (show 2 < d from hd)]
    exact congrArg (· + Multiset.replicate 2 (b,d-2)) (add_tsub_cancel_right φ _)
  refine ⟨H.τ,?_,ht,fun c e hm => H.gen c e ?_⟩
  · change (Z.D b d ^ ((Z.S.param σ).count (b,d)-1)) (Finsupp.single (Z.j σ) 1) =
      ((Z.S.param σ).count (b,d)-1).factorial • Finsupp.single (Z.j H.τ) 1 at he
    simpa [hk,Finsupp.smul_single,Nat.factorial] using he
  · change (c,e) ∈ Z.S.param H.τ
    rw [ht]
    exact Multiset.mem_add.mpr (.inl hm)

theorem SameTypeData.sign {X : StarCaseData.{u,g,r,i,o,w} W} {P : X.Parabolics}
    (Z : SameTypeData X P) {Λ : Type l} {L : StandardModules.{g,r,l} Λ} {ρ : Λ}
    {H : HNTRealization X.D L ρ} (hz : Z.Matches H)
    (ho : ∀ c d, (c,1) ∈ X.φ₀ → (c,d) ∈ X.φ₀ → Odd d)
    (h : X.Almost P) :
    initialSign X.φ₀ X.block X.D.b =
      if Even X.D.b then X.D.ambientValue else X.D.ambientValue / X.D.residualValue := by
  have hS := checkCriterion Z.S Z.j Z.D Z.base Z.top
  have hr : Z.M.initialBlocks := by
    let := (fieldData X.D.factors.F X.D.factors.E).topology
    let := packetNA X.D.G₀
    apply Z.M.initialBlocks_of_almost (fieldData X.D.factors.F X.D.factors.E) P X.D.π₀ h
      (dim := X.dim) (q₀ := Z.j Z.M.σ₀) (p₀ := Z.A (Z.j Z.M.σ₀))
      (A := (aubertAction Z.A).toLinearMap) (D := Z.D) (D' := Z.D')
    refine ⟨(aubertAction Z.A).injective, aubertAction_single Z.A _ 1, ?_⟩
    intro c d hd hm
    obtain ⟨B,_⟩ := Z.top Z.M.σ₀ c d hd hm
    have hv := B.zero_iff hS hd hm
    refine ⟨Z.dual c d hd _,hv,?_,?_⟩
    · rw [Z.M.param₀] at hm ⊢
      rw [Z.M.param₀] at hv
      intro hk hz
      obtain ⟨E⟩ := Z.previous c d hd hm hk (hv.mpr hz)
      exact E.nonzero hz
    · rw [Z.M.param₀] at hm
      exact (Z.jacquet c d hd hm).occurs _ _ _ _ _ _
  rw [← Z.φ] at ho
  have hs := Z.inducing hS ho hr
  have h2 := (checkFullCoefficients Z.S Z.j Z.D Z.top).2.1
  rw [← Z.φ, ← Z.weil, ← Z.len, ← Z.ambient]
  by_cases hc : ¬Even Z.M.n ∧ ∀ d, (Z.M.b,d) ∉ Z.M.φ₀
  · rw [ite_eq_right hc.1, Z.residual hc.1]
    exact EmptyLine.comparison Z.M hS hr Z.π hc.1 hc.2 h2
      (fun d hd => Z.dual Z.M.b d (by omega)) Z.res
      (Z.move hz hc.1 hs) (Z.intermediate hc.1 hS ho)
  have hi : (Z.M.chosen Z.π).Inputs := by
    refine Z.M.chosen_inputs Z.π Z.top hS hr hc ?_
    intro hu hpos
    by_cases hn : Even Z.M.n
    · obtain ⟨f,hf,hi,_,he⟩ := hz
      obtain ⟨emb,E,hE⟩ := he hn hu hpos
      have hh := HalfEmbedding.of_hnt H X.gl f hf (hi.symm.trans hs) E hE
      rw [← Z.len] at hh
      exact hh.prefix (Z.dual Z.M.b) _ (by omega)
    · obtain ⟨p,hp,_⟩ := Z.peel hz hn hs
      exact prefix_of_pair hn (Z.dual Z.M.b) hp _ (by omega)
  have he := (Z.M.chosen Z.π).initialSign_eq hS hi hr Z.π ⟨rfl,Z.hnt⟩
  change initialSign Z.M.φ₀ Z.M.b Z.M.n =
    if Even Z.M.n then Z.M.p Z.π Z.M.b Z.M.n
    else Z.M.p Z.π Z.M.b Z.M.n / Z.M.initialResidual Z.π at he
  rw [he]
  split
  · rfl
  next hn =>
    rw [Z.residual hn]
    have heq : Z.S.gen (Z.res (Z.A (Z.j (Z.M.dual Z.π)))) Z.M.b 1 = Z.M.initialResidual Z.π :=
      checkResidual (Z.M.chosen Z.π) hS hi hr Z.π ⟨rfl,Z.hnt⟩ hn Z.pairRules
      (fun d hd => Z.dual Z.M.b d (by omega)) Z.res
      (Z.move hz hn hs) (Z.intermediate hn hS ho)
    rw [heq]

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {Λ : Type l} {L : StandardModules.{g,r,l} Λ}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R L}

theorem checkPacket (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R L W ok)
    (P : c.X.Parabolics)
    (hT : TensorBlocksStatement.{u}) (hB : BlockGammaStatement.{u,u})
    (hs : WeilSpectrumStatement.{u,u}) (hL : BlockLambdaStatement.{u})
    (H : InitialFactorData c.X.D.factors c.X.φ₀) (Y : InitialWeilData H c.X.block)
    (Z : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      ∃ z : SameTypeData c.X P, z.Matches c.mark.hnt) :
    c.X.Almost P → c.X.D.Equation := by
  intro h
  refine checkWithFactors c.blocks hT hB hs hL H Y ?_ ?_
  · intro b d h1 hd
    exact Nat.odd_iff.mpr (c.lengthParity b d 1 hd h1)
  · intro hg
    obtain ⟨z,hz⟩ := Z hg
    exact z.sign hz (fun b d h1 hd => Nat.odd_iff.mpr (c.lengthParity b d 1 hd h1)) h

end Langlands.Endoscopy.CoTempered
