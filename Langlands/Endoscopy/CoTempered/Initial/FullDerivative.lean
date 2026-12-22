import Langlands.Endoscopy.CoTempered.StarPacketInitial
import Langlands.Endoscopy.CoTempered.Initial.Scalar
import Langlands.Endoscopy.ECR.AubertDerivative
import Langlands.Endoscopy.ECR.PreviousDerivative
import Langlands.Endoscopy.ECR.TopPacketDerivative

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR

universe u g r w v a i j l m o t
variable {W : Type w} [DecidableEq W] {U : Type a}

/-- The packet and rank data at one block, with the good source occurrences
and their generator evaluations identified in the derivative system. -/
structure FullBlock (S : DerivativeSystem.{w,v} W) (σ : S.Rep) (q : U)
    (D : Module.End ℕ (U →₀ ℕ)) (c : W) (d : ℕ) where
  ι : Type i
  κ : Type j
  [fi : Fintype ι]
  [fj : Fintype κ]
  P : GoodFamily ι
  Q : GoodFamily κ
  A : JordanShortening P Q (c,d)
  I : Type l
  J : Type m
  L : PairedPacket.{l,i,o} I P.Full
  M : PairedPacket.{m,j,t} J Q.Full
  s : I ↪ U
  z : J ↪ U
  x : L.Occ
  label : s (L.label x) = q
  mem : ∀ b n, (b,n) ∈ S.param σ ↔ ∃ h, A.label h = (b,n)
  gen : ∀ h b n, A.label h = (b,n) → L.pairing x (P.gen h) = S.gen σ b n
  top : TopPacketDerivative A L M D ((S.param σ).count (c,d)) s z
  rank : DerivativeRank D ((S.param σ).count (c,d)) s z

attribute [local instance] FullBlock.fi FullBlock.fj

variable {S : DerivativeSystem.{w,v} W} {σ : S.Rep} {q : U}

theorem FullBlock.exceptional_iff {D : Module.End ℕ (U →₀ ℕ)} {c : W} {d : ℕ}
    (B : FullBlock S σ q D c d) (hc : (c,d) ∈ S.param σ) :
    ((3 ≤ d ∧ (c, d - 2) ∈ S.param σ ∧ S.gen σ c d ≠ S.gen σ c (d - 2)) ∨
      (d = 2 ∧ S.gen σ c 2 = -1)) ↔ B.A.Exceptional (B.L.pairing B.x) := by
  obtain ⟨x,hx⟩ := (B.mem c d).mp hc
  constructor
  · rintro (⟨hd',hm,hne⟩ | ⟨h2,hs⟩)
    · obtain ⟨y,hy⟩ := (B.mem c (d - 2)).mp hm
      exact Or.inr ⟨hd', x, y, hx, hy, by rwa [B.gen x _ _ hx, B.gen y _ _ hy]⟩
    · subst d
      exact Or.inl ⟨rfl, x, hx, (B.gen x _ _ hx).trans hs⟩
  · rintro (⟨h2,y,hy,hs⟩ | ⟨hd',y,z,hy,hz,hne⟩)
    · change d = 2 at h2
      subst d
      exact Or.inr ⟨rfl, (B.gen y _ _ hy).symm.trans hs⟩
    · exact Or.inl ⟨hd', (B.mem _ _).mpr ⟨z,hz⟩,
        by rwa [← B.gen y _ _ hy, ← B.gen z _ _ hz]⟩

theorem FullBlock.zero_iff {D : Module.End ℕ (U →₀ ℕ)} {c : W} {d : ℕ}
    (B : FullBlock S σ q D c d) (hS : S.Criterion)
    (hd : 2 ≤ d) (hc : (c,d) ∈ S.param σ) :
    S.deriv c d σ = none ↔ (D ^ (S.param σ).count (c,d)) (Finsupp.single q 1) = 0 := by
  have h := B.top.power_zero_iff B.rank B.x
  rw [B.label] at h
  rw [hS.deriv_eq_none_iff σ c d hd hc, B.exceptional_iff hc, h]

theorem checkAppendix {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (Y : F.TopologicalData)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (C : letI := Y.topology; ClassicalParabolics F.Carrier G)
    (π₀ : SmoothRep.{0,g,r} ℂ G) (dim : W → ℕ) (hS : S.Criterion)
    (a : Equiv.Perm U) (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (h : ∀ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      ECR.AubertDerivative a (D c d) (D' c d) ∧
      Nonempty (FullBlock S σ q (D c d) c d) ∧
      (2 ≤ (S.param σ).count (c,d) →
        Nonempty (PreviousDerivative (D c d) q ((S.param σ).count (c,d)))) ∧
      (D' c d (Finsupp.single (a q) 1) ≠ 0 →
        JacquetTwistOccurs Y C π₀ (dim c) (-(((d : ℝ) - 1) / 2)))) :
    InitialJacquetInputs Y C π₀ dim S σ q (a q) (aubertAction a).toLinearMap D D' := by
  refine ⟨(aubertAction a).injective, aubertAction_single a q 1, ?_⟩
  intro c d hd hc
  obtain ⟨ha,⟨B⟩,hp,hj⟩ := h c d hd hc
  refine ⟨ha _, B.zero_iff hS hd hc, ?_, hj⟩
  intro hk hz
  obtain ⟨H⟩ := hp hk
  exact H.nonzero hz

open Aubert.General

universe h
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (Y : F.TopologicalData) {G : Type g} [Group G] [TopologicalSpace G]
    [NonarchimedeanGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (C : letI := Y.topology; ClassicalParabolics F.Carrier G) (π₀ : SmoothRep.{0,g,r} ℂ G)
    (m : ℕ) (s : ℝ) (z : U →₀ ℕ)

theorem JacquetExpansion.occurs (H : JacquetExpansion Y C π₀ m s z) (hz : z ≠ 0) :
    JacquetTwistOccurs Y C π₀ m s := by
  let := Y.topology
  rcases H with ⟨_,h⟩ | ⟨P, hP, hm, ρ, hu, I, b, j, τ, n, he, hn⟩
  · exact (hz h).elim
  exact JacquetTwistOccurs.of_derivative_sum Y C π₀ m s P hP hm z ρ hu b j τ n he hn hz

open Langlands.LocalFactor.CommonClosure

private theorem locallyProfiniteNA (G : Type g) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] :
    NonarchimedeanGroup G where
  is_nonarchimedean := by
    intro V hV
    obtain ⟨K, _, hK⟩ := ((Topology.LocallyProfiniteProof.vanDantzig G).mp
      Topology.isLocallyProfinite_of_mathlib).2 V hV
    exact ⟨K, hK⟩

variable (X : StarCaseData.{u,g,r,i,o,w} W)
local notation "Y₀" => fieldData X.D.factors.F X.D.factors.E

theorem checkBlocks (M : Setting S) (hS : S.Criterion) (a : Equiv.Perm U)
    (D D' : W → ℕ → Module.End ℕ (U →₀ ℕ)) (q₀ : U) :
    letI := (Y₀).topology
    letI := locallyProfiniteNA X.D.G₀
    ∀ C : ClassicalParabolics X.D.factors.E.field X.D.G₀,
      IsAlmostSupercuspidal C X.D.π₀ →
      (∀ c d, 2 ≤ d → (c,d) ∈ M.φ₀ →
        ECR.AubertDerivative a (D c d) (D' c d) ∧
        Nonempty (FullBlock S M.σ₀ q₀ (D c d) c d) ∧
        (2 ≤ M.φ₀.count (c,d) →
          Nonempty (PreviousDerivative (D c d) q₀ (M.φ₀.count (c,d)))) ∧
        JacquetExpansion Y₀ C X.D.π₀ (X.dim c) (-(((d : ℝ) - 1) / 2))
          (D' c d (Finsupp.single (a q₀) 1))) →
      M.initialBlocks := by
  let := (Y₀).topology
  let := locallyProfiniteNA X.D.G₀
  intro C ha H
  refine M.initialBlocks_of_almost Y₀ C X.D.π₀ ha
    (checkAppendix Y₀ C X.D.π₀ X.dim hS (σ := M.σ₀) (q := q₀) a D D' ?_)
  intro c d hd hm
  rw [M.param₀] at hm ⊢
  obtain ⟨hA, hF, hP, hJ⟩ := H c d hd hm
  exact ⟨hA,hF,hP, hJ.occurs _ _ _ _ _ _⟩

end Langlands.Endoscopy.CoTempered
