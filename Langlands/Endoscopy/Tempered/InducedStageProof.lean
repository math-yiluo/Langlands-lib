import Langlands.Endoscopy.Tempered.InducedStageStatement
import Langlands.Endoscopy.Tempered.CentralExchangeProof
import Langlands.Endoscopy.Tempered.SinglePairProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory Packet
open scoped Classical

universe u v w i g r o a

namespace InducedLabels

/-- A matrix coefficient on a retract is a coefficient on the ambient
representation, with the functional pulled back by the projection. -/
theorem tempered_retract {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace (G ⧸ Subgroup.center G)] {μ : Measure (G ⧸ Subgroup.center G)}
    [μ.IsHaarMeasure] {V U : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] {ρ : Representation ℂ G V} {τ : Representation ℂ G U}
    (ι : τ.IntertwiningMap ρ) (p : ρ.IntertwiningMap τ) (h : ∀ y, p (ι y) = y)
    (ha : IsAdmissible τ) (ht : IsTemperedModCenter ρ μ) : IsTemperedModCenter τ μ := by
  obtain ⟨_, c, hc⟩ := ht
  let d : UnitaryCentralCharacter τ :=
    { character := c.character
      isOpen_ker := c.isOpen_ker
      norm_eq_one := c.norm_eq_one
      acts := fun z y => by
        apply Function.LeftInverse.injective (show Function.LeftInverse p ι from h)
        rw [ι.isIntertwining, c.acts, map_smul] }
  refine ⟨ha, d, ?_⟩
  intro ℓ y ε hε
  have he : d.coefficientNorm ℓ y = c.coefficientNorm (contragredientMap p ℓ) (ι y) := by
    funext x
    induction x using Quotient.inductionOn with
    | _ t =>
      change ‖ℓ.val (τ t y)‖ = ‖ℓ.val (p (ρ t (ι y)))‖
      rw [p.isIntertwining, h]
  rw [he]
  exact hc _ _ ε hε

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {q : B.Presentation x}

theorem PrincipalInduction.ecr1 {N : q.Counts} (h : PrincipalInduction R q)
    (hp : B.Presents x) (ht : x.G.Tempered x.ψ) (S : R.Splitting q N) : D.ECR1 x := by
  intro f t hm
  rw [h _ _ hm, ECR.Spectrum.connectedValue, ECR.Spectrum.distribution,
    PacketTable.sArthur_eq_zero hp ht, add_zero, ← Equiv.sum_comp N.matchOcc,
    Fintype.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  let c := (B.packet q.residual).toSupport j
  have he := Summands.trace_scalar (B.group x) (S c) (R.adm q c)
    (fun b => (N.label c.val b).property) 1 (fun _ => 1)
    (fun b y => by simp) t.val
  rw [Character.distribution_apply]
  refine he.trans (Finset.sum_congr rfl fun b _ => ?_)
  rw [N.preserves, map_zero, AddChar.map_zero_eq_one]
  rfl

theorem PreservesTempered.members {N : q.Counts} (h : PreservesTempered R q)
    (hp : B.Presents x) (ht : x.G.Tempered x.ψ) (hr : B.TemperedMembers q.residual)
    (S : R.Splitting q N) : B.TemperedMembers x := by
  have hg : ∀ j, B.C.arthurDim (q.gl j) = 1 := by
    intro j
    apply hp.2.mp ht
    rw [q.blocks]
    simp
  intro j
  obtain ⟨⟨a, b⟩, rfl⟩ := N.matchOcc.surjective j
  rw [N.preserves]
  let c := (B.packet q.residual).toSupport a
  let := borel ((B.group x).X ⧸ Subgroup.center (B.group x).X)
  have : BorelSpace ((B.group x).X ⧸ Subgroup.center (B.group x).X) := ⟨rfl⟩
  exact tempered_retract ((S c).inc b) ((S c).proj b) ((S c).retract b)
    (N.label c.val b).property (h hg c (hr a))

private theorem det_of_dual_dim (hdim : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (hk : B.C.kind (B.P x).group = .evenO) : (B.P x).family.det (z _) = 0 := by
  rw [B.kind, B.group_eq] at hk
  have hd : (x.G.degree : ZMod 2) = 0 := by
    generalize x.G = G at *
    cases G <;> simp_all only [Index.kind, Index.degree, Nat.cast_mul, Nat.cast_ofNat,
      CharTwo.two_eq_zero, zero_mul, reduceCtorEq]
  have hc : B.C.dim ∘ B.C.dualConj = B.C.dim := funext hdim
  rw [← B.degree, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand,
    Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map, hc,
    Multiset.sum_add, Multiset.sum_add, Nat.cast_add, Nat.cast_add, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add] at hd
  change ((∑ j, B.C.dim ((B.P x).block j) : ℕ) : ZMod 2) = 0 at hd
  simpa [GoodFamily.det, dimParity, ECR.Parameter.family, z] using hd

theorem InductionInput.central {A : Presentations R q} (H : InductionInput R q A)
    (hp : ∀ y, B.Presents y) :
    (B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0) ∧
    CentralMatches D q := by
  rcases H.shift with ⟨hn, hd⟩ | ⟨hb, ss, he⟩
  · refine ⟨det_of_dual_dim hd, ?_⟩
    intro s hs
    exact (hs fun j => (hn _ j.property).elim).elim
  exact centralExchange D q ss hp hb he

private theorem smaller_packet {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {C : Comparisons W}
    {G : Index (Quadratic W)} (below : (L.claims C).Below G) (y : Key K)
    (hy : y.G.Smaller G) (ht : y.G.Tempered y.ψ) :
    ((L.table K).packet y).MultiplicityFree ∧ (L.table K).TemperedMembers y := by
  obtain ⟨H, rfl, φ⟩ := y
  exact ((below H hy).2.1 φ ht).2

end InducedLabels

open InducedLabels

set_option maxHeartbeats 1200000 in
theorem inducedStage : InducedStageStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ L C G φ below ht q A H hs
  have hp := L.presents G.extension (G.key φ)
  have ht' : q.residual.G.Tempered q.residual.ψ := by
    apply (L.presents _ _).2.mpr
    intro b hb
    apply hp.2.mp ht
    rw [q.blocks]
    simp [hb]
  obtain ⟨hm, hr⟩ := smaller_packet below q.residual (q.proper H.proper).smaller ht'
  obtain ⟨hd, hc⟩ := H.central (L.presents _)
  obtain ⟨hpair, hfree, hreal, h₂, halt⟩ :=
    singlePair _ q A hp ht H.proper H.single hm H.disjoint H.assigned hd hc hs
  exact ⟨⟨⟨hpair, H.principal.ecr1 hp ht (A.split q), h₂⟩, halt⟩, hfree,
    H.tempered.members hp ht hr (A.split q), hreal⟩

end Langlands.Endoscopy.Tempered
