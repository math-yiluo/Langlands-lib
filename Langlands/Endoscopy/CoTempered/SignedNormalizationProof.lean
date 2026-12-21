import Langlands.Endoscopy.CoTempered.SignedNormalization
import Langlands.Endoscopy.Classification.LeviSignedTraceProof
import Langlands.Endoscopy.Classification.SwapDerivative

/-! # Signed normalization from the residual packet and the Levi trace identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketCoordinates
universe u v w i g r o a l

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {x : Key K}

private theorem signedOfSimple (R : D.Operators) (p : B.Presentation x)
    (he : D.ECR2 p.residual) (hm : (B.packet p.residual).MultiplicityFree)
    (hs : SignedData R p) : Normalized R p ∧ ResidualScalars R p := by
  obtain ⟨laws, U, F, lifts, inv, prod⟩ := hs
  have act (k : (B.packet p.residual).Occ) :=
    PacketTable.Transfers.Operators.leviSignedTrace R p U F lifts inv he prod _ k rfl
      (fun _ hj => congrArg _ (hm (congrArg Subtype.val hj)))
  constructor
  · rintro ⟨_, k, rfl⟩
    exact ⟨(laws _).1, (laws _).2, (act k).2.2.2⟩
  · intro k b v
    exact ((act k).1 1 b).one_apply v

private theorem residualRange {G : Index (Quadratic W)} (p : B.Presentation x)
    (hx : InRange G x) (hc : p.residual.G.CoTempered p.residual.ψ) : InRange G p.residual := by
  by_cases ht : p.t = 0
  · rwa [p.empty ht]
  refine ⟨Or.inr ?_, hc⟩
  have hsum : 0 < (List.ofFn (fun j => B.C.dim (p.gl j))).sum := by
    apply List.sum_pos
    · intro n hn
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hn
      exact Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
    · intro h
      exact ht (by simpa using congrArg List.length h)
  have hlt : p.residual.G.degree < x.G.degree := by rw [p.balance]; omega
  exact hx.1.elim (fun h => h ▸ hlt) (lt_trans hlt)

variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

private theorem temperedSimple (ht : L.TemperedInput G)
    (y : Key K) (hy : y.G.degree ≤ G.degree) (t : y.G.Tempered y.ψ) :
    (L.transfer K).ECR2 y ∧ ((L.table K).packet y).MultiplicityFree := by
  obtain ⟨H, eq, ψ⟩ := y
  subst K
  have h := ht H hy ψ t
  exact ⟨h.1.2.2, fun _ _ e => h.2.2.1.1 (Subtype.ext e)⟩

private theorem inRangeECR (hp : L.PacketInput G)
    (he : ∀ ψ, G.CoTempered ψ → (L.transfer G.extension).ECR2 (G.key ψ))
    (y : Key K) (hy : InRange G y) : (L.transfer K).ECR2 y := by
  obtain ⟨H, eq, ψ⟩ := y
  subst K
  rcases hy.1 with eq | lt
  · change H = G at eq
    subst H
    exact he ψ hy.2
  · exact (hp.2 H lt ψ).1.2.2

private theorem assignedSimple (ht : L.TemperedInput G)
    (U : PacketTable.AubertFamily.{u,v,w,i,g,r,o,l} (L.table K) G.degree)
    (ha : U.Assigned) (y : Key K) (hy : InRange G y) :
    ((L.table K).packet y).MultiplicityFree := by
  have le : y.G.degree ≤ G.degree :=
    hy.1.elim (fun he => le_of_eq (congrArg Index.degree he)) le_of_lt
  let X := U.source y le hy.2
  have old := X.swap.old_simple (temperedSimple L G ht X.swap.original le X.swap.tempered).2
  obtain ⟨e, he, _⟩ := ha y le hy.2
  intro b b' hb
  obtain ⟨j, rfl⟩ := e.surjective b
  obtain ⟨j', rfl⟩ := e.surjective b'
  rw [he, he] at hb
  exact congrArg e (old (U.J.injective _ (show U.J.dual _ (X.swap.old.label j) =
    U.J.dual _ (X.swap.old.label j') from hb)))

/-- Recover both packet action conditions for the co-tempered and tempered residual keys. -/
theorem signedNormalization : SignedNormalizationStatement := by
  intro W _ _ L G hp ht he K U ha x p
  constructor
  · intro hx hc
    have hy := residualRange p hx hc
    exact signedOfSimple (L.ops K) p (inRangeECR L G hp he _ hy)
      (assignedSimple L G ht U ha _ hy)
  · intro hy t
    obtain ⟨e, m⟩ := temperedSimple L G ht p.residual hy t
    exact signedOfSimple (L.ops K) p e m

end Langlands.Endoscopy.CoTempered
