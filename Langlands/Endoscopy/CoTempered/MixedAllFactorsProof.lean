import Langlands.Endoscopy.CoTempered.MixedAllFactors

/-! # Assembly of the signed comparison from both factors -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR PacketTable MixedComparisonKeys
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Parameter Parameter.LocalKind
open Langlands.Weil.Local
open scoped Classical
universe u v w i g r o a l b d

namespace MixedAllFactors

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {J : B.Duality} {p : ℕ} [Fact p.Prime] {Q : PadicField.{b} p} {H : Q.TopologicalData}

/-- The representation on a zero-dimensional space is unique. -/
private theorem zero_class {V : Type u} [Group V] [TopologicalSpace V] {n : ℕ} (hn : n = 0)
    (c c' : AClass nonarchimedean V n) : c = c' := by
  subst n
  induction c using Quotient.inductionOn with
  | _ ρ =>
    induction c' using Quotient.inductionOn with
    | _ τ =>
      have hh : ρ = τ := by
        apply Subtype.ext
        apply MonoidHom.ext
        intro z
        apply Units.ext
        ext j
        exact Fin.elim0 j
      rw [hh]

private theorem zero_key {a b : Key K} (hz : a.G.degree = 0) (hg : a.G = b.G) : a = b := by
  obtain ⟨G,e,ψ⟩ := a
  obtain ⟨G',e',ψ'⟩ := b
  change G = G' at hg
  subst G'
  have h : ψ = ψ' := Subtype.ext (zero_class hz _ _)
  subst ψ'
  rfl

/-- On the common key the signed transform for the identity duality is the
normalized character itself. -/
private theorem identity_value (J : B.Duality) (a b : Key K) (h : a = b)
    {P Q : ECR.Parameter.{u,v,w,i} B.C} (ea : B.P a = P) (eb : B.P b = Q)
    (dual : B.S.Irr P.group ≃ B.S.Irr Q.group) (hd : ∀ π, HEq (dual π) (J.dual _ π))
    (hid : ∀ π, J.dual (B.P a).group π = π ∧ J.sign _ π = 1)
    (t : B.S.ConnectedTest Q.group) :
    MixedPairing.transformed (S := B.S) (P := P) (Q := Q)
      (ea ▸ B.packet a) dual (J.sign _) t =
      1 * B.S.connectedValue Q (eb ▸ B.packet b) t := by
  subst b P Q
  have he : ∀ π, dual π = π := fun π => (eq_of_heq (hd π)).trans (hid π).1
  have hs : ∀ π, J.sign (B.P a).group π = 1 := fun π => (hid π).2
  simp only [MixedPairing.transformed, Spectrum.weightedValue, MixedPairing.image,
    Spectrum.connectedValue, Spectrum.distribution, he, hs,
    one_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Spectrum.realize_single, one_mul]

/-- A factor with the required duality, sign and scalar. -/
def Realized (J : B.Duality) {y x : Key K} {L M : Multiset B.C.Block}
    (s : B.Side y L) (t : B.Side x M) (β : ℂ) : Prop :=
  ∃ F : MixedPairing.Factor (S := B.S) (P := s.factor.param) (Q := t.factor.param)
      (s.eq ▸ B.packet s.key) (t.eq ▸ B.packet t.key),
    t.factor.param.group = s.factor.param.group ∧
    (∀ π, HEq (F.dual π) (J.dual _ π)) ∧ F.sign = J.sign _ ∧ F.beta = β

/-- Realize one of the original local inputs, including the identity at degree zero. -/
theorem realize (hF : MixedFactorComparisonStatement.{u,v,w,i,g,r,o,a})
    (hT : TransportMatchingStatement.{u,v,w,i,g,r,o,a,b,d})
    (onto : ∀ G, Function.Surjective (J.dual G))
    {y x : Key K} {L M : Multiset B.C.Block} (s : B.Side y L) (t : B.Side x M)
    (sq : ∀ π, J.sign s.factor.param.group π ^ 2 = 1)
    (hv : VirtualAt J s.key) {β : ℂ}
    (h : Input.{u,v,w,i,g,r,o,a,b,d} D J H s.key t.key β) : Realized J s t β := by
  rcases h with ⟨hz, hg, rfl, hid⟩ | ⟨hsq, h1, h2, hm, X, hA⟩
  · have he := zero_key hz hg
    have hG : t.factor.param.group = s.factor.param.group := by rw [← t.eq, ← s.eq, he]
    let e := irrEquiv J onto hG.symm
    have hd := irrEquiv_heq J onto hG.symm
    exact ⟨⟨e, J.sign _, sq, 1, one_pow _, identity_value J _ _ he s.eq t.eq e hd hid⟩,
      hG, hd, rfl, rfl⟩
  · have hG : t.factor.param.group = s.factor.param.group := by
      rw [← t.eq, ← s.eq, X.hg]
    let e := irrEquiv J onto hG.symm
    have hd := irrEquiv_heq J onto hG.symm
    refine ⟨⟨e, J.sign _, sq, β, hsq, ?_⟩, hG, hd, rfl, rfl⟩
    exact hF D J s t hG e β X.twisted hd h1 h2 hA (fun _ => hm _)
      (fun f u hu => KeyChange.key hT X f _ _
        ((atKey_heq _ rfl _).trans ((cast_heq _ _).trans (atKey_heq _ rfl u).symm)) hu) hv

set_option maxHeartbeats 1000000 in
/-- Assemble realized factors with prescribed scalars. This part of the
comparison is independent of how the principal tests were obtained. -/
theorem assemble (hC : MixedComparisonStatement.{u,v,w,i,g,r,o,a})
    {y x : Key K} {move : A (B.P y).I ≃+ A (B.P x).I} {β γ : A (B.P y).I → ℂ}
    (A : Conditions D J y x move)
    (pos : ∀ s, Realized J (D.choice y s).pos (D.choice x (move s)).pos (β s))
    (neg : ∀ s, Realized J (D.choice y s).neg (D.choice x (move s)).neg (γ s)) :
    ∃ T : MixedPairing.Comparison D y x, T.move = move ∧
      (∀ π, HEq (T.dual π) (J.dual _ π)) ∧ T.sign = J.sign _ ∧
      (∀ s, (T.pos s).beta = β s) ∧ (∀ s, (T.neg s).beta = γ s) := by
  let P := fun s => (pos s).choose
  let N := fun s => (neg s).choose
  have hP := fun s => (pos s).choose_spec
  have hN := fun s => (neg s).choose_spec
  have hd := irrEquiv_heq J A.onto A.hG.symm
  obtain ⟨htc,hcomm⟩ := hC D J y x A.hG move (irrEquiv J A.onto A.hG.symm) hd A.evenO P N
    (fun s => (hP s).1) (fun s => (hN s).1)
    (fun s => (hP s).2.1) (fun s => (hP s).2.2.1)
    (fun s => (hN s).2.1) (fun s => (hN s).2.2.1)
    A.decompose A.transport A.endoscopic A.ecr2 A.virtual A.pos A.neg
  exact ⟨MixedComparison.comparison A.hG move A.det (irrEquiv J A.onto A.hG.symm) (J.sign _)
    A.square (fun h => (htc h).some) P N hcomm, rfl, hd, rfl,
    fun s => (hP s).2.2.2, fun s => (hN s).2.2.2⟩

end MixedAllFactors
open MixedAllFactors

set_option maxHeartbeats 1000000 in
/-- Assemble all signed factors, keeping both scalars at every label. -/
theorem mixedAllFactors : MixedAllFactorsStatement.{u,v,w,i,g,r,o,a,l,b,d} := by
  intro hC hF hT W _ _ K B D J p _ Q H R y x move β γ A hp hn
  have pos := fun s => realize hF hT A.onto (D.choice y s).pos (D.choice x (move s)).pos
    (A.posSquare s) (A.pos s) (hp s)
  have neg : ∀ s, Realized J (D.choice y s).neg (D.choice x (move s)).neg (γ s) := by
    intro s
    rcases hn s with h | ⟨N, hN⟩
    · exact realize hF hT A.onto _ _ (A.negSquare s) (A.neg s) h
    · have hd := MixedComparisonAssembly.negative_dual_sign N
      exact ⟨N.factor, MixedComparisonAssembly.negative_group N, hd.1, hd.2, hN⟩
  exact assemble hC A pos neg

end Langlands.Endoscopy.CoTempered
