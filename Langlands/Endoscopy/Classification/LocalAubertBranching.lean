import Langlands.Endoscopy.Classification.LocalAubertDerivative
import Langlands.Endoscopy.ECR.TopPacketDerivative
import Langlands.Endoscopy.Packet.ComponentInclusion

/-! # Supported character identities on the tempered entries of an Aubert family -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.AubertFamily
open Packet Packet.BlockProjection Packet.JordanOrder ECR ECR.DerivativeRank
open scoped Classical
universe u v w i g r o l t m
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ}
  {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n} {A : U.Bases}

namespace Entry.Change
variable {e : U.Entry} {keep : Finset (B.P e.key).I} {a : (B.P e.key).I → ℕ}
  (C : e.Change A keep a) (rank : ∀ G, B.S.Irr G → ℕ)

/-- A supported induction identity on the transported packets. The rank
change is required only on constituents of the indicated induction. -/
structure Induction (d : ℕ) where
  same : ∀ j, (B.P C.key).block j = (B.P e.key).block (C.f j)
  I : B.S.Irr (B.P C.key).group → B.S.Irr (B.P e.key).group →₀ ℂ
  supported : B.S.SupportedIdentity C.old e.row.swap.old (pad C.f) I
  twist : B.C.kind (B.P e.key).group = .evenO → B.S.TwistComparison C.old e.row.swap.old I
  drop : ∀ π σ, 0 < (I σ π).re →
    rank (B.P e.key).group π = d + rank (B.P C.key).group σ

variable {C rank}

theorem Induction.induces {d : ℕ} (H : C.Induction rank d) (hi : B.Independent e.key)
    (shape : keep = Finset.univ ∨ ∃ j k, j ≠ k ∧ (B.P e.key).block j = (B.P e.key).block k ∧
      keep = (Finset.univ.erase j).erase k) :
    C.Induces (fun z => z.supportRank rank) d := by
  have hIso : ∀ j k, (B.P e.key).family.iso.r (C.f j) (C.f k) ↔
      (B.P C.key).family.iso.r j k := by
    intro j k
    change (B.P e.key).block (C.f j) = (B.P e.key).block (C.f k) ↔
      (B.P C.key).block j = (B.P C.key).block k
    rw [H.same, H.same]
  have h : BlockInclusion C.f (B.P e.key).family (B.P C.key).family := by
    rcases shape with h | ⟨j,k,hne,he,h⟩
    · exact BlockInclusion.of_full hIso (C.covers.trans h)
    · exact BlockInclusion.of_pair hIso (C.covers.trans h) hne he
  have hd : ∀ j, (B.P e.key).family.dim (C.f j) = (B.P C.key).family.dim j :=
    fun j => congrArg B.C.dim (H.same j).symm
  exact ⟨h.inclusion.toAddMonoidHom, H.I, h.inclusion_gen,
    H.supported.branching H.twist (BlockInclusion.det_pad hd) hi _ h.inclusion_mkQ,
    fun _ hz => H.drop _ _ hz⟩

/-- At order one the divided derivative reads off the actual natural
multiplicity, with no factorial left over. -/
theorem coeff_one {V I J : Type*} (F : Module.End ℕ (V →₀ ℕ)) (s : I ↪ V) (t : J ↪ V)
    (π : I) (σ : J) : (coeff F 1 s t π σ).re = F (Finsupp.single (s π) 1) (t σ) := by
  simp [coeff_apply]

/-- A single derivative on the two actual tempered packets. The shortening
and the parameter change must use the same occurrence embedding. -/
structure Derivative (C : e.Change A keep a) (rank : ∀ G, B.S.Irr G → ℕ) where
  W₀ : Type t
  b : W₀ × ℕ
  row : JordanShortening (B.P e.key).family (B.P C.key).family b
  agree : row.f = C.f
  V : Type m
  F : Module.End ℕ (V →₀ ℕ)
  s : B.S.Irr (B.P e.key).group ↪ V
  t : B.S.Irr (B.P C.key).group ↪ V
  top : TopPacketDerivative row e.row.swap.old C.old F 1 s t
  support : DerivativeRank F 1 s t
  nonzero : F (Finsupp.single (s (e.row.swap.old.label e.index)) 1) ≠ 0
  drop : ∀ π σ, 0 < F (Finsupp.single (s π) 1) (t σ) →
    rank (B.P e.key).group π = 1 + rank (B.P C.key).group σ

theorem Derivative.differentiates (H : C.Derivative rank) :
    C.Differentiates (fun z => z.supportRank rank) 1 := by
  refine ⟨H.row.respects.quotient.toAddMonoidHom, coeff H.F 1 H.s H.t, ?_,
    H.top.weighted, ?_, ?_, ?_⟩
  · intro j
    rw [← H.agree]
    exact H.row.respects.quotient_gen j
  · intro i σ
    rw [coeff_one]
    exact Nat.cast_nonneg _
  · obtain ⟨v,hv⟩ := Finsupp.ne_iff.mp H.nonzero
    have hv' : H.F (Finsupp.single (H.s (e.row.swap.old.label e.index)) 1) v ≠ 0 := hv
    obtain ⟨σ,rfl⟩ := H.support.supported _ v (by simpa only [pow_one] using hv')
    refine ⟨σ,?_⟩
    rw [coeff_one]
    exact_mod_cast Nat.pos_of_ne_zero hv'
  · intro z hz
    rw [coeff_one] at hz
    exact H.drop _ _ (by exact_mod_cast hz)

end Entry.Change

/-- Inputs to the four nonterminal reductions. The rank, ambient labels,
and smaller labels are common to the induction and derivative formulas. -/
structure Branches (A : U.Bases) (rank : ∀ G, B.S.Irr G → ℕ) where
  paired : ∀ e : U.Entry, (B.P e.key).bad ≠ 0 →
    Σ C : e.Change A Finset.univ e.length, C.Induction rank (e.data A).paired
  repeated : ∀ e : U.Entry, (B.P e.key).bad = 0 → ∀ j k, j ≠ k →
    (B.P e.key).block j = (B.P e.key).block k →
    Σ C : e.Change A ((Finset.univ.erase j).erase k) e.length, C.Induction rank (e.length j)
  shorten : ∀ e : U.Entry, e.Discrete A → ∀ j, CanLower e.length (e.base A) e.value j →
    Σ C : e.Change A Finset.univ (e.lower j), C.Derivative.{u,v,w,i,g,r,o,l,t,m} rank
  remove : ∀ e : U.Entry, e.Discrete A → ∀ j, e.length j = 2 → e.value j = 1 →
    Σ C : e.Change A (Finset.univ.erase j) e.length, C.Derivative.{u,v,w,i,g,r,o,l,t,m} rank

def Branches.derivatives {rank : ∀ G, B.S.Irr G → ℕ} (H : Branches A rank)
    (hi : ∀ x, B.Independent x)
    (sign : ∀ e : U.Entry, e.sign = (-1 : ℂ) ^ e.supportRank rank)
    (parity : ∀ (e : U.Entry) j k, e.base A j = e.base A k → (Even (e.length j) ↔ Even (e.length k)))
    (identify : ∀ (e : U.Entry) j k, e.base A j = e.base A k → e.length j = e.length k →
      (B.P e.key).block j = (B.P e.key).block k)
    (positive : ∀ e : U.Entry, (B.P e.key).bad ≠ 0 → 0 < (e.data A).paired)
    (terminal : ∀ e : U.Entry, e.Discrete A → Reduced e.length (e.base A) e.value →
      e.supportRank rank = 0) : Derivatives A where
  rank := rank
  sign := sign
  parity := parity
  identify := identify
  positive := positive
  terminal := terminal
  paired e h := by
    obtain ⟨C,J⟩ := H.paired e h
    exact ⟨C, J.induces (hi _) (.inl rfl)⟩
  repeated e h j k hne he := by
    obtain ⟨C,J⟩ := H.repeated e h j k hne he
    exact ⟨C, J.induces (hi _) (.inr ⟨j,k,hne,he,rfl⟩)⟩
  shorten e h j hj := by
    obtain ⟨C,J⟩ := H.shorten e h j hj
    exact ⟨C,J.differentiates⟩
  remove e h j hj hv := by
    obtain ⟨C,J⟩ := H.remove e h j hj hv
    exact ⟨C,J.differentiates⟩

end Langlands.Endoscopy.Classification.PacketTable.AubertFamily
