import Langlands.Endoscopy.Classification.LocalSystem
import Langlands.Endoscopy.Classification.StandardDescentProof
import Mathlib.Data.List.OfFn

/-! # Parabolic packets with arbitrary GL blocks -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet
open scoped Classical

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- A proper Levi presentation of the bounded parameter. Only the blocks of
    good type contribute new places in the full component presentation. -/
structure ProperInduction (x : Key K) where
  residual : Key K
  same : x.G.SameFamily residual.G
  t : ℕ
  positive : 0 < t
  gl : Fin t → B.C.Block
  balance : x.G.degree = residual.G.degree + 2 * (List.ofFn (fun j => B.C.dim (gl j))).sum
  boundary : residual.G = Index.splitEven 0 → B.C.dim (gl ⟨0,positive⟩) ≠ 1
  blocks : (B.P x).blocks = (B.P residual).blocks + Finset.univ.val.map gl +
    Finset.univ.val.map (B.C.dualConj ∘ gl)
  places : (B.P residual).I ⊕ ({j // B.C.goodType (B.P x).group (gl j)} × Bool) ≃ (B.P x).I
  keeps : ∀ k, (B.P x).block (places (.inl k)) = (B.P residual).block k
  inserts : ∀ j b, (B.P x).block (places (.inr (j,b))) = gl j.val

variable {B} {x : Key K}

/-- Forget the self-duality condition when the parabolic is proper. -/
def Presentation.proper (p : B.Presentation x) (ht : 0 < p.t) : B.ProperInduction x where
  residual := p.residual
  same := p.same
  t := p.t
  positive := ht
  gl := p.gl
  balance := p.balance
  boundary e := p.boundary e ht
  blocks := p.blocks
  places := p.places
  keeps := p.keeps
  inserts := p.inserts

namespace ProperInduction
variable (p : B.ProperInduction x)

private lemma first_dim {n : ℕ} (h : 0 < n) (f : Fin n → ℕ) :
    (List.ofFn f).head? = some (f ⟨0,h⟩) := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ h).elim
  | succ n => rw [List.ofFn_succ]; rfl

/-- Numerical Levi with the same residual group and blocks in the same order. -/
def levi : x.G.ProperLevi where
  residual := p.residual.G
  same := p.same
  blocks := List.ofFn fun j => B.C.dim (p.gl j)
  nonempty h := by
    have e := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at e
    exact p.positive.ne' e
  positive := List.forall_mem_ofFn_iff.mpr fun j =>
    Nat.mul_pos (B.C.lPos (p.gl j)) (B.C.arthurPos (p.gl j))
  balance := p.balance
  boundary e := by
    rw [first_dim p.positive]
    exact fun h => p.boundary e (Option.some.inj h)

theorem smaller : p.residual.G.Smaller x.G := (standardDescent _).2 x.G p.levi |>.1

theorem gl_smaller (j : Fin p.t) : B.C.dim (p.gl j) < x.G.degree := by
  apply ((standardDescent _).2 x.G p.levi).2
  exact List.mem_ofFn.mpr ⟨j, rfl⟩

theorem residual_relations {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {C : Comparisons W}
    (below : (L.claims C).Below x.G) : L.Relations p.residual.G p.residual.ψ := by
  obtain ⟨_, _, _, _, _, _, _, allH, _⟩ := below p.residual.G p.smaller
  exact allH p.residual.ψ

abbrev keep : (B.P p.residual).I ↪ (B.P x).I :=
  Function.Embedding.inl.trans p.places.toEmbedding

abbrev Class := (B.packet p.residual).Support
abbrev Counts := InductionData.{_,_,_,_,_,_,o} (B.packet p.residual) (B.packet x)

variable (L : B.GeneralLinear)

abbrev Levi := (∀ j, (L.group (B.C.dim (p.gl j))).X) × (B.group p.residual).X

abbrev inducing (c : p.Class) :=
  Langlands.Induction.BinaryTensor.external
    (FiniteTensor.external fun j =>
      ((L.group (B.C.dim (p.gl j))).model (L.rep (p.gl j))).representation)
    ((B.group p.residual).model c.val).representation

variable (P : ParabolicModel (B.group x).X (p.Levi L))

abbrev ind (c : p.Class) := P.ind (p.inducing L c)

/-- A joint decomposition into irreducible summands with component characters.
The character can depend on the particular residual occurrence. -/
structure Decomposition where
  summand : B.S.Irr (B.P p.residual).group → Type o
  [finite : ∀ c, Fintype (summand c)]
  label : ∀ c, summand c → B.S.Irr (B.P x).group
  splitting : ∀ c : p.Class, Summands (p.ind L P c) (fun b : summand c.val =>
    ((B.group x).model (label c.val b)).representation)
  character : ∀ j : (B.packet p.residual).Occ,
    summand ((B.packet p.residual).label j) → AddChar (B.P x).family.Full ℂ
  restricts : ∀ j b s, character j b ((B.P x).family.centralRelations.mkQ
    (BlockProjection.pad p.keep s)) = B.sign p.residual j s

attribute [instance] Decomposition.finite

/-- Witness condition for the full packet on the fixed table. -/
def Realizes (N : p.Counts) : Prop :=
  Nonempty (∀ c : p.Class, Summands (p.ind L P c) (fun b : N.Summand c.val =>
    ((B.group x).model (N.label c.val b)).representation)) ∧
  ∀ (j : N.Occ) s, B.sign x (N.matchOcc j) (BlockProjection.pad p.keep s) =
    B.sign p.residual j.1 s

namespace Decomposition
variable {p L P} (d : p.Decomposition L P)

/-- One copy of the summand list for every residual occurrence. -/
def packet : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x) where
  Occ := Σ j : (B.packet p.residual).Occ, d.summand ((B.packet p.residual).label j)
  label j := d.label _ j.2
  pairing j := d.character j.1 j.2

def Assigned : Prop := d.packet.Matches (B.packet x) (Equiv.refl _) (AddEquiv.refl _)

end Decomposition

/-- The marked decomposition gives the table witness exactly up to
renumbering preserving both labels and component characters. -/
theorem realizes_iff : (∃ N, p.Realizes L P N) ↔ ∃ d : p.Decomposition L P, d.Assigned := by
  constructor
  · rintro ⟨N, ⟨split⟩, hs⟩
    let d : p.Decomposition L P :=
      { summand := N.Summand
        label := N.label
        splitting := split
        character := fun j b => (B.packet x).pairing (N.matchOcc ⟨j,b⟩)
        restricts := fun j b => hs ⟨j,b⟩ }
    exact ⟨d, N.matchOcc, N.preserves, fun _ _ => rfl⟩
  · rintro ⟨d, e, hl, hc⟩
    let N : p.Counts :=
      { Summand := d.summand
        label := d.label
        matchOcc := e
        preserves := hl }
    refine ⟨N, ⟨d.splitting⟩, ?_⟩
    intro j s
    exact (hc j _).trans (d.restricts j.1 j.2 s)

end ProperInduction

namespace Transfers.Operators
variable {D : Transfers.{u,v,w,i,g,r,o,a} B} {R : D.Operators}

/-- In the self-dual range, compatibility supplies precisely this decomposition. -/
theorem proper_decomposition (h : R.Compatible x) (p : B.Presentation x) (ht : 0 < p.t) :
    ∃ d : (p.proper ht).Decomposition R.linear (R.model p), d.Assigned :=
  ((p.proper ht).realizes_iff R.linear (R.model p)).mp (h p)

end Transfers.Operators
end Langlands.Endoscopy.Classification.PacketTable
