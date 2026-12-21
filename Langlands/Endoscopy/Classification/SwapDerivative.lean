import Langlands.Endoscopy.Classification.LocalAubertBranching
import Langlands.Endoscopy.Classification.LocalAubertTransfer
import Langlands.Endoscopy.ECR.AllowedDerivative

/-! # The tempered top derivative in the coordinates of a swapped parameter -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet ECR ECR.DerivativeRank
open scoped Classical
universe u v w i g r o l t m
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

namespace Swap
variable (d : B.Swap x) (c : B.Swap y)

/-- The labels of the old packet live on the same group as the original ones. -/
def originalLabel : B.S.Irr (B.P x).group ≃ B.S.Irr (B.P d.original).group :=
  Equiv.cast (congrArg B.S.Irr d.packetGroup_eq.symm)

theorem originalLabel_old (j : d.old.Occ) :
    d.originalLabel (d.old.label j) = (B.packet d.original).label j := by
  have aux {G H : B.C.G} (h : G = H) (π : B.S.Irr G) :
      Equiv.cast (congrArg B.S.Irr h.symm) (h ▸ π : B.S.Irr H) = π := by
    subst H
    rfl
  exact aux d.packetGroup_eq ((B.packet d.original).label j)

theorem pairing_injective (h : Function.Injective (B.packet d.original).pairing) :
    Function.Injective d.old.pairing := by
  intro j k hjk
  apply h
  ext z
  obtain ⟨s, rfl⟩ := d.quotient.surjective z
  exact congrArg (fun χ => χ s) hjk

theorem pairing_bijective (h : Function.Bijective (B.packet d.original).pairing) :
    Function.Bijective d.old.pairing := by
  refine ⟨d.pairing_injective h.1, ?_⟩
  intro χ
  obtain ⟨j, hj⟩ := h.2 (χ.compAddMonoidHom d.quotient.symm.toAddMonoidHom)
  refine ⟨j, ?_⟩
  ext z
  change (B.packet d.original).pairing j (d.quotient z) = χ z
  rw [hj]
  exact congrArg χ (d.quotient.symm_apply_apply z)

theorem old_simple (h : (B.packet d.original).MultiplicityFree) : d.old.MultiplicityFree := by
  intro j k hjk
  apply h
  rw [← d.originalLabel_old j, ← d.originalLabel_old k, hjk]

/-- Identification of the good occurrences, including the action of the
component comparison on each occurrence generator. -/
structure Blocks where
  index : (B.P x).I ≃ (B.P d.original).I
  iso : ∀ i j, (B.P x).family.iso.r i j ↔ (B.P d.original).family.iso.r (index i) (index j)
  dim : ∀ i, (B.P x).family.dim i = (B.P d.original).family.dim (index i)
  gen : ∀ i, d.quotient ((B.P x).family.gen i) = (B.P d.original).family.gen (index i)

namespace Blocks
variable {d c} (D : d.Blocks) (C : c.Blocks) {T : Type t} {b : T × ℕ}
    (R : JordanShortening (B.P d.original).family (B.P c.original).family b)

def inclusion : (B.P y).I ↪ (B.P x).I :=
  (C.index.toEmbedding.trans R.f).trans D.index.symm.toEmbedding

theorem index_inclusion (j : (B.P y).I) :
    D.index (D.inclusion C R j) = R.f (C.index j) := D.index.apply_symm_apply _

theorem mem_range (j : (B.P x).I) :
    j ∈ Set.range (D.inclusion C R) ↔ D.index j ∈ Set.range R.f := by
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨_, (D.index_inclusion C R k).symm⟩
  · rintro ⟨k, hk⟩
    refine ⟨C.index.symm k, D.index.injective ?_⟩
    rw [D.index_inclusion, C.index.apply_symm_apply, hk]

/-- Pull the shortening back through both occurrence bijections. -/
def row : JordanShortening (B.P x).family (B.P y).family b where
  length := R.length
  label i := R.label (D.index i)
  pos i := R.pos _
  dim := R.dim
  f := D.inclusion C R
  missing j := by rw [D.mem_range C R, R.missing]
  source i j := (D.iso i j).trans (R.source _ _)
  target i j := by rw [C.iso, R.target, D.index_inclusion, D.index_inclusion]
  before i := (D.dim i).trans (R.before _)
  after j := by rw [C.dim, R.after, D.index_inclusion]

theorem square_gen (j : (B.P x).I) :
    c.quotient ((D.row C R).respects.quotient ((B.P x).family.gen j)) =
      R.respects.quotient (d.quotient ((B.P x).family.gen j)) := by
  by_cases h : j ∈ Set.range (D.row C R).f
  · obtain ⟨k, rfl⟩ := h
    rw [(D.row C R).respects.quotient_gen, C.gen, D.gen]
    change _ = R.respects.quotient ((B.P d.original).family.gen (D.index (D.inclusion C R k)))
    rw [D.index_inclusion, R.respects.quotient_gen]
  · rw [(D.row C R).respects.quotient_missing h, map_zero, D.gen,
      R.respects.quotient_missing (mt (D.mem_range C R j).mpr h)]

theorem square (z : (B.P x).family.Full) :
    c.quotient ((D.row C R).respects.quotient z) = R.respects.quotient (d.quotient z) := by
  obtain ⟨a, rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective z
  have ha : a = ∑ j, a j • e j := by funext j; simp [Finset.sum_apply, e]
  rw [ha]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases h01 (a j) with h | h
  · simp [h]
  · rw [h, one_smul]
    exact D.square_gen C R j

variable {U : Type m} {F : Module.End ℕ (U →₀ ℕ)} {n : ℕ}
    {s : B.S.Irr (B.P d.original).group ↪ U} {t : B.S.Irr (B.P c.original).group ↪ U}

theorem top (H : TopPacketDerivative R (B.packet d.original) (B.packet c.original) F n s t) :
    TopPacketDerivative (D.row C R) d.old c.old F n (d.originalLabel.toEmbedding.trans s)
      (c.originalLabel.toEmbedding.trans t) := by
  refine ⟨d.pairing_injective H.source, c.pairing_bijective H.target,
    c.old_simple H.simple, ?_⟩
  intro z
  ext π
  have hw := congrArg (fun v => v (c.originalLabel π)) (H.weighted (d.quotient z))
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply] at hw ⊢
  refine Eq.trans ?_ (hw.trans ?_)
  · apply Finset.sum_congr rfl
    intro j _
    rw [coeff_apply, coeff_apply]
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, d.originalLabel_old]
    rfl
  · apply Finset.sum_congr rfl
    intro j _
    change (B.packet c.original).pairing j (R.respects.quotient (d.quotient z)) •
        Finsupp.single ((B.packet c.original).label j) (1 : ℂ) (c.originalLabel π) =
      (B.packet c.original).pairing j (c.quotient ((D.row C R).respects.quotient z)) •
        Finsupp.single (c.old.label j) (1 : ℂ) π
    rw [D.square, ← c.originalLabel_old j]
    simp only [Finsupp.single_apply,
      c.originalLabel.injective.eq_iff]

end Blocks

variable {U : Type m} {F : Module.End ℕ (U →₀ ℕ)} {n : ℕ}
    {s : B.S.Irr (B.P d.original).group ↪ U} {t : B.S.Irr (B.P c.original).group ↪ U}

theorem rank (h : DerivativeRank F n s t) : DerivativeRank F n
    (d.originalLabel.toEmbedding.trans s) (c.originalLabel.toEmbedding.trans t) where
  supported π a ha := by
    obtain ⟨σ, hσ⟩ := h.supported (d.originalLabel π) a ha
    refine ⟨c.originalLabel.symm σ, ?_⟩
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Equiv.apply_symm_apply] using hσ
  integral π := h.integral (d.originalLabel π)

end Swap

namespace AubertFamily.Entry.Change
variable {N : ℕ} {A : B.AubertFamily.{u,v,w,i,g,r,o,l} N} {e : A.Entry} {Z : A.Bases}
    {keep : Finset (B.P e.key).I} {a : (B.P e.key).I → ℕ}
    (C : e.Change Z keep a) (rnk : ∀ G, B.S.Irr G → ℕ)

/-- The tempered derivative supplies the nonterminal derivative branch on a
swapped entry, for either a shortening or the deletion of a length-two block. -/
def derivativeOfSwap (j : (B.P e.key).I)
    (allowed : CanShorten e.length (e.base Z) e.value j)
    (D : e.row.swap.Blocks) (E : (A.source C.key C.bound C.co).swap.Blocks)
    (R : JordanShortening (B.P e.row.swap.original).family
      (B.P (A.source C.key C.bound C.co).swap.original).family (e.base Z j, e.length j))
    (labels : ∀ i, R.label (D.index i) = (e.base Z i, e.length i))
    (agree : D.inclusion E R = C.f)
    {U : Type m} {F : Module.End ℕ (U →₀ ℕ)}
    {s : B.S.Irr (B.P e.row.swap.original).group ↪ U}
    {t : B.S.Irr (B.P (A.source C.key C.bound C.co).swap.original).group ↪ U}
    (top : TopPacketDerivative R (B.packet e.row.swap.original)
      (B.packet (A.source C.key C.bound C.co).swap.original) F 1 s t)
    (support : DerivativeRank F 1 s t)
    (drop : ∀ π σ, 0 < F (Finsupp.single (s π) 1) (t σ) →
      rnk (B.P e.row.swap.original).group π =
        1 + rnk (B.P (A.source C.key C.bound C.co).swap.original).group σ) :
    C.Derivative.{u,v,w,i,g,r,o,l,l,m} rnk where
  W₀ := A.R.Class
  b := (e.base Z j, e.length j)
  row := D.row E R
  agree := agree
  V := U
  F := F
  s := e.row.swap.originalLabel.toEmbedding.trans s
  t := (A.source C.key C.bound C.co).swap.originalLabel.toEmbedding.trans t
  top := D.top E R top
  support := Swap.rank _ _ support
  nonzero := by
    have nonzero := ((D.top E R top).power_nonzero_iff
      labels (labels j) (Swap.rank _ _ support) e.index).mpr allowed
    simpa only [pow_one] using nonzero
  drop := by
    have aux {G H : B.C.G} (h : G = H) (π : B.S.Irr H) :
        rnk H π = rnk G (Equiv.cast (congrArg B.S.Irr h.symm) π) := by
      subst H
      rfl
    intro π σ h
    rw [aux e.row.swap.packetGroup_eq, aux (A.source C.key C.bound C.co).swap.packetGroup_eq]
    exact drop _ _ h

end AubertFamily.Entry.Change
end Langlands.Endoscopy.Classification.PacketTable
