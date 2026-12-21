import Langlands.Endoscopy.Classification.SwapAlignment
import Langlands.Endoscopy.Classification.OrderedLevi
import Langlands.Endoscopy.Generic.PrincipalAdjointProof

/-! # Ordered orbital matching under the Arthur interchange -/

noncomputable section
set_option autoImplicit false
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Tempered MeasureTheory HarmonicAnalysis ActionOrbital Packet
universe u v w i g r o a l z

section
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type z} [TopologicalSpace Y] [MulAction G Y]

/-- The terms are paired with equal weights, conjugate representatives and
compatible choices of Haar measures on the stabilizers. -/
def SameOrbitalRow (A B : OrbitRow μ Y) : Prop :=
  ∃ σ : Fin A.count ≃ Fin B.count, ∀ i,
    (A.term i).weight = (B.term (σ i)).weight ∧
    ∃ h : G, (A.term i).x = h⁻¹ • (B.term (σ i)).x ∧
      Generic.OrbitTransport (A.term i) (B.term (σ i)) (ContinuousMulEquiv.refl G) h

theorem SameOrbitalRow.value {A B : OrbitRow μ Y} (ht : SameOrbitalRow A B)
    (f : SchwartzBruhat Y) : A.value f = B.value f := by
  obtain ⟨σ, hσ⟩ := ht
  simp only [OrbitRow.value, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  obtain ⟨hw, h, hx, htr⟩ := hσ i
  let := (A.term i).space
  let := (A.term i).borel
  let := (B.term (σ i)).space
  let := (B.term (σ i)).borel
  obtain ⟨e, he, he'⟩ := htr.measure
  rw [hw]
  congr 1
  change (∫ q, orbitFunction G _ f q ∂(A.term i).ν) =
    ∫ q, orbitFunction G _ f q ∂(B.term (σ i)).ν
  rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h j =>
    rw [he']
    change f (j⁻¹ • (A.term i).x) = f ((h * j)⁻¹ • (B.term (σ i)).x)
    rw [hx, mul_inv_rev, mul_smul]

end

namespace LocalGroup
variable {L M A A' B B' : LocalGroup.{g}}

/-- Compare two rows in the common group after identifying the catalog entries. -/
def CompareRows (R : L.ConjugacyRow) (S : M.ConjugacyRow) : Prop :=
  letI := L.conjugation
  ∃ e : M = L, SameOrbitalRow R (cast (congrArg ConjugacyRow e) S)

theorem CompareRows.value {R : L.ConjugacyRow} {S : M.ConjugacyRow} (h : CompareRows R S)
    {f : SchwartzBruhat L.X} {g : SchwartzBruhat M.X} (hf : HEq f g) :
    L.orbital R f = M.orbital S g := by
  obtain ⟨e, ha⟩ := h
  subst M
  let _ := L.conjugation
  let _ : LocallyCompactSpace L.identity.toSubgroup := L.identity.isOpen.locallyCompactSpace
  rw [eq_of_heq hf]
  exact SameOrbitalRow.value (A := R) (B := S) ha g

namespace OrderedOrbits
variable (O : OrderedOrbits L A B) (T : OrderedOrbits M A' B')

/-- Every required equation is represented by a simultaneous comparison on
all three groups. The same regular index is used on both ordered factors. -/
def Covers : Prop :=
  ∀ δ, ∃ γ, CompareRows (O.source γ) (T.source δ) ∧
    CompareRows (O.pos γ) (T.pos δ) ∧ CompareRows (O.neg γ) (T.neg δ)

variable {O T}
theorem Covers.matches (h : O.Covers T) {f : SchwartzBruhat L.X} {g : SchwartzBruhat M.X}
    {p : SchwartzBruhat A.X} {p' : SchwartzBruhat A'.X}
    {q : SchwartzBruhat B.X} {q' : SchwartzBruhat B'.X}
    (hf : HEq f g) (hp : HEq p p') (hq : HEq q q')
    (hm : O.Matches f (SchwartzBruhat.tensor p q)) :
    T.Matches g (SchwartzBruhat.tensor p' q') := by
  intro δ
  obtain ⟨γ, hs, hl, hr⟩ := h δ
  rw [← hs.value hf, hm γ, target, target, Distribution.tensor_apply_tensor,
    Distribution.tensor_apply_tensor, hl.value hp, hr.value hq]

end OrderedOrbits
end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

namespace Side
variable {M N : Multiset B.C.Block} (p : B.Side x M) (q : B.Side y N)

private theorem atKey_surjective {z : Key K} (e : q.key = z) :
    Function.Surjective (q.atKey e) := by
  have aux {P Q : B.C.G} (h : P = Q) :
      Function.Surjective (fun t : B.S.ConnectedTest P => (h ▸ t : B.S.ConnectedTest Q)) := by
    subst Q
    exact Function.surjective_id
  exact aux (congrArg ECR.Parameter.group (q.eq.symm.trans (congrArg B.P e)))

private theorem atKey_val_heq {z : Key K} (e : q.key = z)
    (t : B.S.ConnectedTest q.factor.param.group) :
    HEq (q.atKey e t).val (q.atKey rfl t).val := by
  subst z
  rfl

theorem lift_connected (d : B.Swap p.key) (e : q.key = d.original)
    (t : B.S.ConnectedTest p.factor.param.group) :
    ∃ t', q.atKey e t' = d.connected (p.atKey rfl t) ∧
      HEq (p.atKey rfl t).val (q.atKey rfl t').val := by
  obtain ⟨t', ht⟩ := q.atKey_surjective e (d.connected (p.atKey rfl t))
  refine ⟨t', ht, HEq.trans ?_ (q.atKey_val_heq e t')⟩
  rw [ht, Swap.connected_val]
  exact (cast_heq _ _).symm

end Side

namespace AubertFamily
variable {n : ℕ} {U : B.AubertFamily.{u,v,w,i,g,r,o,l} n}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}} {h : x.G.degree ≤ n} {c : x.G.CoTempered x.ψ}
    {cl : Closed (n := n) D x} {s : A (B.P x).I}

/-- From geometric comparisons and the realization of matching on supported
pairs, transport to the original ambient parameter and both original factors. -/
theorem endoscopicKeys_of_rows (m : U.Alignment D x h c cl s)
    (J : (U.source x h c).swap.Blocks) (hm : m.rep = J.representative s)
    (Y : D.OrderedCuts x s) (Z : D.OrderedCuts (U.source x h c).swap.original m.rep)
    (hy : Y.Realizes) (hz : Z.Realizes) (hc : Y.groupOrbits.Covers Z.groupOrbits) :
    U.EndoscopicKeys D x h c cl s m := by
  intro f hf t ht
  have hs : B.S.Support (B.P (U.source x h c).swap.original) m.rep
      ((U.source x h c).swap.test f) := by
    rw [hm]
    exact J.support s f hf
  obtain ⟨p,hp,hp'⟩ := (D.choice x s).pos.lift_connected _ _ m.pos t.1
  obtain ⟨q,hq,hq'⟩ := (D.choice x s).neg.lift_connected _ _ m.neg t.2
  refine ⟨hs, ⟨p, q⟩, (hz _ hs _).mpr ?_, hp, hq⟩
  exact hc.matches (cast_heq _ _).symm hp' hq' ((hy _ hf _).mp ht)

end AubertFamily
end PacketTable
end Langlands.Endoscopy.Classification
