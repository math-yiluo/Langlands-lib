import Langlands.Endoscopy.CoTempered.OrderedResidual
import Langlands.Endoscopy.Generic.TableInductionProof
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Extending ECR2 on the ordered matching graph -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis PacketTable.Transfers
open MeasureTheory ActionOrbital
open scoped Classical
attribute [local instance high] LocalGroup.conjugation
universe u v w i g r o a

namespace OrderedResidual
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {s : A (B.P x).I}

private theorem transport_tensor (B : PacketTable.{u,v,w,i,g,r,o} K) {G H G' H' : B.C.G}
    (e : G = G') (d : H = H') (f : B.S.ConnectedTest G) (k : B.S.ConnectedTest H) :
    transport B e d (SchwartzBruhat.tensor f.val k.val) =
      SchwartzBruhat.tensor (show B.S.ConnectedTest G' from e ▸ f).val
        (show B.S.ConnectedTest H' from d ▸ k).val := by
  subst G' H'
  rfl

private theorem atKeys (t : (D.E x s).Tests) :
    toKeys D x s (SchwartzBruhat.tensor t.1.val t.2.val) = OrderedCuts.pair t :=
  transport_tensor B (congrArg ECR.Parameter.group (D.choice x s).pos.eq.symm)
    (congrArg ECR.Parameter.group (D.choice x s).neg.eq.symm) t.1 t.2

private def restrict (B : PacketTable.{u,v,w,i,g,r,o} K) (G : B.C.G)
    (h : SchwartzBruhat (B.Y.group G).X) : B.S.ConnectedTest G :=
  ⟨SchwartzBruhat.cutoff (V := ((B.Y.group G).identity : Set (B.Y.group G).X))
    ⟨(B.Y.group G).identity.isClosed, (B.Y.group G).identity.isOpen⟩ h,
    fun _ hz => Set.indicator_of_notMem hz _⟩

private theorem restrict_eq (B : PacketTable.{u,v,w,i,g,r,o} K) (G : B.C.G)
    (h : SchwartzBruhat (B.Y.group G).X) (z : (B.Y.group G).X)
    (hz : z ∈ (B.Y.group G).identity) : (restrict B G h).val.val z = h z :=
  Set.indicator_of_mem hz _

private theorem expansion (k : SchwartzBruhat (splitPoints D x s)) (hk : Connected D x s k) :
    ∃ (n : ℕ) (t : Fin n → (D.E x s).Tests),
      k = ∑ j, SchwartzBruhat.tensor (t j).1.val (t j).2.val := by
  obtain ⟨n, a, b, h⟩ := SchwartzBruhat.exists_tensor_expansion k
  refine ⟨n, fun j => (restrict B _ (a j), restrict B _ (b j)), ?_⟩
  ext ⟨p,q⟩
  simp only [Submodule.coe_sum, Finset.sum_apply, SchwartzBruhat.tensor_apply]
  by_cases hp : p ∈ (B.Y.group (D.E x s).split.pos.param.group).identity
  · by_cases hq : q ∈ (B.Y.group (D.E x s).split.neg.param.group).identity
    · rw [h]
      exact Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·)
        (restrict_eq B _ (a j) p hp).symm (restrict_eq B _ (b j) q hq).symm
    · rw [show k (p,q) = 0 from by_contra fun hn => hq (hk _ hn).2]
      exact (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ ((restrict B _ (b j)).property q hq)).symm
  · rw [show k (p,q) = 0 from by_contra fun hn => hp (hk _ hn).1]
    exact (Finset.sum_eq_zero fun j _ => mul_eq_zero_of_left ((restrict B _ (a j)).property p hp) _).symm

variable {Y : D.OrderedCuts x s}

private theorem split (H : Geometry Y) (hs : Y.SplitMatches) (f : B.S.Test (B.P x).group)
    (hf : B.S.Support (B.P x) s f) (k : SchwartzBruhat (splitPoints D x s))
    (hk : Connected D x s k) (hm : (D.E x s).transfer.matching _ _ _ (D.E x s).xi f k) :
    ∃ (n : ℕ) (a : Fin n → B.S.Test (B.P x).group) (t : Fin n → (D.E x s).Tests),
      (∀ j, B.S.Support (B.P x) s (a j) ∧ (D.E x s).Matches (a j) (t j)) ∧
      f = ∑ j, a j ∧ k = ∑ j, SchwartzBruhat.tensor (t j).1.val (t j).2.val := by
  have mem : toKeys D x s k ∈ OrderedCuts.connectedProducts D x s := by
    obtain ⟨n,t,rfl⟩ := expansion k hk
    rw [map_sum]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨t j, (atKeys (t j)).symm⟩
  obtain ⟨n, a, t, ht, ha, he⟩ := hs f hf _ mem ((H.realizes f hf k hk).mp hm)
  refine ⟨n, a, t, ?_, ha, (toKeys D x s).injective ?_⟩
  · intro j
    have hc : Connected D x s (SchwartzBruhat.tensor (t j).1.val (t j).2.val) := by
      intro z hz
      change (t j).1.val.val z.1 * (t j).2.val.val z.2 ≠ 0 at hz
      exact ⟨of_not_not (fun hn => hz (by rw [(t j).1.property _ hn, zero_mul])),
        of_not_not (fun hn => hz (by rw [(t j).2.property _ hn, mul_zero]))⟩
    refine ⟨(ht j).1, (H.realizes _ (ht j).1 _ hc).mpr ?_⟩
    rw [atKeys]
    exact (ht j).2
  · rw [he, map_sum]
    exact Finset.sum_congr rfl fun j _ => (atKeys (t j)).symm

private theorem source_sum {n : ℕ} (a : Fin n → B.S.Test (B.P x).group) :
    ∑ j, B.S.distribution (B.P x) (B.packet x) s (a j) =
      B.S.distribution (B.P x) (B.packet x) s (∑ j, a j) := by
  let F : Distribution (B.group x).X :=
    (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ • ∑ j : (B.packet x).Occ,
      (B.packet x).pairing j ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) •
        (B.group x).theta ((B.packet x).label j)
  have eq (h : B.S.Test (B.P x).group) :
      B.S.distribution (B.P x) (B.packet x) s h = F h := by
    simp only [F, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
    rfl
  simp only [eq, map_sum]

private theorem stable (B : PacketTable.{u,v,w,i,g,r,o} K)
    (P : ECR.Parameter.{u,v,w,i} B.C) (L : B.S.PacketAt.{u,v,w,i,g,max g (r+1),o} P)
    (f : B.S.ConnectedTest P.group) : Generic.tableStable B P L f.val = B.S.connectedValue P L f := by
  simp only [Generic.tableStable, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul]
  rfl

private theorem product (H : Geometry Y) (hs : Y.SplitMatches)
    (he : ECR.ECR2Statement (B.packet x) (D.E x s)) :
    Generic.ProductECR B (B.packet x) (D.E x s) := by
  intro f hf k hk hm
  obtain ⟨n, a, t, ht, ha, h⟩ := split H hs f hf k hk hm
  rw [h, map_sum, ha, ← source_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Distribution.tensor_apply_tensor, stable, stable]
  exact he _ (ht j).1 _ (ht j).2

private theorem orbit_component (H : Geometry Y) (he : B.C.kind (B.P x).group = .evenO)
    (δ : Y.groupOrbits.Regular) (f k : SchwartzBruhat (B.group x).X)
    (hf : ∀ z, B.S.component (B.P x).group z = (B.P x).family.det s → f z = k z) :
    source Y δ f = source Y δ k := by
  let L := B.group x
  let A := Y.groupOrbits.source δ
  unfold source LocalGroup.orbital Tempered.OrbitRow.value
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (_ * ·)
  let := (A.term j).space
  change (∫ q, orbitFunction L.identity.toSubgroup (A.term j).x f q ∂(A.term j).ν) =
    ∫ q, orbitFunction L.identity.toSubgroup (A.term j).x k q ∂(A.term j).ν
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h y =>
    apply hf (y⁻¹ • (A.term j).x)
    rw [← H.points he δ j]
    have hy : (y⁻¹ • (A.term j).x) ∈ L.identity ↔ (A.term j).x ∈ L.identity := by
      change y.val⁻¹ * (A.term j).x * (y.val⁻¹)⁻¹ ∈ L.identity ↔ _
      constructor
      · intro h
        have a := L.identity.mul_mem (L.identity.mul_mem y.property h) (L.identity.inv_mem y.property)
        simpa [mul_assoc] using a
      · exact fun h => L.identity.mul_mem (L.identity.mul_mem (L.identity.inv_mem y.property) h)
          (L.identity.inv_mem (L.identity.inv_mem y.property))
    unfold ECR.Spectrum.component
    exact if_congr hy rfl rfl

end OrderedResidual

open OrderedResidual in
theorem orderedResidual : OrderedResidualStatement.{u,v,w,i,g,r,o,a} := by
  intro image lifting W _ _ K B D x s Y H he
  have hs := (lifting Y).2.1.mp ((image Y).mp H.grid)
  have hp := product H hs he
  refine ⟨hp, orbit_component H, ?_⟩
  intro f hf
  obtain ⟨k,hk,hm⟩ := H.smooth f hf
  obtain ⟨n,t,ht⟩ := expansion k hk
  have ho := (H.realizes _ hf _ hk).mp hm
  rw [ht] at hm ho
  refine ⟨n, t, ?_, fun _ => hp.tensorRelation n, ho⟩
  have eq : ⇑(∑ j, SchwartzBruhat.tensor (t j).1.val (t j).2.val) =
      ∑ j, B.S.tensor (t j).1 (t j).2 := by
    funext z
    simp only [Submodule.coe_sum, Finset.sum_apply]
    rfl
  rw [eq] at hm
  exact hm

end Langlands.Endoscopy.CoTempered
