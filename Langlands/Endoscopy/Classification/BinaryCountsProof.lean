import Langlands.Endoscopy.Classification.BinaryCounts
import Langlands.Endoscopy.Classification.BinaryRayProof

/-! # Counting the dimensions of the fixed spaces -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Correspondence Langlands.Weil.Local Langlands.Aubert.Twisted BinaryTrace
open scoped Classical
universe u v w i g r o a

namespace BinaryCounts
variable {H : LocalGroup.{g}} {I : Type o} [Fintype I] (c : I → H.Irr.{g,r})

private theorem nonzero (j : H.Irr.{g,r}) : Nontrivial (H.model j) := by
  let ρ := (H.model j).representation
  have hi : ρ.IsIrreducible := j.val.exists_eq.choose_spec.1
  exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ H.X) ρ.asModule

private theorem small : ∃ J : OpenSubgroup H.X, ∀ K : OpenSubgroup H.X, K ≤ J →
    ∀ i, 1 ≤ Module.finrank ℂ (space K (c i)) := by
  have aux (i : I) : ∃ J : OpenSubgroup H.X, ∀ K : OpenSubgroup H.X, K ≤ J →
      1 ≤ Module.finrank ℂ (space K (c i)) := by
    have := nonzero (c i)
    obtain ⟨v,hv⟩ := exists_ne (0 : H.model (c i))
    obtain ⟨J,hJ⟩ := (c i).property.1 v
    refine ⟨J, fun K hk => ?_⟩
    have h : v ∈ space K (c i) := fun k => hJ ⟨k.val,hk k.property⟩
    have : Nontrivial (space K (c i)) := ⟨⟨⟨v,h⟩,0,fun e => hv (congrArg Subtype.val e)⟩⟩
    exact Module.finrank_pos
  choose J h using aux
  exact ⟨Finset.univ.inf J,fun K hk i => h i K (le_trans hk (Finset.inf_le (Finset.mem_univ i)))⟩

/-- At the cardinality bound, every vector of a given occurrence lies
in the span of any one of its nonzero vectors. -/
private theorem ranks
    (h : ∀ J : OpenSubgroup H.X, ∃ K : OpenSubgroup H.X, K ≤ J ∧
      ∑ i, Module.finrank ℂ (space K (c i)) = 2) :
    (Fintype.card I = 1 ∨ Fintype.card I = 2) ∧
    (Fintype.card I = 2 → ∀ i, ∀ v : H.model (c i), v ≠ 0 →
      ∀ w : H.model (c i), ∃ z : ℂ, z • v = w) := by
  obtain ⟨J,hJ⟩ := small c
  constructor
  · obtain ⟨K,hk,hr⟩ := h J
    have hle : Fintype.card I ≤ 2 := by
      simpa [hr] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hJ K hk i)
    have hne : Nonempty I := by
      by_contra! he
      simp at hr
    have := Fintype.card_pos_iff.mpr hne
    omega
  intro hn i v hv w
  obtain ⟨Jv,hv'⟩ := (c i).property.1 v
  obtain ⟨Jw,hw'⟩ := (c i).property.1 w
  obtain ⟨K,hk,hr⟩ := h (J ⊓ Jv ⊓ Jw)
  obtain ⟨⟨h0,h1⟩,h2⟩ := (le_inf_iff.trans (and_congr_left' le_inf_iff)).mp hk
  have hvK : v ∈ space K (c i) := fun k => hv' ⟨k.val,h1 k.property⟩
  have hwK : w ∈ space K (c i) := fun k => hw' ⟨k.val,h2 k.property⟩
  have he : ∑ _ : I, (1 : ℕ) = ∑ j, Module.finrank ℂ (space K (c j)) := by simp [hr,hn]
  have hdim := (Finset.sum_eq_sum_iff_of_le (fun j _ => hJ K h0 j)).mp he i (Finset.mem_univ i)
  obtain ⟨z,hz⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v,hvK⟩ : space K (c i))
    (fun e => hv (congrArg Subtype.val e))).mp hdim.symm ⟨w,hwK⟩
  exact ⟨z,congrArg Subtype.val hz⟩

private theorem neg_twist (j : H.Irr.{g,r}) (χ : H.X →* ℂˣ) (ε : H.X)
    (hχ : (χ ε : ℂ) = -1)
    (hs : ∀ v : H.model j, v ≠ 0 → ∀ w : H.model j, ∃ z : ℂ, z • v = w)
    (he : Nonempty ((H.model j).representation.Equiv (twist χ (H.model j).representation))) :
    False := by
  obtain ⟨e⟩ := he
  let ρ := (H.model j).representation
  let E := e.toLinearEquiv
  have := nonzero j
  obtain ⟨v,hv⟩ := exists_ne (0 : H.model j)
  obtain ⟨z,hz⟩ := hs v hv (E v)
  obtain ⟨a,ha⟩ := hs v hv (ρ ε v)
  have heq : E (ρ ε v) = ρ ε (E v) := by
    rw [← ha, ← hz, map_smul, map_smul, ← hz, ← ha, smul_comm]
  have hneg : E (ρ ε v) = (χ ε : ℂ) • ρ ε (E v) := LinearMap.congr_fun (e.isIntertwining' ε) v
  rw [hχ, heq, neg_smul, one_smul] at hneg
  have hv' : ρ ε (E v) = 0 := by
    have hsum := eq_neg_iff_add_eq_zero.mp hneg
    rw [← two_smul ℂ] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hz' := congrArg (ρ ε⁻¹) hv'
  rw [map_zero, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one,
    Module.End.one_apply] at hz'
  exact hv (E.injective (hz'.trans (map_zero E).symm))

theorem ofRanks {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (ha : (B.group x).AbelianIndexTwo) (hk : B.C.kind (B.P x).group = .evenO)
    (h : ∀ J : OpenSubgroup (B.group x).X, ∃ K : OpenSubgroup (B.group x).X, K ≤ J ∧
      ∑ i, Module.finrank ℂ (space K ((B.packet x).label i)) = 2) :
    (Fintype.card (B.packet x).Occ = 1 ∨ Fintype.card (B.packet x).Occ = 2) ∧
      (B.EvenAction x → (B.packet x).MultiplicityFree) := by
  obtain ⟨hn,hs⟩ := ranks (B.packet x).label h
  refine ⟨hn, ?_⟩
  intro he j k hlabel
  rcases hn with hn | hn
  · obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hn
    exact (hi j).trans (hi k).symm
  by_contra hne
  obtain ⟨χ,d,hχ,hd,⟨a⟩⟩ := he hk
  let r : (B.packet x).Occ ≃ Bool := Fintype.equivOfCardEq hn
  have aux : ∀ a b c : Bool, a ≠ b → c = a ∨ c = b := by decide
  have hfix : d.twist ((B.packet x).label j) = (B.packet x).label j := by
    rw [← a.label j]
    rcases aux _ _ (r (a.perm j)) (r.injective.ne hne) with hj | hj
    · rw [r.injective hj]
    · rw [r.injective hj,hlabel]
  have htw := hd ((B.packet x).label j)
  rw [hfix] at htw
  have hout : ∃ ε : (B.group x).X, ε ∉ (B.group x).identity := by
    by_contra! hall
    have hu : (B.group x).identity.toSubgroup = ⊤ := top_unique fun y _ => hall y
    have hi := ha.1
    rw [hu, Subgroup.index_top] at hi
    contradiction
  obtain ⟨ε,hε⟩ := hout
  exact neg_twist _ χ ε ((hχ ε).trans (ite_eq_right hε)) (hs hn j) htw

end BinaryCounts

theorem binaryCounts : BinaryCountsStatement.{u,v,w,i,g,r,o,a} := by
  intro p hp F L e ψ B x H D hD h1 hr
  have ha := LocalSystem.BinaryRay.abelian F L e ψ hr
  have ht := (binaryRay F L e ψ).2 D hD h1 hr |>.1
  obtain ⟨R,A,hA,h⟩ := ht
  have he : B.C.kind (B.P x).group = .evenO :=
    (B.kind _).trans (congrArg Index.kind (B.group_eq x))
  apply BinaryCounts.ofRanks B x ha he
  intro J
  obtain ⟨K,hk,hle,hK,hθ⟩ := h J
  refine ⟨K,hK,?_⟩
  obtain ⟨χ,hχ⟩ := (binaryParameter F e ψ).2.2.1
  have hχ₁ : χ 1 = 1 := by
    let _ := F.canonicalTopologicalData.topology
    exact map_one χ
  have hh := hθ 1
  rw [hχ.trace_value A hA] at hh
  simp only [map_one, hχ₁, Units.val_one, inv_one, one_add_one_eq_two,
    torus_trace ha hle _ hk, LinearMap.trace_one] at hh
  exact_mod_cast hh

end Langlands.Endoscopy.Classification
