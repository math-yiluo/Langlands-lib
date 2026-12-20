import Langlands.Endoscopy.Generic.FiberCharts
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof
import Langlands.Representation.Hecke.RenardTestDecompositionProof

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Hecke.TestFunction

universe u v w

namespace FiberCharts

variable {X : Type u} {Y : Type v} {H : Type w}

private def Pieces (P : Set X → Prop) (K : Set X) : Prop :=
  ∃ S : Finset (Set X), K = ⋃ W ∈ S, W ∧ (S : Set (Set X)).PairwiseDisjoint id ∧
    ∀ W ∈ S, P W

variable {P : Set X → Prop}

private theorem empty : Pieces P ∅ := by
  exact ⟨∅, by simp, by simp, by simp⟩

private theorem single {K : Set X} (h : P K) : Pieces P K := by
  exact ⟨{K}, by simp, by simp, by simpa⟩

private theorem glue {A B : Set X} (d : Disjoint A B)
    (ha : Pieces P A) (hb : Pieces P B) : Pieces P (A ∪ B) := by
  classical
  obtain ⟨S, rfl, hS, a⟩ := ha
  obtain ⟨T, rfl, hT, b⟩ := hb
  refine ⟨S ∪ T, by rw [Finset.set_biUnion_union], ?_, ?_⟩
  · rw [Finset.coe_union]
    apply hS.union hT
    intro i hi j hj _
    exact (Set.disjoint_iUnion₂_right.mp ((Set.disjoint_iUnion₂_left.mp d) i hi)) j hj
  · intro W hw
    exact (Finset.mem_union.mp hw).elim (a W) (b W)

private theorem combine {n : ℕ} {A : Fin n → Set X}
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (ha : ∀ i, Pieces P (A i)) :
    Pieces P (⋃ i, A i) := by
  classical
  suffices ∀ S : Finset (Fin n), Pieces P (⋃ i ∈ S, A i) by simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (empty (P := P))
  | @insert i S hi ih =>
    rw [Finset.set_biUnion_insert]
    exact glue (Set.disjoint_iUnion₂_right.mpr (fun j hj => hd (by rintro rfl; contradiction)))
      (ha i) ih

private theorem localize [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] {K : Set X} (ho : IsClopen K) (hc : IsCompact K)
    (h : ∀ x ∈ K, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      ∀ A : Set X, IsClopen A → IsCompact A → A ⊆ U → Pieces P A) : Pieces P K := by
  let Q (S : Set X) := ∃ T : Set X, S ⊆ T ∧ IsClopen T ∧
    ∀ A : Set X, IsClopen A → IsCompact A → A ⊆ T → Pieces P A
  have aux : Q K := by
    apply hc.induction_on (p := Q)
    · refine ⟨∅, Set.Subset.rfl, isClopen_empty, ?_⟩
      intro A _ _ ha
      rw [Set.subset_empty_iff.mp ha]
      exact empty
    · rintro S T hst ⟨U, htu, hu, he⟩
      exact ⟨U, hst.trans htu, hu, he⟩
    · rintro S T ⟨U, hs, hu, hU⟩ ⟨V, ht, hv, hV⟩
      refine ⟨U ∪ V, Set.union_subset_union hs ht, hu.union hv, ?_⟩
      intro A ao ac ha
      have a := hU (A ∩ U) (ao.inter hu) (ac.inter_right hu.isClosed) Set.inter_subset_right
      have b := hV (A \ U) (ao.diff hu) (ac.diff hu.isOpen)
        (fun _ hx => (ha hx.1).resolve_left hx.2)
      simpa using glue (Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.2)) a b
    · intro x hx
      obtain ⟨U, hxU, hU, he⟩ := h x hx
      obtain ⟨T, hxt, hto, htc, htu⟩ :=
        Topology.hasCompactOpenNeighborhoodBasis_of_mathlib x U (hU.mem_nhds hxU)
      exact ⟨T, mem_nhdsWithin_of_mem_nhds (hto.mem_nhds hxt), T, Set.Subset.rfl,
        ⟨htc.isClosed, hto⟩, fun A ao ac ha => he A ao ac (ha.trans htu)⟩
  obtain ⟨T, ht, -, he⟩ := aux
  exact he K ho hc ht

private theorem pullback [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) {n : ℕ} (A : Fin n → Set Y)
    (hd : Pairwise (fun i j => Disjoint (A i) (A j))) (ht : (⋃ i, A i) ⊆ e.target)
    (ha : ∀ i, A i ⊆ e.target → Pieces P (e.symm '' A i)) :
    Pieces P (e.symm '' (⋃ i, A i)) := by
  have sub (i) := (Set.subset_iUnion A i).trans ht
  rw [Set.image_iUnion]
  refine combine ?_ (fun i => ha i (sub i))
  intro i j hij
  apply Set.disjoint_image_image
  intro y hy z hz heq
  have hyz := e.symm.injOn (sub i hy) (sub j hz) heq
  exact Set.disjoint_left.mp (hd hij) hy (hyz.symm ▸ hz)

variable [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [TotallyDisconnectedSpace H]

private def coset (J : OpenSubgroup H) (g : H) : Set H := {x | ∃ k : J, x = g * (k : H)}

private theorem cosets {V : Set H} (ho : IsOpen V) (hc : IsCompact V) :
    ∃ (J : OpenSubgroup H) (_ : IsCompact (J : Set H)) (n : ℕ) (g : Fin n → H),
      Pairwise (fun i j => Disjoint (coset J (g i)) (coset J (g j))) ∧
      V = ⋃ i, coset J (g i) := by
  classical
  let f := characteristic ⟨hc.isClosed, ho⟩ hc
  obtain ⟨J, -, hJ, hj⟩ := commonCompactOpenBiInvariance H {f} ⊤
  obtain ⟨n, g, _, -, hd, hv, -⟩ := Hecke.RenardTestDecomposition.rightInvariantExpansion H J hJ f
    (fun k => by ext x; exact (hj f (by simp)).2 k x)
  exact ⟨J, hJ, n, g, hd, (support_characteristic _ _).symm.trans hv⟩

variable [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

private def Good (α : Measure X) (μ : Measure Y) (ν : Measure H)
    (p : X → Y) (a : X → H → X) (δ : ℝ) (W : Set X) : Prop :=
  IsClopen W ∧ IsCompact W ∧ IsOpen (p '' W) ∧
    ∃ J : OpenSubgroup H, IsCompact (J : Set H) ∧
      (∀ x ∈ W, ∀ j, a x j ∈ W ↔ j ∈ J) ∧
      ν.real (J : Set H) * μ.real (p '' W) = δ * α.real W

omit [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [SecondCountableTopology H] [BorelSpace H] [MeasurableSpace H] [IsTopologicalGroup H] in
private theorem mem_coset (J : OpenSubgroup H) (g z : H) :
    z ∈ coset J g ↔ g⁻¹ * z ∈ J := by
  constructor
  · rintro ⟨k, rfl⟩
    simp
  · intro h
    exact ⟨⟨_, h⟩, (mul_inv_cancel_left g z).symm⟩

omit [T2Space H] [TotallyDisconnectedSpace H] in
private theorem box (α : Measure X) (μ : Measure Y) (ν : Measure H) [ν.IsHaarMeasure]
    (p : X → Y) (a : X → H → X) (δ : ℝ) (e : OpenPartialHomeomorph X (Y × H))
    (hp : ∀ z ∈ e.source, (e z).1 = p z)
    (ha : ∀ z ∈ e.source, ∀ z' ∈ e.source, ∀ j, a z j = z' ↔ e z' = ((e z).1, (e z).2 * j))
    (hm : ∀ W : Set X, IsClopen W → IsCompact W → W ⊆ e.source →
      δ * α.real W = (μ.prod ν).real (e '' W))
    (U : Set Y) (ho : IsOpen U) (hc : IsCompact U)
    (J : OpenSubgroup H) (hJ : IsCompact (J : Set H)) (g : H)
    (ht : U ×ˢ coset J g ⊆ e.target) : Good α μ ν p a δ (e.symm '' (U ×ˢ coset J g)) := by
  let W := e.symm '' (U ×ˢ coset J g)
  have hs : W ⊆ e.source := Set.image_subset_iff.mpr fun _ h => e.map_target (ht h)
  have he : e '' W = U ×ˢ coset J g := e.toPartialEquiv.image_symm_image_of_subset_target ht
  have hcomp : IsCompact (coset J g) := by
    have h : coset J g = (fun x => g * x) '' (J : Set H) := by
      ext z
      exact ⟨fun ⟨k, hk⟩ => ⟨k, k.property, hk.symm⟩, fun ⟨k, hk, heq⟩ => ⟨⟨k, hk⟩, heq.symm⟩⟩
    rw [h]
    exact hJ.image (continuous_const.mul continuous_id)
  have hpre : coset J g = (fun x => g⁻¹ * x) ⁻¹' (J : Set H) := Set.ext (mem_coset J g)
  have hopen : IsOpen (coset J g) := by
    rw [hpre]
    exact J.isOpen.preimage (continuous_const.mul continuous_id)
  have hWc : IsCompact W := (hc.prod hcomp).image_of_continuousOn (e.continuousOn_symm.mono ht)
  have hWo : IsClopen W := ⟨hWc.isClosed, e.isOpen_image_symm_of_subset_target (ho.prod hopen) ht⟩
  have hin (x) (hx : x ∈ W) : e x ∈ U ×ˢ coset J g := he ▸ Set.mem_image_of_mem e hx
  have hproj : p '' W = U := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [← hp z (hs hz)]
      exact (hin z hz).1
    · intro hy
      have hg : g ∈ coset J g := (mem_coset _ _ _).mpr (by simp)
      have h : (y,g) ∈ e '' W := by rw [he]; exact ⟨hy, hg⟩
      obtain ⟨z, hz, heq⟩ := h
      exact ⟨z, hz, (hp z (hs hz)).symm.trans (congrArg Prod.fst heq)⟩
  refine ⟨hWo, hWc, hproj.symm ▸ ho, J, hJ, ?_, ?_⟩
  · intro z hz j
    have hgj := (mem_coset J g _).mp (hin z hz).2
    constructor
    · intro hj
      have hh := (hin _ hj).2
      rw [(ha z (hs hz) _ (hs hj) j).mp rfl] at hh
      have h := (mem_coset J g _).mp hh
      change g⁻¹ * ((e z).2 * j) ∈ J at h
      rw [← mul_assoc] at h
      have ret := J.mul_mem (J.inv_mem hgj) h
      rw [inv_mul_cancel_left] at ret
      exact ret
    · intro hj
      have h : ((e z).1, (e z).2 * j) ∈ e '' W := by
        rw [he]
        exact ⟨(hin z hz).1, (mem_coset _ _ _).mpr (by rw [← mul_assoc]; exact J.mul_mem hgj hj)⟩
      obtain ⟨z', hz', hzz⟩ := h
      exact ((ha z (hs hz) z' (hs hz') j).mpr hzz).symm ▸ hz'
  · change ν.real (J : Set H) * μ.real (p '' W) = δ * α.real W
    rw [hproj, hm W hWo hWc hs, he, measureReal_prod_prod, hpre,
      measureReal_def ν, measureReal_def ν, measure_preimage_mul, mul_comm]

end FiberCharts

open FiberCharts in
theorem fiberCharts : FiberChartsStatement.{u,v,w} := by
  intro X _ _ _ _ _ Y _ _ _ _ _ H _ _ _ _ _ _ _ _ _ α μ ν _ D p a δ h K ho hc hk
  change Pieces (Good α μ ν p a δ) K
  apply localize ho hc
  intro x hx
  obtain ⟨e, he, -, hp, ha, hm⟩ := h x (hk hx)
  refine ⟨e.source, he, e.open_source, ?_⟩
  intro A ao ac hs
  have ht : e '' A ⊆ e.target := Set.image_subset_iff.mpr fun _ h => e.map_source (hs h)
  obtain ⟨n, U, V, hu, hv, hd, heq⟩ :=
    Distribution.TensorProductProof.compactOpenRectanglePartition Y H (e '' A)
      (e.isOpen_image_of_subset_source ao.isOpen hs)
      (ac.image_of_continuousOn (e.continuousOn.mono hs))
  have hA : e.symm '' (⋃ i, U i ×ˢ V i) = A := by
    rw [heq]
    exact e.toPartialEquiv.symm_image_image_of_subset_source hs
  rw [← hA]
  apply pullback e _ hd (heq.symm ▸ ht)
  intro i hi
  obtain ⟨J, hj, m, g, hd', heq'⟩ := cosets (hv i).1 (hv i).2
  rw [heq', Set.prod_iUnion] at hi ⊢
  refine pullback e _ (fun _ _ h => Set.disjoint_prod.mpr (.inr (hd' h))) hi ?_
  intro j hsub
  exact single (box α μ ν p a δ e hp ha hm (U i) (hu i).1 (hu i).2 J hj (g j) hsub)

end Langlands.Endoscopy.Generic
