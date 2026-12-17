import Langlands.Endoscopy.Classification.LocalBoundary
import Langlands.Endoscopy.Classification.StandardDescentProof
import Langlands.Endoscopy.Classification.StagedInduction

/-! # The packet hypotheses and their applications to the two standard planes -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Index Parameter Parameter.LocalKind Langlands.Weil.Local

universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace PacketTable
variable {K : Option (Quadratic W)} (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- Injectivity of the labels lets the original pairing descend to the image. -/
theorem subset_iff (x : Key K) : B.TemperedSubset x ↔
    (B.packet x).MultiplicityFree ∧ B.TemperedMembers x := by
  constructor
  · rintro ⟨ht, hb, _⟩
    exact ⟨fun j k e => hb.1 (Subtype.ext e), fun j => ht _ ((B.packet x).toSupport j).property⟩
  · rintro ⟨hi, ht⟩
    have hb : Function.Bijective (B.packet x).toSupport := by
      constructor
      · exact fun j k e => hi (congrArg Subtype.val e)
      · rintro ⟨_, j, rfl⟩
        exact ⟨j, rfl⟩
    let e := Equiv.ofBijective _ hb
    refine ⟨?_, hb, fun c => (B.packet x).pairing (e.symm c), ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact ht j
    · intro j
      exact congrArg (B.packet x).pairing (e.symm_apply_apply j)

end PacketTable

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)

/-- The early stages in the current degree and the smaller conclusions suffice
for both packet hypotheses and the residual Levi input. -/
theorem boundary (G : Index (Quadratic W)) : L.Boundary C G := by
  let A := L.claims C
  have h511 : A.Hypothesis511 G ↔ L.TemperedInput G := by
    constructor
    · intro h H le φ ht
      obtain ⟨hc, hm⟩ := h H le φ ht
      exact ⟨hc, ((L.table H.extension).subset_iff (H.key φ)).2 hm⟩
    · intro h H le φ ht
      obtain ⟨hc, hm⟩ := h H le φ ht
      exact ⟨hc, ((L.table H.extension).subset_iff (H.key φ)).1 hm⟩
  refine ⟨Iff.rfl, h511, ?_⟩
  intro below early
  have current (H : Index (Quadratic W)) (he : H.degree = G.degree) : A.TemperedStage H := by
    have lower : A.Below H := fun J hj => below J (Nat.lt_of_lt_of_eq hj he)
    exact early.tempered H he lower (early.restricted H he lower)
  have smaller : A.SmallerPackets G := by
    intro H lt
    obtain ⟨_, _, _, _, _, _, _, allH, _⟩ := below H lt
    exact allH
  have h : A.Hypothesis1104 G := ⟨fun ψ ht => (current G rfl ψ ht).1, smaller⟩
  have hm : A.LeviPackets G := fun M =>
    smaller M.residual ((standardDescent (Quadratic W)).2 G M).1
  have hs : A.Hypothesis511 G := by
    intro H le φ ht
    have stage : A.TemperedStage H := by
      rcases Nat.lt_or_eq_of_le le with lt | eq
      · exact (below H lt).2.1
      · exact current H eq
    obtain ⟨⟨hc, _⟩, members⟩ := stage φ ht
    exact ⟨hc, members⟩
  exact ⟨h, hm, hs, h, h511.mp hs⟩

end LocalSystem

namespace Index
variable (W)

theorem deligne_tempered : (oddSO 1).Tempered (plane W false) := by
  exact ⟨planeRep W false, rfl, fun _ => map_one (Matrix.SpecialLinearGroup.toGL : SL₂ →* ComplexGL 2)⟩

theorem arthur_coTempered : (oddSO 1).CoTempered (plane W true) := by
  exact ⟨plane W false, deligne_tempered W, rfl⟩

/-- No representative of the Arthur plane is trivial on the Arthur factor. -/
theorem arthur_not_tempered : ¬ (oddSO 1).Tempered (plane W true) := by
  change ¬ TemperedAClass (aClassOf (planeRep W true))
  rintro ⟨ρ, he, ht⟩
  change aClassOf ρ = aClassOf (planeRep W true) at he
  obtain ⟨g, hg⟩ := Quotient.exact he
  let a : SL₂ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  have h := hg (1, a)
  change g * ρ.val (1, a) = Matrix.SpecialLinearGroup.toGL a * g at h
  rw [ht a, mul_one] at h
  have h1 : Matrix.SpecialLinearGroup.toGL a = 1 := mul_right_cancel (h.symm.trans (one_mul g).symm)
  have h01 := congrArg (fun z : ComplexGL 2 => z.val 0 1) h1
  change (1 : ℂ) = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 at h01
  norm_num [Matrix.one_apply] at h01

end Index

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (C : Comparisons W)

/-- The Deligne plane has no good block of even Arthur dimension. -/
theorem planeCharacter (hc : L.Character (oddSO 1) (plane W false)) : L.PlaneCharacter := by
  let x : Key (W := W) none := (oddSO 1).key (plane W false)
  let B := L.table none
  have hk : B.C.kind (B.P x).group = .oddSO := by
    rw [B.kind, B.group_eq]
    rfl
  have hs : (B.P x).sArthur = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have mem : (B.P x).block j ∈ (B.P x).blocks := by
      apply Multiset.mem_add.mpr
      left
      apply Multiset.mem_add.mpr
      right
      exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩
    have h1 := (L.presents none x).2.mp (deligne_tempered W) _ mem
    have he := (Finset.mem_filter.mp hj).2
    rw [h1] at he
    exact (Nat.not_even_one he).elim
  intro f h hm
  refine (hc.2.1 f h hm).trans ?_
  change B.S.connectedValue (B.P x) (B.packet x) h =
    ∑ j, B.S.theta (B.P x).group ((B.packet x).label j) h.val
  simp [ECR.Spectrum.connectedValue, ECR.Spectrum.distribution, hk, hs,
    ECR.Kind.index, AddChar.map_zero_eq_one]

/-- Shift the endoscopic representative and clear the full orthogonal index. -/
theorem orthogonalPlane (hr : ∀ ψ, L.Relations (splitEven 1) ψ) : L.OrthogonalPlane := by
  intro ψ x s f hf E h hm
  let B := L.table none
  have hk : B.C.kind (B.P x).group = .evenO := by
    rw [B.kind, B.group_eq]
    rfl
  have hsup := (B.S.support_shift (B.P x) s f).mpr hf
  have e := (hr ψ).1.2.2 _ f hsup h hm
  refine (congrArg (fun z : ℂ => 2 * z) e).trans ?_
  have hd := B.S.distribution_shift (B.packet x) s f
  rw [hk] at hd
  simp only [ECR.Kind.index, Nat.cast_ofNat] at hd
  exact hd

theorem planeCases : L.PlaneCases C := by
  refine ⟨?_, ?_, ?_⟩
  · intro below early
    obtain ⟨_, _, _, _, hs⟩ := (L.boundary C (splitEven 1)).2.2 below early
    obtain ⟨hc, ht⟩ := hs (oddSO 1) (Nat.le_refl 2) _ (deligne_tempered W)
    exact ⟨hc, ht, L.planeCharacter hc⟩
  · intro below early
    obtain ⟨_, hlevi, _, h, _⟩ := (L.boundary C (splitEven 2)).2.2 below early
    exact ⟨hlevi splitFourLevi, L.orthogonalPlane (hlevi splitFourLevi),
      h.2 (oddSO 1) (show 2 < 4 by decide) (plane W true)⟩
  · intro steps
    have done := stagedInduction W (standardDescent (Quadratic W)) (L.claims C) steps (oddSO 1)
    obtain ⟨_, _, _, _, _, co, rel, _⟩ := done
    exact ⟨(co _ (arthur_coTempered W)).2.2, (rel _ (arthur_coTempered W)).2⟩

end LocalSystem

/-- The two packet hypotheses for a common assignment, with the plane
applications over the local Weil group of each p-adic field. -/
theorem localBoundary : LocalBoundaryStatement.{u,v,w,i,g,r,o,a} := by
  refine ⟨fun _ _ _ L C G => L.boundary C G, ?_⟩
  intro p hp F
  exact ⟨deligne_tempered _, arthur_coTempered _, arthur_not_tempered _,
    fun L C => L.planeCases C⟩

end Langlands.Endoscopy.Classification
