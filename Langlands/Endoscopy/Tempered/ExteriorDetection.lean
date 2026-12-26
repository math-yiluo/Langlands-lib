import Langlands.Endoscopy.Tempered.ExteriorDetectionStatement
import Langlands.Endoscopy.Tempered.ExteriorRestriction
import Langlands.Endoscopy.Classification.LocalIndependenceProof
import Langlands.Endoscopy.Classification.LocalAubertReference
import Langlands.Endoscopy.Outer.TwistedGenericProof

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet Outer
open scoped Classical

universe u v w i g r o a

private theorem componentSign {G : Type g} [Group G] (H : Subgroup G) (hi : H.index = 2) :
    ∃ δ : G →* ℂˣ, ∀ z, (δ z : ℂ) = if z ∈ H then 1 else -1 := by
  let δ : G →* ℂˣ :=
    { toFun := fun z => if z ∈ H then 1 else -1
      map_one' := by simp
      map_mul' := by
        intro y z
        rw [Subgroup.mul_mem_iff_of_index_two hi]
        by_cases hy : y ∈ H <;> by_cases hz : z ∈ H <;> simp [hy,hz] }
  exact ⟨δ, fun z => by by_cases hz : z ∈ H <;> simp [δ,hz]⟩

private theorem matrixDatum {F : Type g} [NontriviallyNormedField F] [CharZero F]
    {p q : ℕ} {d : Fˣ} {L H K : LocalGroup.{g}}
    (M : Matrices p q d L H K) (ψ : AddChar F ℂ) :
    M.epsilon ∉ L.identity ∧ M.epsilon ^ 2 = 1 ∧ M.radical ≤ L.identity.toSubgroup ∧
      Preserves M.epsilon M.radical (M.character ψ) := by
  have he : M.src M.epsilon = EvenOrthogonal.epsilon (p+q) d := M.src.apply_symm_apply _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [M.src_component, he, EvenOrthogonal.notMem_special_iff, EvenOrthogonal.matrix_det,
      EvenOrthogonal.det_epsilon]
    rfl
  · apply M.src.injective
    rw [map_pow, he, EvenOrthogonal.epsilon_sq, map_one]
  · intro z hz
    have hn : M.src z ∈ EvenOrthogonal.unipotent (p+q) d := hz
    exact (M.src_component z).mpr hn.1
  · intro z
    obtain ⟨y,hy,hψ⟩ := (EvenOrthogonal.evenWhittaker.{g,g} F (p+q) d ψ).1
      ⟨M.src z.val,z.property⟩
    have hn : M.src.symm y.val ∈ M.radical := by
      change M.src (M.src.symm y.val) ∈ EvenOrthogonal.unipotent (p+q) d
      rw [M.src.apply_symm_apply]
      exact y.property
    refine ⟨⟨M.src.symm y.val,hn⟩, M.src.injective ?_, ?_⟩
    · rw [map_mul, map_mul, he, M.src.apply_symm_apply]
      exact hy
    · have e : M.src.toMonoidHom.subgroupComap (EvenOrthogonal.unipotent (p+q) d)
          ⟨M.src.symm y.val,hn⟩ = y := Subtype.ext (M.src.apply_symm_apply _)
      exact (congrArg (EvenOrthogonal.whittaker (p+q) d ψ) e).trans hψ

set_option maxHeartbeats 2400000 in
theorem exteriorDetection : ExteriorDetectionStatement.{u,v,w,i,g,r,o,a} := by
  intro F _ _ _ _ _ _ W _ _ B x D s _ p q d M O P ψ ϖ hn hcont hψ hϖ hindex hp ht hmembers
    hmf act hs hpos hneg hmatch hgeom hsplit hlie hlift hord hcompact line
  obtain ⟨he,hsq,hN,hpres⟩ := matrixDatum M ψ
  obtain ⟨-, -, η, hη, -, hx, -⟩ := id hindex
  have hk : B.C.kind (B.P x).group = .evenO := by
    rw [B.kind, B.group_eq, hx]
    rfl
  have hi : (residualGroup B x).index = 2 := by
    have hdeg : 0 < x.G.degree := by
      rw [hx, Index.degree]
      exact Nat.mul_pos (by decide) (Nat.succ_pos _)
    rw [show (residualGroup B x).index = (B.C.kind (B.P x).group).index from
      B.components _ (by rw [B.group_eq]; exact hdeg), hk]
    rfl
  obtain ⟨δ,hδ⟩ := componentSign _ hi
  have hc : ResidualComponent B x s M.epsilon :=
    .inr ⟨hk, localIndependence.2 B x, PacketTable.splitComponentTests B x, act,
      δ, M.epsilon, hδ, he, hsq, (ite_eq_right hs).symm⟩
  have hne : M.epsilon ≠ 1 := fun h => he (h ▸ (B.group x).identity.one_mem)
  have dim := (exteriorRestriction B x hp hmf s M.epsilon hc hne).2
    M.radical (M.character ψ) hN (line hN)
  refine ⟨hk, hs, hc, he, hsq, hN, hpres, ?_, dim⟩
  obtain ⟨φ, y, hsup, hm, hv, -, hact⟩ :=
    (twistedGeneric B x D s M O P ψ ϖ hn hcont hψ hϖ hindex hp.1 ht hs hpos hneg
      hmatch hgeom hsplit hlie hlift hord hcompact).1 (B.packet x).label hmembers dim
  refine ⟨1, fun _ => 1, fun _ => outerTest (B.group x) M.epsilon φ, fun _ => y,
    fun _ => ⟨hsup,hm⟩, ?_, ?_⟩
  · rw [Fin.sum_univ_one, one_mul, hv]
  · intro b
    simpa only [Fin.sum_univ_one, one_mul, ActsBy] using (hact b).2

end Langlands.Endoscopy.Tempered
