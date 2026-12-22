import Langlands.Representation.Aubert.General.FaceEdge
import Langlands.Representation.Aubert.General.AlternatingOperator

/-! # Recovering the face products from the restricted subgroups -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe uI uG

namespace Langlands.Aubert.General.FaceStage
open CutComplex Finset

section
variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]

/-- Embed the inner roots by first identifying them with the retained subset. -/
def rootEmbedding (L : Finset κ) (a : ι ≃ L) : ι ↪ κ :=
  a.toEmbedding.trans (Function.Embedding.subtype (· ∈ L))

theorem retained_face (e : ι ↪ κ) (s : Finset ι) :
    univ \ face e s = (univ \ s).map e := by
  ext j
  by_cases hj : j ∈ univ.map e
  · obtain ⟨i, _, rfl⟩ := mem_map.mp hj
    simp
  · have hn : j ∉ (univ \ s).map e := fun h => hj (map_subset_map.mpr (subset_univ _) h)
    simp [face, hj, hn]

theorem retained_rootEmbedding (L : Finset κ) (a : ι ≃ L) (s : Finset ι) :
    univ \ face (rootEmbedding L a) s = leviIndex L ((univ \ s).map a.toEmbedding) := by
  rw [retained_face, leviIndex, map_map]
  rfl

theorem retained_rootEmbedding_empty (L : Finset κ) (a : ι ≃ L) :
    univ \ face (rootEmbedding L a) ∅ = L := by
  rw [retained_rootEmbedding, sdiff_empty, map_univ_equiv]
  ext i
  simp [leviIndex]

end

variable {G B : Type uG} [Group G] [Group B] [TopologicalSpace G] [TopologicalSpace B]

/-- A subgroup between the radical and the parabolic is determined by its
intersection with the Levi, also after conjugation. -/
theorem isProduct_of_restriction {Q M N P U : Subgroup G}
    (h : IsSemidirectDecomposition Q M N) (b : B ≃ₜ* M) (n : G)
    (hP : ∀ x : G, x ∈ P ↔ n * x * n⁻¹ ∈ Q) (hU : ∀ x : G, x ∈ U ↔ n * x * n⁻¹ ∈ N)
    {R : Subgroup B} {T : Subgroup G} (hl : U ≤ T) (hr : T ≤ P)
    (hR : ∀ z : B, z ∈ R ↔ n⁻¹ * (b z : G) * n ∈ T) : IsProduct N b n R T := by
  have hu (u : N) : n⁻¹ * (u : G) * n ∈ T :=
    hl ((hU _).mpr (by simp [mul_assoc]))
  have he (m x : G) : n⁻¹ * (m * x) * n = (n⁻¹ * m * n) * (n⁻¹ * x * n) := by
    simp [mul_assoc]
  intro x
  constructor
  · intro hx
    have hq : x ∈ Q := by simpa [mul_assoc] using (hP _).mp (hr hx)
    let p : Q := ⟨x, hq⟩
    let z := b.symm (h.projection p)
    let u : N := ⟨(h.projection p : G)⁻¹ * x, h.projection_inv_mul_mem p⟩
    have hz : x = (b z : G) * u := by simp [z, u]
    refine ⟨⟨z, (hR z).mpr ?_⟩, u, hz⟩
    rw [hz, he] at hx
    simpa only [mul_inv_cancel_right] using T.mul_mem hx (T.inv_mem (hu u))
  · rintro ⟨z, u, rfl⟩
    rw [he]
    exact T.mul_mem ((hR _).mp z.property) (hu u)

variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace B] [NonarchimedeanGroup B]

/-- Construct the term comparison data from the coarse parabolic and radical
identities together with membership in the restricted groups along the face. -/
def comparisonOfRestriction (C : Complex.ParabolicFamily ι B) (D : Complex.ParabolicFamily κ G)
    {Q M N : Subgroup G} (h : IsSemidirectDecomposition Q M N) (hc : IsClosed (N : Set G))
    (hδ : IsUnimodularModulus N hc) (hp : Continuous h.projection)
    (b : B ≃ₜ* M) (n : G) (e : ι ↪ κ)
    (hP : ∀ x : G, x ∈ D.P (face e ∅) ↔ n * x * n⁻¹ ∈ Q)
    (hU : ∀ x : G, x ∈ D.U (face e ∅) ↔ n * x * n⁻¹ ∈ N)
    (hr : ∀ s (z : B), (z ∈ C.P s ↔ n⁻¹ * (b z : G) * n ∈ D.P (face e s)) ∧
      (z ∈ C.U s ↔ n⁻¹ * (b z : G) * n ∈ D.U (face e s)))
    (hl : ∀ s, Jacquet.Localization.IsLimitOfCompactSubgroups (C.U s)) : Comparison C D where
  Q := Q
  M := M
  N := N
  dec := h
  closed := hc
  unimod := hδ
  projection := hp
  b := b
  n := n
  e := e
  parabolic s := isProduct_of_restriction h b n hP hU
    ((D.mono (face_mono e (empty_subset s))).trans (D.dec _).unipotent_le)
    (D.anti (face_mono e (empty_subset s))) (fun z => (hr s z).1)
  radical s := isProduct_of_restriction h b n hP hU (D.mono (face_mono e (empty_subset s)))
    ((D.dec _).unipotent_le.trans (D.anti (face_mono e (empty_subset s)))) (fun z => (hr s z).2)
  limit := hl

end Langlands.Aubert.General.FaceStage
