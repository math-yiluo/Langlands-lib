import Langlands.Representation.Aubert.General.Parabolic
import Mathlib.Topology.Algebra.Group.Basic

/-! # Factor-closed subgroups and open product cells

Criteria transferring a semidirect decomposition, the continuity of its Levi
projection and the openness of a product cell from an ambient group `H` to a
subgroup `G`, when `G` contains both factors of every product that lies in `G`.
Fixed points of an endomorphism preserving both factors have this property.
-/

open Topology Filter

namespace Langlands.Endoscopy.GenericIntertwining.CellCriteria

open Aubert.General

universe u

variable {H : Type u} [Group H]

/-- `G` contains the left factor of every product `a * b` with `a ∈ A`, `b ∈ B`
that lies in `G`. Then it also contains the right factor. -/
def FactorClosed (G A B : Subgroup H) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, a * b ∈ G → a ∈ G

variable {G A B : Subgroup H}

theorem FactorClosed.right_mem (h : FactorClosed G A B) {a b : H} (ha : a ∈ A)
    (hb : b ∈ B) (hab : a * b ∈ G) : b ∈ G := by
  have hm := G.mul_mem (G.inv_mem (h a ha b hb hab)) hab
  rwa [inv_mul_cancel_left] at hm

/-- Fixed points of an endomorphism `θ` preserving `A` and `B`, intersected with a
subgroup containing `B`, are factor closed when `A ⊓ B = ⊥`. -/
theorem factorClosed_of_fixed (θ : H →* H) (C : Subgroup H)
    (hG : ∀ g, g ∈ G ↔ θ g = g ∧ g ∈ C)
    (hA : ∀ a ∈ A, θ a ∈ A) (hB : ∀ b ∈ B, θ b ∈ B) (hAB : A ⊓ B = ⊥)
    (hBC : B ≤ C) : FactorClosed G A B := by
  intro a ha b hb hab
  obtain ⟨hθ, hC⟩ := (hG _).mp hab
  rw [map_mul] at hθ
  have hx : a⁻¹ * θ a = b * (θ b)⁻¹ := by
    calc a⁻¹ * θ a = a⁻¹ * (θ a * θ b) * (θ b)⁻¹ := by group
      _ = a⁻¹ * (a * b) * (θ b)⁻¹ := by rw [hθ]
      _ = b * (θ b)⁻¹ := by group
  have hmem : a⁻¹ * θ a ∈ A ⊓ B := by
    refine ⟨A.mul_mem (A.inv_mem ha) (hA a ha), ?_⟩
    rw [hx]
    exact B.mul_mem hb (B.inv_mem (hB b hb))
  rw [hAB, Subgroup.mem_bot] at hmem
  refine (hG a).mpr ⟨?_, ?_⟩
  · have h1 := congrArg (a * ·) hmem
    simpa only [mul_inv_cancel_left, mul_one] using h1
  · have h2 := C.mul_mem hC (C.inv_mem (hBC hb))
    rwa [mul_inv_cancel_right] at h2

section Semidirect

variable {P M N : Subgroup H}

/-- The restriction of a semidirect decomposition to a factor-closed subgroup. -/
theorem semidirect_comap (h : IsSemidirectDecomposition P M N)
    (hG : FactorClosed G M N) :
    IsSemidirectDecomposition (P.comap G.subtype) (M.comap G.subtype)
      (N.comap G.subtype) := by
  refine ⟨Subgroup.comap_mono h.levi_le, Subgroup.comap_mono h.unipotent_le, ?_, ?_⟩
  · intro p hp
    rw [Subgroup.mem_normalizer_iff]
    intro n
    have := (Subgroup.mem_normalizer_iff.mp (h.le_normalizer hp)) (n : H)
    simpa only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.coe_subtype,
      Subgroup.coe_mul, Subgroup.coe_inv] using this
  · apply Subgroup.isComplement'_of_disjoint_and_mul_eq_univ
    · rw [Subgroup.disjoint_def]
      intro x hxM hxN
      have hd := Subgroup.disjoint_def.mp h.isComplement'.disjoint
        (x := ⟨(x : G), h.levi_le hxM⟩) hxM hxN
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg (fun y : P => (y : H)) hd
    · apply Set.eq_univ_of_forall
      intro x
      obtain ⟨⟨⟨m, hm⟩, ⟨u, hu⟩⟩, hmu, -⟩ :=
        h.isComplement'.existsUnique (⟨((x : G) : H), x.2⟩ : P)
      have hmu' : (m : H) * (u : H) = ((x : G) : H) := congrArg Subtype.val hmu
      have hmG : (m : H) ∈ G := hG _ hm _ hu (hmu' ▸ (x : G).2)
      have huG : (u : H) ∈ G := hG.right_mem hm hu (hmu' ▸ (x : G).2)
      refine ⟨⟨⟨(m : H), hmG⟩, (show ((⟨(m : H), hmG⟩ : G) : H) ∈ P from m.2)⟩, hm,
        ⟨⟨(u : H), huG⟩, (show ((⟨(u : H), huG⟩ : G) : H) ∈ P from u.2)⟩, hu, ?_⟩
      · apply Subtype.ext
        apply Subtype.ext
        exact hmu'

/-- The Levi projection of the restricted decomposition is the restriction of the
ambient Levi projection. -/
theorem projection_comap_val (h : IsSemidirectDecomposition P M N)
    (hG : FactorClosed G M N) (p : P.comap G.subtype) :
    (((semidirect_comap h hG).projection p : G) : H) =
      h.projection ⟨((p : G) : H), p.2⟩ := by
  set q : P := ⟨((p : G) : H), p.2⟩
  have hq := h.projection_inv_mul_mem q
  set m := h.projection q
  have hmq : (m : H) * ((m : H)⁻¹ * (p : H)) = (p : H) := mul_inv_cancel_left _ _
  have hmG : (m : H) ∈ G := hG _ m.2 _ hq (by rw [hmq]; exact (p : G).2)
  have key : (semidirect_comap h hG).projection p =
      ⟨⟨(m : H), hmG⟩, (show (m : H) ∈ M from m.2)⟩ := by
    rw [IsSemidirectDecomposition.projection_eq_iff]
    simpa only [Subgroup.mem_comap, Subgroup.coe_subtype, Subgroup.coe_mul,
      Subgroup.coe_inv] using hq
  rw [key]

/-- Continuity of the restricted Levi projection from that of the ambient one. -/
theorem continuous_projection_comap [TopologicalSpace H]
    (h : IsSemidirectDecomposition P M N) (hG : FactorClosed G M N)
    (hc : Continuous fun p : P => ((h.projection p : M) : H)) :
    Continuous (semidirect_comap h hG).projection := by
  have hind : IsInducing (fun x : M.comap G.subtype => ((x : G) : H)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  rw [hind.continuous_iff]
  have hP : Continuous (fun p : P.comap G.subtype => (⟨((p : G) : H), p.2⟩ : P)) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have := hc.comp hP
  convert this using 1
  funext p
  exact projection_comap_val h hG p

end Semidirect

section Cell

variable [TopologicalSpace H] [IsTopologicalGroup H]

/-- Product cells in a factor-closed subgroup. If arbitrarily small open subgroups
`K` of `H` satisfy `K ⊆ (K ⊓ A) (K ⊓ B)` and `A ⊓ B = ⊥`, then multiplication
`(A ∩ G) × (B ∩ G) → G` is an open embedding. -/
theorem isOpenEmbedding_mul_comap (hAB : A ⊓ B = ⊥) (hG : FactorClosed G A B)
    (hbasis : ∀ U ∈ 𝓝 (1 : H), ∃ K : Subgroup H, IsOpen (K : Set H) ∧
      (K : Set H) ⊆ U ∧ ∀ k ∈ K, ∃ a ∈ A, ∃ b ∈ B, a ∈ K ∧ b ∈ K ∧ k = a * b) :
    IsOpenEmbedding
      (fun q : A.comap G.subtype × B.comap G.subtype => (q.1 : G) * (q.2 : G)) := by
  set f := fun q : A.comap G.subtype × B.comap G.subtype => (q.1 : G) * (q.2 : G)
  have hindG : IsInducing (fun g : G => (g : H)) := IsInducing.subtypeVal
  have hindA : IsInducing (fun x : A.comap G.subtype => ((x : G) : H)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  have hindB : IsInducing (fun x : B.comap G.subtype => ((x : G) : H)) :=
    IsInducing.subtypeVal.comp IsInducing.subtypeVal
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hab
    have hab' : ((a : G) : H) * ((b : G) : H) = ((a' : G) : H) * ((b' : G) : H) :=
      congrArg Subtype.val hab
    have hx : ((a' : G) : H)⁻¹ * ((a : G) : H) = ((b' : G) : H) * ((b : G) : H)⁻¹ := by
      calc ((a' : G) : H)⁻¹ * ((a : G) : H)
          = ((a' : G) : H)⁻¹ * (((a : G) : H) * ((b : G) : H)) * ((b : G) : H)⁻¹ := by
            group
        _ = ((a' : G) : H)⁻¹ * (((a' : G) : H) * ((b' : G) : H)) * ((b : G) : H)⁻¹ := by
            rw [hab']
        _ = ((b' : G) : H) * ((b : G) : H)⁻¹ := by group
    have hmem : ((a' : G) : H)⁻¹ * ((a : G) : H) ∈ A ⊓ B := by
      refine ⟨A.mul_mem (A.inv_mem a'.2) a.2, ?_⟩
      rw [hx]
      exact B.mul_mem b'.2 (B.inv_mem b.2)
    rw [hAB, Subgroup.mem_bot, inv_mul_eq_one] at hmem
    rw [hmem, mul_left_cancel_iff] at hab'
    have ha : a = a' := Subtype.ext (Subtype.ext hmem.symm)
    have hb : b = b' := Subtype.ext (Subtype.ext hab')
    rw [ha, hb]
  · refine IsOpenMap.of_nhds_le fun q => ?_
    obtain ⟨p, v⟩ := q
    apply Filter.le_map
    intro S hS
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hS
    obtain ⟨S₁, hS₁, S₂, hS₂, hS12⟩ := hS
    rw [hindA.nhds_eq_comap, Filter.mem_comap] at hS₁
    rw [hindB.nhds_eq_comap, Filter.mem_comap] at hS₂
    obtain ⟨W₁, hW₁, hW₁S⟩ := hS₁
    obtain ⟨W₂, hW₂, hW₂S⟩ := hS₂
    set p' : H := ((p : G) : H)
    set v' : H := ((v : G) : H)
    have hU : {k : H | p' * k ∈ W₁ ∧ k * v' ∈ W₂} ∈ 𝓝 (1 : H) := by
      refine Filter.inter_mem ?_ ?_
      · have hc : Continuous fun k : H => p' * k := continuous_const.mul continuous_id
        exact hc.continuousAt.preimage_mem_nhds (by simpa using hW₁)
      · have hc : Continuous fun k : H => k * v' := continuous_id.mul continuous_const
        exact hc.continuousAt.preimage_mem_nhds (by simpa using hW₂)
    obtain ⟨K, hKo, hKU, hKf⟩ := hbasis _ hU
    have hnbhd : {g : G | p'⁻¹ * (g : H) * v'⁻¹ ∈ K} ∈ 𝓝 (f (p, v)) := by
      have hc : Continuous fun g : G => p'⁻¹ * (g : H) * v'⁻¹ :=
        (continuous_const.mul continuous_subtype_val).mul continuous_const
      refine hc.continuousAt.preimage_mem_nhds (hKo.mem_nhds ?_)
      change p'⁻¹ * (p' * v') * v'⁻¹ ∈ K
      rw [show p'⁻¹ * (p' * v') * v'⁻¹ = 1 by group]
      exact K.one_mem
    refine Filter.mem_of_superset hnbhd ?_
    intro g hg
    obtain ⟨a, haA, b, hbB, haK, hbK, hk⟩ := hKf _ hg
    have hpa : p' * a ∈ A := A.mul_mem p.2 haA
    have hbv : b * v' ∈ B := B.mul_mem hbB v.2
    have hprod : (p' * a) * (b * v') = (g : H) := by
      calc (p' * a) * (b * v') = p' * (a * b) * v' := by group
        _ = p' * (p'⁻¹ * (g : H) * v'⁻¹) * v' := by rw [← hk]
        _ = (g : H) := by group
    have hpaG : p' * a ∈ G := hG _ hpa _ hbv (hprod ▸ g.2)
    have hbvG : b * v' ∈ G := hG.right_mem hpa hbv (hprod ▸ g.2)
    refine ⟨(⟨⟨p' * a, hpaG⟩, hpa⟩, ⟨⟨b * v', hbvG⟩, hbv⟩), hS12 ⟨?_, ?_⟩, ?_⟩
    · exact hW₁S (hKU haK).1
    · exact hW₂S (hKU hbK).2
    · apply Subtype.ext
      exact hprod

/-- The same cell written through a representative `w`, for a subgroup `D`
whose conjugate `w⁻¹ D w` is `V`. -/
theorem isOpenEmbedding_conj_cell {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {P V D : Subgroup K} (w : K)
    (hD : ∀ n, n ∈ D ↔ w⁻¹ * n * w ∈ V)
    (h : IsOpenEmbedding (fun q : P × V => (q.1 : K) * (q.2 : K))) :
    IsOpenEmbedding (fun q : P × D => (q.1 : K) * w⁻¹ * (q.2 : K)) := by
  let e : D ≃ₜ V :=
    { toFun := fun n => ⟨w⁻¹ * n * w, (hD n).mp n.2⟩
      invFun := fun v => ⟨w * v * w⁻¹, (hD _).mpr (by simp [mul_assoc])⟩
      left_inv := fun n => Subtype.ext (by simp [mul_assoc])
      right_inv := fun v => Subtype.ext (by simp [mul_assoc])
      continuous_toFun := ((continuous_const.mul continuous_subtype_val).mul
        continuous_const).subtype_mk _
      continuous_invFun := ((continuous_const.mul continuous_subtype_val).mul
        continuous_const).subtype_mk _ }
  have h2 := (Homeomorph.mulRight w⁻¹).isOpenEmbedding.comp
    (h.comp ((Homeomorph.refl P).prodCongr e).isOpenEmbedding)
  convert h2 using 1
  funext q
  simp [e, mul_assoc]

end Cell

end Langlands.Endoscopy.GenericIntertwining.CellCriteria
