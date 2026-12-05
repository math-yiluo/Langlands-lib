import Langlands.BaseChange.TwistedVanDijk.Groups
import Langlands.Representation.NormalizedIntertwining.WeylRepresentativeGeometry

/-! # The two Iwasawa factorizations for block Weyl exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF

variable {p n : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))

/-- Reorder the Levi factors according to the block permutation. -/
def permutedLeviEquiv : B.Levi F.Carrier ≃ (permutedShape B σ).Levi F.Carrier :=
  Equiv.piCongrLeft' (fun i => GeneralLinear (B.size i) F.Carrier) σ

/-- Weyl conjugation identifies the two embedded standard Levi groups. -/
theorem weylConj_map_leviSubgroup :
    (B.leviSubgroup F.Carrier).map (MulAut.conj (weylRepresentative B σ)).toMonoidHom =
      (permutedShape B σ).leviSubgroup F.Carrier := by
  ext g
  constructor
  · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
    exact ⟨permutedLeviEquiv (F := F) B σ m, (weylRepresentative_conj_leviEmbedding B σ m).symm⟩
  · rintro ⟨m', rfl⟩
    obtain ⟨m, rfl⟩ := (permutedLeviEquiv (F := F) B σ).surjective m'
    exact ⟨B.leviEmbedding F.Carrier m, ⟨m, rfl⟩, weylRepresentative_conj_leviEmbedding B σ m⟩

/-- The shared Levi normalizes the radical in the Weyl-conjugate parabolic. -/
theorem leviSubgroup_le_normalizer_targetRadical :
    B.leviSubgroup F.Carrier ≤ Subgroup.normalizer (targetRadical F B σ : Set (GeneralLinear n F.Carrier)) := by
  let e := MulAut.conj (weylRepresentative (F := F) B σ)
  have h := (permutedShape B σ).leviSubgroup_le_normalizer_unipotentSubgroup F.Carrier
  intro m hm
  have h₁ : e m ∈ (permutedShape B σ).leviSubgroup F.Carrier :=
    weylConj_map_leviSubgroup (F := F) B σ ▸ Subgroup.mem_map_of_mem e.toMonoidHom hm
  have h₂ := Subgroup.le_normalizer_map e.symm.toMonoidHom
    (Subgroup.mem_map_of_mem e.symm.toMonoidHom (h h₁))
  change e.symm (e m) ∈ Subgroup.normalizer (targetRadical F B σ :
    Set (GeneralLinear n F.Carrier)) at h₂
  rwa [e.symm_apply_apply] at h₂

variable (T : F.TopologicalData)

/-- The standard Iwasawa factorization with ambient Levi and radical subgroups. -/
theorem exists_levi_mul_radical_mul_maximalCompact (g : GeneralLinear n F.Carrier) :
    ∃ (m : B.leviSubgroup F.Carrier) (u : B.unipotentSubgroup F.Carrier)
      (k : GeneralLinear n F.Carrier), k ∈ maximalCompact T n ∧ g = (m : GeneralLinear n F.Carrier) * u * k := by
  let := T.valuativeRel
  obtain ⟨q, hq, k, hk, hg⟩ := BaseChange.TwistedVanDijk.exists_parabolic_mul_integralGL B g
  obtain ⟨⟨m, u⟩, h⟩ := (BaseChange.TwistedVanDijk.parabolicProductEquiv B).surjective
    ⟨q, hq⟩
  refine ⟨B.leviEquiv F.Carrier m, u, k, hk, hg.trans ?_⟩
  exact congrArg (fun q' : B.parabolic F.Carrier => (q' : GeneralLinear n F.Carrier) * k) h.symm

/-- Integral membership of a Levi-radical product splits in the standard parabolic. -/
theorem levi_mul_radical_mem_maximalCompact_iff (m : B.leviSubgroup F.Carrier)
    (u : B.unipotentSubgroup F.Carrier) :
    (m : GeneralLinear n F.Carrier) * u ∈ maximalCompact T n ↔
      (m : GeneralLinear n F.Carrier) ∈ maximalCompact T n ∧
        (u : GeneralLinear n F.Carrier) ∈ maximalCompact T n := by
  let := T.valuativeRel
  obtain ⟨m, rfl⟩ := (B.leviEquiv F.Carrier).surjective m
  exact (BaseChange.TwistedVanDijk.leviEmbedding_mul_mem_integralGL_iff B m u).trans
    (and_congr (BaseChange.TwistedVanDijk.leviEmbedding_mem_integralGL_iff B m).symm Iff.rfl)

private theorem weylConj_mem_maximalCompact_iff (g : GeneralLinear n F.Carrier) :
    MulAut.conj (weylRepresentative B σ) g ∈ maximalCompact T n ↔ g ∈ maximalCompact T n := by
  let K := maximalCompact T n
  let e := MulAut.conj (weylRepresentative (F := F) B σ)
  have hw := weylRepresentative_mem_maximalCompact T B σ
  constructor
  · intro hg
    have h : e.symm (e g) ∈ K :=
      K.mul_mem (K.mul_mem (K.inv_mem hw) hg) hw
    exact e.symm_apply_apply g ▸ h
  · intro hg
    exact K.mul_mem (K.mul_mem hw hg) (K.inv_mem hw)

private theorem weylConj_mem_targetRadical_iff (g : GeneralLinear n F.Carrier) :
    MulAut.conj (weylRepresentative B σ) g ∈ (permutedShape B σ).unipotentSubgroup F.Carrier ↔
      g ∈ targetRadical F B σ := by
  let e := MulAut.conj (weylRepresentative (F := F) B σ)
  change e g ∈ _ ↔ g ∈ ((permutedShape B σ).unipotentSubgroup F.Carrier).map e.symm.toMonoidHom
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_symm]

/-- The Iwasawa factorization for the Weyl-conjugate parabolic with the shared Levi. -/
theorem exists_levi_mul_targetRadical_mul_maximalCompact (g : GeneralLinear n F.Carrier) :
    ∃ (m : B.leviSubgroup F.Carrier) (u : targetRadical F B σ)
      (k : GeneralLinear n F.Carrier), k ∈ maximalCompact T n ∧ g = (m : GeneralLinear n F.Carrier) * u * k := by
  let e := MulAut.conj (weylRepresentative (F := F) B σ)
  obtain ⟨m, u, k, hk, h⟩ := exists_levi_mul_radical_mul_maximalCompact (permutedShape B σ) T (e g)
  refine ⟨⟨e.symm m, ?_⟩, ⟨e.symm u, ?_⟩, e.symm k, ?_, ?_⟩
  · exact Subgroup.mem_map_equiv.mp ((weylConj_map_leviSubgroup (F := F) B σ).symm ▸ m.property)
  · apply (weylConj_mem_targetRadical_iff (F := F) B σ _).mp
    change e (e.symm u) ∈ _
    rw [e.apply_symm_apply]
    exact u.property
  · apply (weylConj_mem_maximalCompact_iff B σ T _).mp
    change e (e.symm k) ∈ _
    rwa [e.apply_symm_apply]
  · simpa only [map_mul, MulEquiv.symm_apply_apply] using congrArg e.symm h

/-- Integral membership of a Levi-radical product splits in the conjugate parabolic. -/
theorem levi_mul_targetRadical_mem_maximalCompact_iff (m : B.leviSubgroup F.Carrier)
    (u : targetRadical F B σ) :
    (m : GeneralLinear n F.Carrier) * u ∈ maximalCompact T n ↔
      (m : GeneralLinear n F.Carrier) ∈ maximalCompact T n ∧
        (u : GeneralLinear n F.Carrier) ∈ maximalCompact T n := by
  let e := MulAut.conj (weylRepresentative (F := F) B σ)
  let m' : (permutedShape B σ).leviSubgroup F.Carrier :=
    ⟨e m, weylConj_map_leviSubgroup (F := F) B σ ▸ Subgroup.mem_map_of_mem e.toMonoidHom m.property⟩
  let u' : (permutedShape B σ).unipotentSubgroup F.Carrier :=
    ⟨e u, (weylConj_mem_targetRadical_iff (F := F) B σ u).mpr u.property⟩
  have hK (g : GeneralLinear n F.Carrier) : e g ∈ maximalCompact T n ↔ g ∈ maximalCompact T n :=
    weylConj_mem_maximalCompact_iff B σ T g
  have h := levi_mul_radical_mem_maximalCompact_iff (permutedShape B σ) T m' u'
  change e m * e u ∈ maximalCompact T n ↔ e m ∈ maximalCompact T n ∧ e u ∈ maximalCompact T n at h
  rw [← e.map_mul] at h
  exact (hK _).symm.trans (h.trans (and_congr (hK m) (hK u)))

end Langlands.NormalizedIntertwining
