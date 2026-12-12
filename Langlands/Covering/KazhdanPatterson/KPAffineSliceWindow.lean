import Langlands.BaseChange.SubgroupCharacter.SubgroupCompactTraceLocalization
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleClopenNeighborhood
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleElementCentralizer

/-! # Clopen windows for the affine slice of a semisimple unit -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Set Filter _root_.Topology
open BaseChange HarmonicAnalysis.UnitConjugation

variable {F R : Type*} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
  [LocallyCompactSpace F] [PerfectField F] [NormedRing R] [NormedAlgebra F R]
  [FiniteDimensional F R] [IsSemisimpleRing R] [Nontrivial R]

private theorem clopen_invariant_at_zero (F : Type*) [NontriviallyNormedField F]
    [CompleteSpace F] [IsUltrametricDist F] [LocallyCompactSpace F] [PerfectField F]
    [NormedAlgebra F R] [FiniteDimensional F R] {U : Set R} (hU : U ∈ 𝓝 0)
    (hi : ∀ u : Rˣ, ∀ x ∈ U, conjugationHomeomorph u x ∈ U) :
    ∃ V : Set R, IsClopen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∀ u : Rˣ, ∀ x ∈ V, conjugationHomeomorph u x ∈ V := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp hU
  have hz : (Algebra.lmul F R 0).IsSemisimple := by
    rw [map_zero]
    exact Module.End.isSemisimple_zero
  obtain ⟨V, hV, h0, hVi, hconj⟩ := exists_clopen_neighborhood_conjugate_into_slice 0 hz hε
  refine ⟨V, hV, h0, ?_, hVi⟩
  intro x hx
  obtain ⟨u, z, hz', he⟩ := hconj x hx
  have hxu : conjugationHomeomorph u x ∈ U := by
    rw [he, zero_add]
    exact hb (mem_ball_zero_iff.mpr hz')
  simpa only [← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
    using hi u⁻¹ _ hxu

variable (g : Rˣ)
local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) g)
local notation "B" => Subalgebra.centralizer F (Singleton.singleton g.val : Set R)

/-- The slice through `g` parametrized by displacement from the identity in the
fixed algebra for conjugation by `g`. -/
def kpAffineSlice (x : S) : R := g.val * (1 + x.val)

omit [CompleteSpace F] [IsUltrametricDist F] [LocallyCompactSpace F] [PerfectField F]
  [FiniteDimensional F R] [IsSemisimpleRing R] [Nontrivial R] in
theorem kpFixedAlgebra_eq_centralizer : S = B := by
  ext x
  change g.val * x * (g⁻¹).val = x ↔ _
  simp only [Subalgebra.mem_centralizer_iff, mem_singleton_iff, forall_eq]
  constructor
  · intro h
    simpa [mul_assoc] using congrArg (· * g.val) h
  · intro h
    rw [h, mul_assoc, Units.mul_inv, mul_one]

local notation "i" => Units.map (RingHom.toMonoidHom (AlgHom.toRingHom (Subalgebra.val S)))

omit [CompleteSpace F] [IsUltrametricDist F] [LocallyCompactSpace F] [PerfectField F]
  [FiniteDimensional F R] [IsSemisimpleRing R] [Nontrivial R] in
theorem kpAffineSlice_conjugation (u : Sˣ) (x : S) :
    kpAffineSlice g (conjugationHomeomorph u x) = conjugationHomeomorph (i u) (kpAffineSlice g x) := by
  have h : g.val * u.val.val = u.val.val * g.val := by
    have hu : g.val * u.val.val * (g⁻¹).val = u.val.val := u.val.property
    simpa [mul_assoc] using congrArg (· * g.val) hu
  change g.val * (1 + u.val.val * x.val * (u⁻¹).val.val) =
    u.val.val * (g.val * (1 + x.val)) * (u⁻¹).val.val
  have hc : u.val.val * (u⁻¹).val.val = 1 := congrArg Subtype.val (Units.mul_inv u)
  simp only [mul_add, mul_one, add_mul, ← mul_assoc, h]
  rw [← h, mul_assoc g.val u.val.val (u⁻¹).val.val, hc, mul_one]

/-- Shrink an invariant neighborhood of zero in the fixed algebra so the affine
slice and its ambient conjugacy saturation are both clopen in their parameters. -/
theorem exists_kpAffineSlice_window (hg : (Algebra.lmul F R g.val).IsSemisimple)
    {U : Set S} (hU : U ∈ 𝓝 0) (hi : ∀ u : Sˣ, ∀ x ∈ U, conjugationHomeomorph u x ∈ U) :
    ∃ V : Set S, IsClopen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      (∀ u : Sˣ, ∀ x ∈ V, conjugationHomeomorph u x ∈ V) ∧
      IsClopen (conjugationSaturation (kpAffineSlice g '' V)) := by
  have hS : IsSemisimpleRing S := by
    rw [kpFixedAlgebra_eq_centralizer]
    exact isSemisimpleRing_centralizer_of_isSemisimple hg
  obtain ⟨W, hW, h0W, hWU, hWi⟩ := clopen_invariant_at_zero F hU hi
  let shift : B → S := fun z => ⟨(g⁻¹).val * z.val, by
    change g.val * ((g⁻¹).val * z.val) * (g⁻¹).val = (g⁻¹).val * z.val
    have he := (Subalgebra.mem_centralizer_iff F).mp z.property g.val (mem_singleton _)
    rw [Units.mul_inv_cancel_left]
    calc
      _ = (g⁻¹).val * (g.val * z.val) * (g⁻¹).val := by rw [Units.inv_mul_cancel_left]
      _ = _ := by rw [he, mul_assoc, mul_assoc, Units.mul_inv, mul_one]⟩
  have hs : Continuous shift := (continuous_const.mul continuous_subtype_val).subtype_mk _
  have hz : shift 0 = 0 := Subtype.ext (mul_zero _)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp
    ((hW.isOpen.preimage hs).mem_nhds (show (0 : B) ∈ shift ⁻¹' W from by rwa [mem_preimage, hz]))
  obtain ⟨T, hT, hgT, hTi, hconj⟩ := exists_clopen_neighborhood_conjugate_into_slice g.val hg hε
  let V := W ∩ kpAffineSlice g ⁻¹' T
  have hc : Continuous (kpAffineSlice (F := F) g) :=
    continuous_const.mul (continuous_const.add continuous_subtype_val)
  have heq : conjugationSaturation (kpAffineSlice g '' V) = T := by
    ext x
    rw [mem_conjugationSaturation_iff]
    constructor
    · rintro ⟨u, _, ⟨y, hy, rfl⟩, rfl⟩
      exact hTi u _ hy.2
    · intro hx
      obtain ⟨u, z, hz', he⟩ := hconj x hx
      have he' : kpAffineSlice g (shift z) = conjugationHomeomorph u x := by
        change g.val * (1 + (g⁻¹).val * z.val) = _
        rw [mul_add, mul_one, Units.mul_inv_cancel_left, he]
      refine ⟨u⁻¹, _, ⟨shift z, ⟨hb (mem_ball_zero_iff.mpr hz'), ?_⟩, rfl⟩, ?_⟩
      · rw [mem_preimage, he']
        exact hTi u _ hx
      · change conjugationHomeomorph u⁻¹ (kpAffineSlice g (shift z)) = x
        rw [he', ← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
  refine ⟨V, hW.inter (hT.preimage hc), ⟨h0W, ?_⟩, fun _ hx => hWU hx.1, ?_, heq.symm ▸ hT⟩
  · change g.val * (1 + (0 : R)) ∈ T
    simpa using hgT
  · intro u x hx
    refine ⟨?_, ?_⟩
    · exact hWi u _ hx.1
    · change kpAffineSlice g (conjugationHomeomorph u x) ∈ T
      rw [kpAffineSlice_conjugation]
      exact hTi (i u) _ hx.2

end Langlands.KazhdanPatterson
