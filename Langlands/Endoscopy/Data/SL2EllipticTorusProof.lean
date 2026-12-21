import Langlands.Endoscopy.Data.SL2EllipticTorus
import Langlands.Endoscopy.Data.Out
import Mathlib.Topology.Connected.TotallyDisconnected

/-! # Ellipticity and outer automorphisms of the norm-one-torus datum of `SL₂`

The unique nonidentity involution of the dual torus is `sElt`. In particular,
any automorphism of the datum centralizes `sElt`, so `centralizer_sElt` gives
the two possible cosets of the torus.
-/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open Langlands.Endoscopy.Parameter
open scoped Classical

universe u

theorem torus_injective : Function.Injective torus := by
  intro t r h
  exact Units.ext (congrArg (fun g : ComplexGL 3 => g.val 0 0) h)

theorem sElt_ne_one : sElt ≠ 1 := by
  intro h
  have he : (-1 : ℂˣ) = 1 := torus_injective (h.trans (map_one torus).symm)
  have : (-1 : ℂ) = 1 := congrArg Units.val he
  norm_num at this

/-- The two-torsion of the dual torus consists of `1` and `sElt`. -/
theorem eq_one_or_sElt {g : ComplexGL 3} (hg : g ∈ torusGroup) (h : g * g = 1) :
    g = 1 ∨ g = sElt := by
  obtain ⟨t, rfl⟩ := hg
  rw [← map_mul] at h
  have ht : t * t = 1 := torus_injective (h.trans (map_one torus).symm)
  have hc : (t : ℂ) * (t : ℂ) = 1 := congrArg Units.val ht
  rcases mul_self_eq_one_iff.mp hc with h₁ | h₂
  · left
    rw [show t = 1 from Units.ext h₁, map_one]
  · right
    rw [show t = -1 from Units.ext h₂, sElt]

/-- Commuting with the Weyl element forces a torus element to have square one. -/
theorem mul_self_eq_one_of_commute_weyl {g : ComplexGL 3} (hg : g ∈ torusGroup)
    (h : g * weyl = weyl * g) : g * g = 1 := by
  obtain ⟨t, rfl⟩ := hg
  have he := weyl_conj_torus t
  rw [← h, mul_inv_cancel_right, map_inv] at he
  exact mul_eq_one_iff_eq_inv.mpr he

/-- The Weyl element normalizes the torus, by inversion. -/
theorem weyl_normalizes_torus : weyl ∈ Subgroup.normalizer torusGroup := by
  refine Subgroup.mem_normalizer_iff.mpr fun g => ⟨?_, ?_⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t⁻¹, (weyl_conj_torus t).symm⟩
  · rintro ⟨t, ht⟩
    refine ⟨t⁻¹, ?_⟩
    rw [← weyl_conj_torus, ht, weyl_inv, ← mul_assoc, ← mul_assoc, weyl_mul_self,
      one_mul, mul_assoc, weyl_mul_self, mul_one]

variable {W : Type u} [Group W] (WE : Subgroup W) (hWE : WE.index = 2)

/-- Conjugation by `(weyl, 1)` preserves each fiber over `W`. -/
theorem weyl_normalizes_endoscopicGroup :
    (weyl, (1 : W)) ∈ Subgroup.normalizer (endoscopicGroup WE hWE) := by
  rw [Subgroup.mem_normalizer_iff']
  rintro ⟨g, w⟩
  have hc : weyl * (weylHom WE hWE w)⁻¹ = (weylHom WE hWE w)⁻¹ * weyl := by
    rw [weylHom_apply]
    split_ifs <;> simp [weyl_inv]
  simp only [mem_endoscopicGroup, Prod.fst_mul, Prod.snd_mul, mul_one, one_mul]
  rw [mul_assoc g, hc, ← mul_assoc, mul_assoc weyl]
  exact Subgroup.mem_normalizer_iff'.mp weyl_normalizes_torus _

variable [TopologicalSpace W] [IsTopologicalGroup W] (hopen : IsOpen (WE : Set W))

theorem mem_datum_dual {g : ComplexGL 3} :
    g ∈ (datum WE hWE hopen).dual ↔ g ∈ torusGroup := by
  change (g, (1 : W)) ∈ endoscopicGroup WE hWE ↔ _
  simp only [mem_endoscopicGroup, map_one, inv_one, mul_one]

/-- The fixed center of the dual torus. -/
theorem fixedCenter_eq :
    {g : ComplexGL 3 | g ∈ (datum WE hWE hopen).dual ∧ ∀ x ∈ endoscopicGroup WE hWE,
      MonoidHom.inl (ComplexGL 3) W g * x = x * MonoidHom.inl (ComplexGL 3) W g} =
      {1, sElt} := by
  ext g
  simp only [Set.mem_ofPred_eq, mem_datum_dual, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hg, hc⟩
    obtain ⟨w, hw, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hWE
    have hx : (weyl, w) ∈ endoscopicGroup WE hWE := by
      simp [mem_endoscopicGroup, weylHom_apply, hw]
    exact eq_one_or_sElt hg (mul_self_eq_one_of_commute_weyl hg
      (congrArg Prod.fst (hc _ hx)))
  · rintro (rfl | rfl)
    · exact ⟨torusGroup.one_mem, fun _ _ => by simp only [map_one, one_mul, mul_one]⟩
    · refine ⟨⟨-1, rfl⟩, fun x hx => ?_⟩
      apply mul_inv_eq_iff_eq_mul.mp
      simpa [MonoidHom.inl_apply, ← Prod.one_eq_mk] using sElt_conj WE hWE x hx

theorem datum_isElliptic : (datum WE hWE hopen).IsElliptic := by
  let S : Set (ComplexGL 3) := {1, sElt}
  change connectedComponentIn {g : ComplexGL 3 | g ∈ (datum WE hWE hopen).dual ∧
    ∀ x ∈ endoscopicGroup WE hWE, MonoidHom.inl (ComplexGL 3) W g * x =
      x * MonoidHom.inl (ComplexGL 3) W g} 1 ⊆ _
  rw [fixedCenter_eq WE hWE hopen]
  have hfin : S.Finite := Set.finite_singleton sElt |>.insert 1
  have hsub : (connectedComponentIn S 1).Subsingleton :=
    isPreconnected_connectedComponentIn.isDiscrete_iff_subsingleton.mp
      (hfin.subset (connectedComponentIn_subset S 1)).isDiscrete
  intro g hg
  rw [hsub hg (mem_connectedComponentIn (by simp [S] : (1 : ComplexGL 3) ∈ S))]
  exact (center (lgroup W)).one_mem

theorem weyl_mem_aut : weyl ∈ (datum WE hWE hopen).aut := by
  refine ⟨(mem_lgroup_dual (W := W) weyl).mpr weyl_mem,
    Subgroup.conjAct_pointwise_smul_eq_self (weyl_normalizes_endoscopicGroup WE hWE),
    1, (center (lgroup W)).one_mem, ?_⟩
  change weyl * sElt * weyl⁻¹ = (1 : ComplexGL 3) * sElt
  rw [← sElt_mul_weyl, mul_inv_cancel_right, one_mul]

/-- An automorphism preserves `sElt` by uniqueness of the nontrivial involution. -/
theorem aut_cases {g : ComplexGL 3} (hg : g ∈ (datum WE hWE hopen).aut) :
    (∃ t, g = torus t) ∨ ∃ t, g = torus t * weyl := by
  have hs : sElt ∈ (datum WE hWE hopen).dual :=
    (mem_datum_dual WE hWE hopen).mpr ⟨-1, rfl⟩
  have hc : g * sElt * g⁻¹ ∈ torusGroup :=
    (mem_datum_dual WE hWE hopen).mp (EndoscopicDatum.conj_mem_dual hg hs)
  have hsq : (g * sElt * g⁻¹) * (g * sElt * g⁻¹) = 1 := by
    calc
      _ = g * (sElt * sElt) * g⁻¹ := by group
      _ = 1 := by rw [sElt_mul_self, mul_one, mul_inv_cancel]
  have he := (eq_one_or_sElt hc hsq).resolve_left (fun h => sElt_ne_one (conj_eq_one_iff.mp h))
  exact centralizer_sElt ((mem_lgroup_dual (W := W) g).mp hg.1)
    (mul_inv_eq_iff_eq_mul.mp he).symm

/-- Inversion differs from every inner action on the torus. -/
theorem weyl_notMem_outKernel : weyl ∉ (datum WE hWE hopen).outKernel := by
  rintro ⟨-, h, hh, hc⟩
  obtain ⟨r, rfl⟩ := (mem_datum_dual WE hWE hopen).mp hh
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  have he : weyl * torus t * weyl⁻¹ = torus r * torus t * (torus r)⁻¹ :=
    hc _ ((mem_datum_dual WE hWE hopen).mpr ⟨t, rfl⟩)
  rw [weyl_conj_torus, ← map_mul, mul_comm r, map_mul, mul_inv_cancel_right] at he
  have ht : t * t = 1 := mul_eq_one_iff_eq_inv.mpr (torus_injective he).symm
  have htwo : (2 : ℂ) * 2 = 1 := congrArg Units.val ht
  norm_num at htwo

theorem datum_card_out : Nat.card (datum WE hWE hopen).Out = 2 := by
  let D := datum WE hWE hopen
  change D.outKernel.relIndex D.aut = 2
  refine Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨weyl, weyl_mem_aut WE hWE hopen, weyl_notMem_outKernel WE hWE hopen, ?_⟩
  intro g hg
  rcases aut_cases WE hWE hopen hg with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact Or.inr (D.dual_le_outKernel ((mem_datum_dual WE hWE hopen).mpr ⟨t, rfl⟩))
  · left
    change torus t * weyl * weyl ∈ D.outKernel
    rw [mul_assoc, weyl_mul_self, mul_one]
    exact D.dual_le_outKernel ((mem_datum_dual WE hWE hopen).mpr ⟨t, rfl⟩)

/-- The norm-one-torus datum of `SL₂` is elliptic and has two outer automorphisms. -/
theorem ellipticCardOut : EllipticCardOutStatement.{u} := by
  intro W _ _ _ WE hWE hopen
  exact ⟨datum_isElliptic WE hWE hopen, datum_card_out WE hWE hopen⟩

end Langlands.Endoscopy.Data.SL2EllipticTorus
