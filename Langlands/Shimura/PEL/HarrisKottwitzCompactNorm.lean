import Langlands.Shimura.PEL.HarrisKottwitzFiniteNorm
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.Algebra.Ring.Compact
import Mathlib.RingTheory.Filtration

/-! # Norm correction in finite algebras over a compact local ring -/

namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

variable {R : Type*} [CommRing R]

/-- Pairs solving the norm equation modulo `I`. -/
def normApprox (s d : R) (I : Ideal R) : Set (R × R) :=
  {z | s * quadraticNorm d z.1 z.2 - 1 ∈ I}

theorem normApprox_nonempty (s d : R) (hs : IsUnit s) (hd : IsUnit (4 * d - 1))
    (I : Ideal R) [Finite (R ⧸ I)] : (normApprox s d I).Nonempty := by
  let f := Ideal.Quotient.mk I
  obtain ⟨x,y,h⟩ := quadraticNorm_finite (f s) (f d) (hs.map f)
    (by simpa only [map_sub, map_mul, map_one, map_ofNat] using hd.map f)
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨(a,b), Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub, map_mul, quadraticNorm_map, map_one, h, sub_self]

theorem quadraticNorm_compact [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R]
    (s d : R) (hs : IsUnit s) (hd : IsUnit (4 * d - 1))
    (I : ℕ → Ideal R) (hI : Antitone I) (hfin : ∀ i, Finite (R ⧸ I i))
    (hcl : ∀ i, IsClosed (I i : Set R)) (hsep : ⨅ i, I i = ⊥) :
    ∃ x y, s * quadraticNorm d x y = 1 := by
  have hc (i : ℕ) : IsClosed (normApprox s d (I i)) :=
    (hcl i).preimage (f := fun z : R × R => s * quadraticNorm d z.1 z.2 - 1)
      (by unfold quadraticNorm; fun_prop)
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun i => normApprox s d (I i)) (fun i _ h => hI (Nat.le_succ i) h)
    (fun i => normApprox_nonempty s d hs hd (I i)) (hc 0).isCompact hc
  refine ⟨z.1,z.2, sub_eq_zero.mp ?_⟩
  change _ ∈ (⊥ : Ideal R)
  rw [← hsep, Ideal.mem_iInf]
  apply Set.mem_iInter.mp hz

open IsLocalRing

/-- Integral norm correction, also for algebras that are neither reduced nor local. -/
theorem quadraticNorm_finiteAlgebra (B : Type*) [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [TopologicalSpace B] [IsTopologicalRing B] [CompactSpace B] [T2Space B]
    [Algebra B R] [Module.Finite B R] (s d : R) (hs : IsUnit s) (hd : IsUnit (4 * d - 1)) :
    ∃ x y, s * quadraticNorm d x y = 1 := by
  let : TopologicalSpace R := moduleTopology B R
  have : IsTopologicalRing R := IsModuleTopology.isTopologicalRing B R
  have : CompactSpace R := Module.Finite.compactSpace B R
  let m := maximalIdeal B
  let I := fun i : ℕ => (m ^ i).map (algebraMap B R)
  apply quadraticNorm_compact s d hs hd I
  · exact fun _ _ h => Ideal.map_mono (Ideal.pow_le_pow_right h)
  · intro i
    have : Finite (B ⧸ m ^ i) := Ideal.finite_quotient_pow (IsNoetherian.noetherian m) i
    have h := Submodule.finite_quotient_smul (m ^ i) (Module.Finite.fg_top (R := B) (M := R))
    rw [Ideal.smul_top_eq_map] at h
    exact h
  · intro i
    obtain ⟨n,f,hf⟩ := Module.Finite.exists_fin' B R
    rw [← (IsModuleTopology.isQuotientMap_of_surjective hf).isClosed_preimage]
    exact (Submodule.isCompact_of_fg (IsNoetherian.noetherian
      (((I i).restrictScalars B).comap f))).isClosed
  · rw [eq_bot_iff]
    intro x hx
    change x = 0
    change x ∈ (⊥ : Submodule B R)
    rw [← m.iInf_pow_smul_eq_bot_of_isLocalRing (M := R) (maximalIdeal.isMaximal B).ne_top,
      Submodule.mem_iInf]
    intro i
    rw [Ideal.smul_top_eq_map]
    exact Ideal.mem_iInf.mp hx i

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
