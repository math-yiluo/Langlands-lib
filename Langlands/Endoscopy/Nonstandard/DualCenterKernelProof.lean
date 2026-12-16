import Langlands.Endoscopy.Nonstandard.DualCenterCoefficient
import Langlands.Endoscopy.Nonstandard.OrbitCoordinatesProof
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The kernel of the isogeny on fixed dual Levi centers -/

namespace Langlands.Endoscopy.Nonstandard.DualCenterData

/-- The map is onto, with one roots-of-unity factor for each omitted orbit. -/
theorem kernel {Γ I Ω : Type*} [Group Γ] [Finite Γ] [Finite I] [Fintype Ω]
    (D : DualCenterData Γ I Ω) (N : D.Clearing) : KernelStatement D N := by
  classical
  have (u : Ω) : NeZero (N.power u) := by
    have h : 0 < (N.power u : ℚ) := by
      rw [N.eq_mul]
      exact mul_pos (Nat.cast_pos.mpr N.pos) (D.positive u)
    exact ⟨(Nat.cast_pos.mp h).ne'⟩
  obtain ⟨e, he⟩ := orbitCoordinates D
  have hpow (z : D.fixedCenter) (u : ↥(D.leviᶜ)) :
      e (N.jHat z) u = e z u ^ N.power u := by
    obtain ⟨u, hu⟩ := u
    obtain ⟨i, rfl⟩ := D.onto u
    rw [he _ i hu, he _ i hu]
    rfl
  constructor
  · intro z
    let t (u : ↥(D.leviᶜ)) : ℂˣ := Units.mk0 ((e z u : ℂ) ^ (N.power u : ℂ)⁻¹)
      (Complex.cpow_ne_zero_iff.mpr (.inl (e z u).ne_zero))
    refine ⟨e.symm t, e.injective ?_⟩
    funext u
    rw [hpow, e.apply_symm_apply]
    apply Units.ext
    exact Complex.cpow_nat_inv_pow _ (NeZero.ne (N.power u))
  · have hker (z : D.fixedCenter) :
        z ∈ N.jHat.ker ↔ ∀ u : ↥(D.leviᶜ), e z u ∈ rootsOfUnity (N.power u) ℂ := by
      rw [MonoidHom.mem_ker, ← e.injective.eq_iff, map_one, funext_iff]
      simp only [hpow, Pi.one_apply, mem_rootsOfUnity]
    let ek : N.jHat.ker ≃ (∀ u : ↥(D.leviᶜ), ↥(rootsOfUnity (N.power u) ℂ)) :=
      (e.toEquiv.subtypeEquiv hker).trans Equiv.subtypePiEquivPi
    refine ⟨Finite.of_equiv _ ek.symm, ?_⟩
    rw [Nat.card_congr ek, Nat.card_pi]
    exact Finset.prod_congr rfl fun u _ => Complex.card_rootsOfUnity (N.power u)

end Langlands.Endoscopy.Nonstandard.DualCenterData
