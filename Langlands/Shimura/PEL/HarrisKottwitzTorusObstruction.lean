import Langlands.Shimura.PEL.HarrisKottwitzDualTorusInvariants
import Langlands.Shimura.PEL.HarrisKottwitzDualCentreAbsoluteLocalization

/-! # Locally liftable fixed classes in a split dual torus modulo scalars -/

noncomputable section

open NumberField IsDedekindDomain IntermediateField
open Langlands.Galois

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

variable {K P : Type} [Field K] [NumberField K] [Field P]
  (F : IntermediateField K (AlgebraicClosure K)) [Algebra F P]

local notation "Ω" => AlgebraicClosure K
local notation "Γ" => (Ω ≃ₐ[K] Ω)
local notation "T" => ((P →ₐ[F] Ω) → ℂˣ)
local notation "scalars" => dualTorusScalar (F := F) (P := P) («Ω» := Ω)

/-- A fixed class in the split dual torus modulo scalars, represented by `t`,
which has a fixed lift over each finite place. -/
def IsLocallyLiftableDualTorusClass (ρ : Γ →* MulAut T) (t : T) : Prop :=
  (∀ s : Γ, ρ s t / t ∈ Set.range scalars) ∧
    ∀ (v : HeightOneSpectrum (𝓞 K)) (ι : Ω →ₐ[K] AlgebraicClosure (v.adicCompletion K)),
      ∃ z : ℂˣ, ∀ g : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
          AlgebraicClosure (v.adicCompletion K),
        ρ (decompositionHom (v.adicCompletion K) ι g) (t / scalars z) = t / scalars z

/-- With the quadratic scalar action and the split permutation action over `F`,
every locally liftable fixed class in the dual torus modulo scalars is trivial. -/
theorem mem_range_dualTorusScalar_of_isLocallyLiftable
    [FiniteDimensional F P] [Algebra.IsSeparable F P]
    (η : P →ₐ[F] Ω)
    (ε : Γ →* Multiplicative (ZMod 2)) (hε : IsLocallyConstant ε)
    (ρ : Γ →* MulAut T) (hρ : ∀ t : T, IsLocallyConstant fun s => ρ s t)
    (hscalar : ∀ (s : Γ) (z : ℂˣ), ρ s (scalars z) = scalars (quadraticAction ε s z))
    (hperm : ∀ (s : Ω ≃ₐ[F] Ω) (t : T) (θ : P →ₐ[F] Ω),
      ρ (s.restrictScalars K) t θ = t (s.symm.toAlgHom.comp θ))
    {t : T} (ht : IsLocallyLiftableDualTorusClass F ρ t) :
    t ∈ Set.range scalars := by
  let a (s : Γ) := (ρ s t / t) η
  have ha : IsLocallyConstant a := (hρ t).comp (fun u : T => (u / t) η)
  have haδ (s : Γ) : ρ s t = t * scalars (a s) := by
    obtain ⟨z, hz⟩ := ht.1 s
    have he : z = a s := congrFun hz η
    rw [← he, hz, mul_comm, div_mul_cancel]
  have hc : ∀ s u, a (s * u) = a s * quadraticAction ε s (a u) := by
    intro s u
    change (ρ (s * u) t / t) η = _
    rw [map_mul, MulAut.mul_apply, haδ u, map_mul, haδ s, hscalar]
    change (t η * a s * quadraticAction ε s (a u)) / t η = _
    rw [mul_assoc, mul_div_cancel_left]
  have hlocal (v : HeightOneSpectrum (𝓞 K)) (ι : Ω →ₐ[K] AlgebraicClosure (v.adicCompletion K)) :
      ∃ z : ℂˣ, ∀ g : AlgebraicClosure (v.adicCompletion K) ≃ₐ[v.adicCompletion K]
          AlgebraicClosure (v.adicCompletion K),
        let s := decompositionHom (v.adicCompletion K) ι g
        a s = z⁻¹ * quadraticAction ε s z := by
    obtain ⟨z, hz⟩ := ht.2 v ι
    refine ⟨z, fun g => ?_⟩
    let s := decompositionHom (v.adicCompletion K) ι g
    have he : ρ s (t / scalars z) = t / scalars z := hz g
    rw [map_div, haδ s, hscalar] at he
    have hη :
        t η * a s / quadraticAction ε s z = t η / z := congrFun he η
    calc
      a s = (t η * a s / quadraticAction ε s z) * (quadraticAction ε s z / t η) := by
        rw [div_mul_div_cancel, mul_div_cancel_left]
      _ = (t η / z) * (quadraticAction ε s z / t η) := by rw [hη]
      _ = z⁻¹ * quadraticAction ε s z := by rw [div_mul_div_cancel', div_eq_inv_mul]
  obtain ⟨z, hz⟩ := exists_global_coboundary_of_local_quadraticAction ε a hε ha hc hlocal
  let w := t / scalars z
  have hw (s : Γ) : ρ s w = w := by
    change ρ s (t / scalars z) = t / scalars z
    rw [map_div, haδ s, hscalar, hz, map_mul, map_inv]
    simp only [div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
  have hfixed (s : Ω ≃ₐ[F] Ω) (θ : P →ₐ[F] Ω) : w (s.toAlgHom.comp θ) = w θ := by
    have he := congrFun (hw (s.symm.restrictScalars K)) θ
    rwa [hperm, AlgEquiv.symm_symm] at he
  obtain ⟨b, hb⟩ := (mem_range_dualTorusScalar_iff η w).mpr hfixed
  refine ⟨b * z, ?_⟩
  rw [map_mul, hb, div_mul_cancel]

end Langlands.Shimura.KottwitzGlobal
