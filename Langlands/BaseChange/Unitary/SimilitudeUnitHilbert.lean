import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

/-! # Hilbert 90 for unit cocycles factoring through a finite Galois group -/

noncomputable section

set_option autoImplicit false

open groupCohomology

namespace Langlands.BaseChange.Unitary

variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

/-- A unit fixed by the Galois group comes from the ground field. -/
theorem exists_unit_of_galois_fixed [IsGalois E Ω] (x : Ωˣ)
    (hx : ∀ s : Ω ≃ₐ[E] Ω, s (x : Ω) = x) :
    ∃ a : Eˣ, algebraMap E Ω a = (x : Ω) := by
  obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hx
  have hn : a ≠ 0 := by
    intro h
    rw [h, map_zero] at ha
    exact x.ne_zero ha.symm
  exact ⟨Units.mk0 a hn, ha⟩

variable {N : Type} [Field N] [Algebra E N] [Algebra N Ω] [IsScalarTower E N Ω]
  [Normal E N]

/-- Kernel membership for restriction, expressed by changing the base of an automorphism. -/
theorem exists_restrictScalars_of_restrictNormal_eq_one {s : Ω ≃ₐ[E] Ω}
    (hs : s.restrictNormal N = 1) : ∃ t : Ω ≃ₐ[N] Ω, t.restrictScalars E = s := by
  let t : Ω ≃ₐ[N] Ω :=
    { s.toRingEquiv with
      commutes' := fun x => (s.restrictNormal_commutes N x).symm.trans
        (by rw [hs]; rfl) }
  exact ⟨t, rfl⟩

theorem restrictNormal_restrictScalars_eq_one (t : Ω ≃ₐ[N] Ω) :
    (t.restrictScalars E).restrictNormal N = 1 := by
  ext a
  apply (algebraMap N Ω).injective
  rw [AlgEquiv.restrictNormal_commutes]
  exact t.commutes a

set_option maxHeartbeats 450000 in
/-- A multiplicative cocycle on a Galois group which depends only on restriction
to a finite normal subextension is a coboundary. -/
theorem exists_unit_coboundary_of_restriction [IsGalois E Ω] [FiniteDimensional E N]
    (z : (Ω ≃ₐ[E] Ω) → Ωˣ)
    (hz : ∀ s t, (z (s * t) : Ω) = s (z t : Ω) * (z s : Ω))
    (hN : ∀ s t, s.restrictNormal N = t.restrictNormal N → z s = z t) :
    ∃ b : Ωˣ, ∀ s : Ω ≃ₐ[E] Ω, s (b : Ω) = (z s : Ω) * (b : Ω) := by
  let : IsGalois N Ω := IsGalois.tower_top_of_isGalois E N Ω
  let π : (Ω ≃ₐ[E] Ω) →* (N ≃ₐ[E] N) := AlgEquiv.restrictNormalHom N
  have h1 : (z 1 : Ω) = 1 := by
    have h := hz 1 1
    rw [one_mul, AlgEquiv.one_apply] at h
    exact (mul_left_cancel₀ (z 1).ne_zero ((mul_one _).trans h)).symm
  have hfix (s : Ω ≃ₐ[E] Ω) (t : Ω ≃ₐ[N] Ω) : t (z s : Ω) = z s := by
    let r := t.restrictScalars E
    have hr : π r = 1 := restrictNormal_restrictScalars_eq_one t
    have h : z (r * s) = z s := hN _ _ (show π (r * s) = π s by rw [map_mul, hr, one_mul])
    have he := hz r s
    rw [h, hN r 1 (show π r = π 1 by rw [hr, map_one]), h1, mul_one] at he
    exact he.symm
  choose a ha using fun s => exists_unit_of_galois_fixed (z s) (hfix s)
  have hπ : Function.Surjective π := AlgEquiv.restrictNormalHom_surjective (F := E) (K₁ := N) (E := Ω)
  choose S hS using (show Function.Surjective π from hπ)
  let f (s : N ≃ₐ[E] N) := a (S s)
  have hf (s : Ω ≃ₐ[E] Ω) : algebraMap N Ω (f (π s)) = (z s : Ω) :=
    (ha _).trans (congrArg Units.val (hN _ _ (hS (π s))))
  have hc : IsMulCocycle₁ f := by
    intro s t
    obtain ⟨s, rfl⟩ := hπ s
    obtain ⟨t, rfl⟩ := hπ t
    apply Units.ext
    apply (algebraMap N Ω).injective
    change algebraMap N Ω (f (π s * π t)) = algebraMap N Ω (π s (f (π t) : N) * (f (π s) : N))
    rw [← map_mul, hf, map_mul, show ∀ a, algebraMap N Ω (π s a) = s (algebraMap N Ω a) from
      s.restrictNormal_commutes N, hf, hf, hz]
  obtain ⟨b, hb⟩ := isMulCoboundary₁_of_isMulCocycle₁_of_aut_to_units f hc
  refine ⟨Units.map (algebraMap N Ω) b, fun s => ?_⟩
  have he := congrArg (fun u : Nˣ => algebraMap N Ω u) ((div_eq_iff_eq_mul).mp (hb (π s)))
  change algebraMap N Ω (s.restrictNormal N (b : N)) =
    algebraMap N Ω ((f (π s) : N) * (b : N)) at he
  rw [AlgEquiv.restrictNormal_commutes, map_mul, hf] at he
  exact he

end Langlands.BaseChange.Unitary
