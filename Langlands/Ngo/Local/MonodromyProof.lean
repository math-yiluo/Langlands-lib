import Langlands.Ngo.Local.Monodromy
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-! # Continuity and change of point for orbit monodromy -/

set_option autoImplicit false

universe u v w z t s

namespace Langlands.Ngo.Local

section Orbit

variable {F : Type u} [Field F] {Ω : Type v} [Field Ω] [Algebra F Ω]
  {K : Type w} [Field K] [Algebra K Ω] {A : Type z} [CommRing A] [Algebra K A]
  {W : Type t} [Group W] {ρ : W →* (A →ₐ[K] A)} {x : A →ₐ[K] Ω}

/-- The kernel is a closed subgroup of finite index, even if the coordinate
algebra is not finitely generated. -/
theorem isOpen_ker_monodromy [Algebra.IsIntegral F Ω] [Finite W] (h : HasFreeOrbit F ρ x) :
    IsOpen ((monodromy F ρ x h).ker : Set Gal(Ω/F)) := by
  apply Subgroup.isOpen_of_isClosed_of_finiteIndex
  have heq : ((monodromy F ρ x h).ker : Set Gal(Ω/F)) =
      ⋂ a : A, (MulAction.stabilizer Gal(Ω/F) (x a) : Set Gal(Ω/F)) := by
    ext σ
    rw [Set.mem_iInter]
    exact mem_ker_monodromy_iff F ρ x h σ
  rw [heq]
  exact isClosed_iInter fun a =>
    Subgroup.isClosed_of_isOpen _ (stabilizer_isOpen_of_isIntegral (x a))

/-- Precomposition by `ρ g` changes the orbit equation by conjugation. -/
theorem HasFreeOrbit.comp_iff (h : HasFreeOrbit F ρ x) (g : W) (σ : Gal(Ω/F)) (w : W) :
    (∀ a : A, σ (x.comp (ρ g) a) = x.comp (ρ g) (ρ w a)) ↔
      w = g⁻¹ * monodromy F ρ x h σ * g := by
  rw [mul_assoc, eq_inv_mul_iff_mul_eq]
  constructor
  · intro hw
    rw [← mul_inv_eq_iff_eq_mul]
    apply (h σ).choose_spec.2
    intro a
    simpa only [AlgHom.comp_apply, ← AlgHom.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, AlgHom.one_apply, mul_assoc] using hw (ρ g⁻¹ a)
  · intro hw a
    rw [AlgHom.comp_apply, AlgHom.comp_apply, monodromy_spec F ρ x h σ,
      ← AlgHom.mul_apply, ← AlgHom.mul_apply, ← map_mul, ← map_mul, hw]

/-- A different point of the orbit still has the unique orbit property. -/
theorem HasFreeOrbit.comp (h : HasFreeOrbit F ρ x) (g : W) :
    HasFreeOrbit F ρ (x.comp (ρ g)) := by
  intro σ
  exact ⟨_, (h.comp_iff g σ _).2 rfl, fun w hw => (h.comp_iff g σ w).1 hw⟩

theorem monodromy_comp (h : HasFreeOrbit F ρ x) (g : W) (σ : Gal(Ω/F)) :
    monodromy F ρ (x.comp (ρ g)) (h.comp g) σ = g⁻¹ * monodromy F ρ x h σ * g :=
  (h.comp_iff g σ _).1 (monodromy_spec F ρ _ (h.comp g) σ)

end Orbit

section Conductor

variable {W : Type t} [Group W] {Γ : Type u} [Group Γ]
  {K : Type w} [Field K] {V : Type s} [AddCommGroup V] [Module K V]
  (τ : W →* (V ≃ₗ[K] V))

theorem mem_fixedSpace_range_iff (π : Γ →* W) (v : V) :
    v ∈ fixedSpace τ π.range ↔ ∀ σ : Γ, τ (π σ) v = v := by
  constructor
  · exact fun hv σ => hv _ ⟨σ, rfl⟩
  · rintro hv _ ⟨σ, rfl⟩
    exact hv σ

/-- The action of `g` takes the new fixed space isomorphically onto the old one. -/
theorem fixedSpace_range_conj {π π' : Γ →* W} (g : W)
    (hc : ∀ σ, π' σ = g⁻¹ * π σ * g) :
    fixedSpace τ π'.range = (fixedSpace τ π.range).comap (τ g).toLinearMap := by
  ext v
  rw [mem_fixedSpace_range_iff, Submodule.mem_comap, mem_fixedSpace_range_iff]
  apply forall_congr'
  intro σ
  rw [← (τ g).injective.eq_iff, ← LinearEquiv.mul_apply, ← map_mul, hc,
    ← mul_assoc g, mul_inv_cancel_left, map_mul, LinearEquiv.mul_apply]
  rfl

/-- Fixing the generator puts every integral power in the vector stabilizer. -/
theorem fixedSpace_zpowers (w : W) :
    fixedSpace τ (Subgroup.zpowers w) = LinearMap.fixedSubmodule (τ w).toLinearMap := by
  ext v
  rw [LinearMap.mem_fixedSubmodule_iff]
  constructor
  · exact fun hv => hv w (Subgroup.mem_zpowers w)
  · intro hv
    have hle : Subgroup.zpowers w ≤ (MulAction.stabilizer (V ≃ₗ[K] V) v).comap τ :=
      Subgroup.zpowers_le.mpr hv
    exact fun _ hw => hle hw

end Conductor

/-- The orbit homomorphism has open kernel, its conductor is independent of the
point in the orbit, and a generator of its image computes the fixed space. -/
theorem monodromyConductor : MonodromyConductorStatement.{u, v, w, z, t, s} := by
  intro F _ Ω _ _ _ K _ _ A _ _ W _ _ ρ x h V _ _ _ τ
  refine ⟨isOpen_ker_monodromy h, ?_, ?_⟩
  · intro g
    refine ⟨h.comp g, monodromy_comp h g, ?_⟩
    unfold conductor
    rw [fixedSpace_range_conj τ g (monodromy_comp h g),
      ((τ g).ofSubmodule' (fixedSpace τ (monodromy F ρ x h).range)).finrank_eq]
  · intro w hw
    have heq := hw ▸ fixedSpace_zpowers τ w
    exact ⟨heq, by unfold conductor generatorConductor; rw [heq]⟩

end Langlands.Ngo.Local
