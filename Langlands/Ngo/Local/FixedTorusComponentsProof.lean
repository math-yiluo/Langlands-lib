import Langlands.Ngo.Local.FixedTorusComponents
import Langlands.GroupScheme.Torus.DiagonalizableSmoothConnectedCriteriaProof
import Mathlib.RingTheory.Spectrum.Prime.Noetherian
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Torsion detects the component of an invariant torus point -/

noncomputable section

namespace Langlands.Ngo.Local

open Multiplicative Representation Langlands.GroupScheme.Diagonalizable

universe u v

variable {K M N : Type u} [Field K] [AddCommGroup M] [AddCommGroup N]

/-- Restriction of characters is induced by the group algebra homomorphism. -/
theorem diagonalPoint_comap (f : N →+ M) (χ : Multiplicative M →* Kˣ) :
    PrimeSpectrum.comap (AddMonoidAlgebra.mapDomainRingHom K f) (diagonalPoint χ) =
      diagonalPoint (χ.comp f.toMultiplicative) := by
  let eval {A : Type u} [AddCommGroup A] (ψ : Multiplicative A →* Kˣ) :=
    (AddMonoidAlgebra.lift K K A ((Units.coeHom K).comp ψ)).toRingHom
  have he : (eval χ).comp (AddMonoidAlgebra.mapDomainRingHom K f) =
      eval (χ.comp f.toMultiplicative) := by
    apply AddMonoidAlgebra.ringHom_ext <;> intro a <;>
      simp [eval, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  apply PrimeSpectrum.ext
  change RingHom.ker ((eval χ).comp (AddMonoidAlgebra.mapDomainRingHom K f)) = _
  rw [he]
  rfl

private theorem diagonalPoint_eq_one {χ : Multiplicative M →* Kˣ}
    (h : diagonalPoint χ = diagonalPoint (1 : Multiplicative M →* Kˣ)) (m : M) :
    χ (ofAdd m) = 1 := by
  have hmem (ψ : Multiplicative M →* Kˣ) :
      AddMonoidAlgebra.single m (1 : K) - 1 ∈ (diagonalPoint ψ).asIdeal ↔ ψ (ofAdd m) = 1 := by
    change _ ∈ RingHom.ker
      (AddMonoidAlgebra.lift K K M ((Units.coeHom K).comp ψ)).toRingHom ↔ _
    rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]
    change (AddMonoidAlgebra.lift K K M ((Units.coeHom K).comp ψ))
      (AddMonoidAlgebra.single m 1) = 1 ↔ _
    rw [AddMonoidAlgebra.lift_single, one_smul]
    exact ⟨fun he => Units.ext he, fun he => congrArg Units.val he⟩
  rw [← hmem, h, hmem]
  rfl

variable [Module.Finite ℤ M]

private theorem neutral_kills_torsion {χ : Multiplicative M →* Kˣ}
    (h : diagonalPoint χ ∈ connectedComponent (diagonalPoint (1 : Multiplicative M →* Kˣ)))
    (m : M) (hm : IsOfFinAddOrder m) : χ (ofAdd m) = 1 := by
  let T := Submodule.torsion ℤ M
  have : Finite T := Module.finite_of_fg_torsion T Submodule.torsion_isTorsion
  have : IsArtinianRing (AddMonoidAlgebra K T) := IsArtinianRing.of_finite K _
  have he := (PrimeSpectrum.continuous_comap
    (AddMonoidAlgebra.mapDomainRingHom K T.subtype.toAddMonoidHom)).mapsTo_connectedComponent _ h
  rw [connectedComponent_eq_singleton, Set.mem_singleton_iff, diagonalPoint_comap,
    diagonalPoint_comap] at he
  have hm' : m ∈ T := by
    change m ∈ (Submodule.torsion ℤ M).toAddSubgroup
    rwa [Submodule.torsion_int, AddCommGroup.mem_torsion]
  exact diagonalPoint_eq_one he ⟨m, hm'⟩

private theorem neutral_of_kills_torsion {χ : Multiplicative M →* Kˣ}
    (h : ∀ m, IsOfFinAddOrder m → χ (ofAdd m) = 1) :
    diagonalPoint χ ∈ connectedComponent (diagonalPoint (1 : Multiplicative M →* Kˣ)) := by
  let T := Submodule.torsion ℤ M
  let φ := (MonoidHom.toAdditiveRight χ).toIntLinearMap
  have hT : T ≤ LinearMap.ker φ := by
    intro m hm
    change m ∈ (Submodule.torsion ℤ M).toAddSubgroup at hm
    rw [Submodule.torsion_int, AddCommGroup.mem_torsion] at hm
    exact congrArg Additive.ofMul (h m hm)
  let ψ := AddMonoidHom.toMultiplicativeLeft (T.liftQ φ hT).toAddMonoidHom
  have : AddGroup.FG (M ⧸ T) := Module.Finite.iff_addGroup_fg.mp inferInstance
  have : ConnectedSpace (PrimeSpectrum (AddMonoidAlgebra K (M ⧸ T))) :=
    ((diagonalizableSmoothConnectedCriteria K (ringExpChar K) (M ⧸ T)).2.2.mpr inferInstance).2
  have hc : diagonalPoint ψ ∈ connectedComponent
      (diagonalPoint (1 : Multiplicative (M ⧸ T) →* Kˣ)) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  have hr := (PrimeSpectrum.continuous_comap
    (AddMonoidAlgebra.mapDomainRingHom K T.mkQ.toAddMonoidHom)).mapsTo_connectedComponent _ hc
  rw [diagonalPoint_comap, diagonalPoint_comap] at hr
  exact hr

/-- A field-valued point lies in the neutral component exactly when it kills torsion. -/
theorem diagonalPoint_neutral_iff (χ : Multiplicative M →* Kˣ) :
    diagonalPoint χ ∈ connectedComponent (diagonalPoint (1 : Multiplicative M →* Kˣ)) ↔
      ∀ m, IsOfFinAddOrder m → χ (ofAdd m) = 1 :=
  ⟨neutral_kills_torsion, neutral_of_kills_torsion⟩

theorem fixedTorusComponents : FixedTorusComponentsStatement.{u,v} := by
  intro K _
  refine ⟨fun χ => diagonalPoint_neutral_iff χ, ?_⟩
  intro I _ X _ _ ρ χ
  have : Module.Finite ℤ ρ.Coinvariants := Module.Finite.of_surjective
    (Coinvariants.mk ρ) (Coinvariants.mk_surjective ρ)
  unfold fixedTorusSpecPoint
  rw [map_one, diagonalPoint_neutral_iff]
  have htor (x : X) : IsOfFinAddOrder (Coinvariants.mk ρ x) ↔
      ∃ n : ℕ, 0 < n ∧ n • x ∈ Coinvariants.ker ρ := by
    simp only [isOfFinAddOrder_iff_nsmul_eq_zero, ← Coinvariants.mk_eq_zero, map_nsmul]
  constructor
  · intro h x hx
    exact h _ ((htor x).mpr hx)
  · intro h m hm
    obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective ρ m
    exact h x ((htor x).mp hm)

end Langlands.Ngo.Local
