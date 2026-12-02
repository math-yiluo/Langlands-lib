import Langlands.Representation.Archimedean.GKModule
import Langlands.Representation.KFiniteDual
import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Finite-dimensional intertwiners and inflation of admissible representations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open Topology
open scoped Matrix

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- The subspace killed by every intertwiner from `η` to `ρ`. -/
abbrev intertwinerKernel (η : Representation ℂ G U) (ρ : Representation ℂ G V) : Submodule ℂ U :=
  CompactSplitting.annihilatorPart ρ η

/-- Admissibility gives a finite-dimensional intertwiner space from any finite-dimensional
representation with continuous coefficient functions. -/
theorem finiteDimensional_intertwiningMap_of_isAdmissible [FiniteDimensional ℂ U]
    (η : Representation ℂ G U) (ρ : Representation ℂ G V)
    (hη : ∀ (u : U) (ℓ : U →ₗ[ℂ] ℂ), Continuous fun g => ℓ (η g u))
    (hρ : IsAdmissibleGKModule ρ) : FiniteDimensional ℂ (η.IntertwiningMap ρ) := by
  let S : Subrepresentation η := ⊤
  let b := Module.finBasis ℂ S.toSubmodule
  let m := Module.finrank ℂ S.toSubmodule
  let τ := KFiniteDual.subMatrix S
  let j : (Fin m → ℂ) →ₗ[ℂ] U := S.toSubmodule.subtype.comp b.equivFun.symm.toLinearMap
  let : FiniteDimensional ℂ (gkIntertwiners ρ m τ) := hρ m τ (KFiniteDual.continuous_subMatrix hη S)
  have hj : Function.Surjective j := by
    intro u
    let us : S.toSubmodule := ⟨u, Submodule.mem_top⟩
    exact ⟨b.equivFun us, by simp [j, us]⟩
  let F : η.IntertwiningMap ρ →ₗ[ℂ] gkIntertwiners ρ m τ :=
    { toFun := fun T => ⟨T.toLinearMap.comp j, fun g x => by
        have hx : b.equivFun.symm (τ g *ᵥ x) = S.toRepresentation g (b.equivFun.symm x) :=
          KFiniteDual.equivFun_symm_coordRep S g x
        change T ((b.equivFun.symm (τ g *ᵥ x) : S.toSubmodule) : U) = ρ g (T (j x))
        rw [hx]
        exact Representation.IntertwiningMap.isIntertwining η ρ T g (j x)⟩
      map_add' := fun T T' => Subtype.ext (LinearMap.add_comp _ _ _)
      map_smul' := fun c T => Subtype.ext (LinearMap.smul_comp _ _ _) }
  refine Module.Finite.of_injective F fun A B h => Representation.IntertwiningMap.ext ?_
  apply LinearMap.ext
  intro u
  obtain ⟨x, rfl⟩ := hj u
  exact congrArg (fun T : gkIntertwiners ρ m τ => T.val x) h

/-- A finite continuous source on `G` has a finite-dimensional space of intertwiners into
an admissible representation inflated from a topological quotient group `H`. -/
theorem finiteDimensional_intertwiningMap_of_isQuotientMap [FiniteDimensional ℂ U]
    (φ : G →* H) (hφ : IsQuotientMap φ)
    (η : Representation ℂ G U) (ρ : Representation ℂ H V)
    (hη : ∀ (u : U) (ℓ : U →ₗ[ℂ] ℂ), Continuous fun g => ℓ (η g u))
    (hρ : IsAdmissibleGKModule ρ) : FiniteDimensional ℂ (η.IntertwiningMap (ρ.comp φ)) := by
  let P := intertwinerKernel η (ρ.comp φ)
  have hP (g : G) : P ≤ P.comap (η g) := by
    intro u hu
    change η g u ∈ P
    apply (CompactSplitting.mem_annihilatorPart_iff _ _ _).mpr
    intro T
    rw [T.isIntertwining, (CompactSplitting.mem_annihilatorPart_iff _ _ _).mp hu T, map_zero]
  let ηq := η.quotient P hP
  let : Representation.IsTrivial (ηq.comp φ.ker.subtype) := ⟨fun g => by
    apply LinearMap.ext
    intro a
    obtain ⟨u, rfl⟩ := P.mkQ_surjective a
    change (Submodule.Quotient.mk (η g.val u) : U ⧸ P) = Submodule.Quotient.mk u
    apply (Submodule.Quotient.eq P).mpr
    apply (CompactSplitting.mem_annihilatorPart_iff _ _ _).mpr
    intro T
    have hg : φ g.val = 1 := g.property
    simp only [map_sub, T.isIntertwining, MonoidHom.comp_apply, hg, map_one, Module.End.one_apply,
      sub_self]⟩
  let e := QuotientGroup.liftEquiv φ.ker hφ.surjective rfl
  let ψ : Representation ℂ H (U ⧸ P) := (ηq.ofQuotient φ.ker).comp e.symm.toMonoidHom
  have hψ (g : G) : ψ (φ g) = ηq g := by
    have hg : e (g : G ⧸ φ.ker) = φ g := QuotientGroup.liftEquiv_coe _ _ _ _
    change ηq.ofQuotient φ.ker (e.symm (φ g)) = ηq g
    rw [← hg, MulEquiv.symm_apply_apply]
    rfl
  have hψcont (a : U ⧸ P) (ℓ : (U ⧸ P) →ₗ[ℂ] ℂ) : Continuous fun h => ℓ (ψ h a) := by
    obtain ⟨u, rfl⟩ := P.mkQ_surjective a
    apply hφ.continuous_iff.mpr
    change Continuous fun g => ℓ (ψ (φ g) (P.mkQ u))
    simp_rw [hψ]
    exact hη u (ℓ.comp P.mkQ)
  let : FiniteDimensional ℂ (ψ.IntertwiningMap ρ) :=
    finiteDimensional_intertwiningMap_of_isAdmissible ψ ρ hψcont hρ
  let F : η.IntertwiningMap (ρ.comp φ) →ₗ[ℂ] ψ.IntertwiningMap ρ :=
    { toFun := fun T =>
        { toLinearMap := P.liftQ T.toLinearMap (fun _ hu => (CompactSplitting.mem_annihilatorPart_iff _ _ _).mp hu T)
          isIntertwining' := fun h => LinearMap.ext fun a => by
            obtain ⟨g, rfl⟩ := hφ.surjective h
            obtain ⟨u, rfl⟩ := P.mkQ_surjective a
            simp only [LinearMap.comp_apply, hψ]
            change T (η g u) = (ρ.comp φ) g (T u)
            exact Representation.IntertwiningMap.isIntertwining η (ρ.comp φ) T g u }
      map_add' := fun T T' => Representation.IntertwiningMap.ext <| LinearMap.ext fun a => by
        obtain ⟨u, rfl⟩ := P.mkQ_surjective a
        rfl
      map_smul' := fun c T => Representation.IntertwiningMap.ext <| LinearMap.ext fun a => by
        obtain ⟨u, rfl⟩ := P.mkQ_surjective a
        rfl }
  refine Module.Finite.of_injective F fun A B h => Representation.IntertwiningMap.ext ?_
  exact LinearMap.ext fun u => congrArg (fun T : ψ.IntertwiningMap ρ => T (P.mkQ u)) h

end Langlands.Archimedean
