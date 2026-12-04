import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Classification.ConstituentAutomorphismTransport

/-! # Transport between root-subset and block-shape covered Levis -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (I : Finset (Fin (r - 1)))

/-- The comparison of covered Levis does not move the underlying element of the cover. -/
theorem kpShapeLeviEquiv_coe {B : BlockShape r} (hB : kpRootShape r I = B)
    (x : kpStandardLevi σ I) :
    letI := D.topology
    ((kpShapeLeviEquiv σ D I hB x : leviPreimage B σ) : σ.Extension) = x := by
  subst hB
  rfl

theorem kpShapeLeviEquiv_symm_coe {B : BlockShape r} (hB : kpRootShape r I = B)
    (x : leviPreimage B σ) :
    letI := D.topology
    (((kpShapeLeviEquiv σ D I hB).symm x : kpStandardLevi σ I) : σ.Extension) = x := by
  subst hB
  rfl

/-- Conjugating the pullback of a representation of the block-shape covered Levi agrees with
pulling back its conjugate. -/
theorem conjugation_pullback_kpShapeLeviEquiv_apply {B : BlockShape r}
    (hB : kpRootShape r I = B)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (leviPreimage B σ)) (g : σ.Extension)
    (h₁ : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (h₂ : ∀ x : σ.Extension, x ∈ leviPreimage B σ ↔ g⁻¹ * x * g ∈ leviPreimage B σ)
    (x : kpStandardLevi σ I) (v : X) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ((conjugationFunctor g h₁).obj
        (SmoothRep.pullback (kpShapeLeviEquiv σ D I hB) X)).representation x v =
      ((conjugationFunctor g h₂).obj X).representation (kpShapeLeviEquiv σ D I hB x) v := by
  subst hB
  rfl

section Generic

variable {G H : Type*} [Group G] [Group H] {V W : Type u} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ G V} {π : Representation ℂ G W}

/-- Pullback along an isomorphism of groups preserves a strong socle. -/
theorem _root_.Langlands.Classification.IsIrreducibleSocle.comp_groupMulEquiv
    (h : Classification.IsIrreducibleSocle ρ π) (e : H ≃* G) :
    Classification.IsIrreducibleSocle (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom) := by
  obtain ⟨hi, j, hj, hu⟩ := h
  let jθ : Representation.IntertwiningMap (π.comp e.toMonoidHom) (ρ.comp e.toMonoidHom) :=
    ⟨j.toLinearMap, fun g => j.isIntertwining' (e g)⟩
  refine ⟨(CuspidalSupport.isIrreducible_comp_mulEquiv_iff π e).mpr hi, jθ, hj, ?_⟩
  intro W' _ _ π' hi' j' hj'
  let j₀ : Representation.IntertwiningMap (π'.comp e.symm.toMonoidHom) ρ :=
    ⟨j'.toLinearMap, fun g => by
      have hg := j'.isIntertwining' (e.symm g)
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] using hg⟩
  exact hu W' (π'.comp e.symm.toMonoidHom)
    ((CuspidalSupport.isIrreducible_comp_mulEquiv_iff π' e.symm).mpr hi') j₀ hj'

/-- An equivalence of pullbacks along an isomorphism of groups is an equivalence of the original
representations. -/
def equivOfCompMulEquiv (e : H ≃* G)
    (φ : Representation.Equiv (ρ.comp e.toMonoidHom) (π.comp e.toMonoidHom)) :
    ρ.Equiv π :=
  Representation.Equiv.mk φ.toLinearEquiv fun g => by
    ext v
    have hg := LinearMap.congr_fun (φ.toIntertwiningMap.isIntertwining' (e.symm g)) v
    simp only [LinearMap.comp_apply, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply] at hg
    exact hg

end Generic

end Langlands.KazhdanPatterson
