import Langlands.Shimura.Unitary.CanonicalL2Automorphism
import Langlands.Representation.Unitary.IrreducibleIntertwining

/-! # Transport of a common archimedean constituent -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.HarrisClozel

open Langlands.Analysis

private theorem isIrreducibleSubrepresentation_of_isClosedIrreducible
    {G H : Type} [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ρ : Representation ℂ G H} {W : Subrepresentation ρ} (hW : IsClosedIrreducible W) :
    IsIrreducibleSubrepresentation ρ W.toSubmodule :=
  ⟨hW.2.1, hW.1, fun g _ hx => W.apply_mem_toSubmodule g hx,
    fun S hS hc hi => hW.2.2 ⟨S, fun g _ hx => hi g _ hx⟩ hS hc⟩

/-- An irreducible constituent in one factor of an irreducible unitary representation
of a commuting product is stable under every twist realized on the ambient space. -/
theorem exists_isometric_constituent_equiv_comp
    {G J K H : Type} [Group G] [Group J] [Group K]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : Representation ℂ G H) (hπ : ∀ g x, ‖π g x‖ = ‖x‖)
    (hirr : IsIrreducibleSubrepresentation π ⊤)
    (i : J →* G) (j : K →* G) (hcomm : ∀ g k, i g * j k = j k * i g)
    (hprod : ∀ g : G, ∃ x y, g = i x * j y)
    (ψ : J ≃* J) (L : H ≃ₗᵢ[ℂ] H)
    (hL : ∀ g x, L (π (i g) x) = π (i (ψ g)) (L x))
    (W : Subrepresentation (π.comp i)) (hW : IsClosedIrreducible W) :
    ∃ B : Representation.Equiv W.toRepresentation (W.toRepresentation.comp ψ.toMonoidHom),
      Isometry B := by
  have hL' (g : J) (x : H) : L ((π.comp i) (ψ.symm g) x) = (π.comp i) g (L x) := by
    change L (π (i (ψ.symm g)) x) = π (i g) (L x)
    rw [hL, ψ.apply_symm_apply]
  let W' := Subrepresentation.mapIsometry ψ.symm L hL' W
  let E := mapIsometryEquiv ψ.symm L hL' W
  have hE : Isometry E := isometry_mapIsometryEquiv ψ.symm L hL' W
  have hW' : IsClosedIrreducible W' := isClosedIrreducible_mapIsometry ψ.symm L hL' hW
  obtain ⟨C, hC⟩ := exists_linearIsometryEquiv_of_le_of_commute π hπ hirr i j hcomm hprod
    (le_top (a := W'.toSubmodule)) (le_top (a := W.toSubmodule))
    (isIrreducibleSubrepresentation_of_isClosedIrreducible hW')
    (isIrreducibleSubrepresentation_of_isClosedIrreducible hW)
  have hC' (g : J) (x : W'.toSubmodule) : C (W'.toRepresentation g x) =
      W.toRepresentation g (C x) := Subtype.ext (hC g x _ rfl)
  let B : Representation.Equiv W.toRepresentation (W.toRepresentation.comp ψ.toMonoidHom) :=
    Representation.Equiv.mk (E.toLinearEquiv.trans C.toLinearEquiv) (fun g =>
      LinearMap.ext fun x => by
        change C (E (W.toRepresentation g x)) = W.toRepresentation (ψ g) (C (E x))
        have h : E (W.toRepresentation g x) = W'.toRepresentation (ψ g) (E x) :=
          Subtype.ext (hL g x)
        rw [h, hC'])
  exact ⟨B, C.isometry.comp hE⟩

private theorem isClosedIrreducible_top_comp
    {J I H : Type} [Group J] [Group I] [NormedAddCommGroup H] [NormedSpace ℂ H]
    {ρ : Representation ℂ J H} (W : Subrepresentation ρ) (hW : IsClosedIrreducible W)
    (e : I ≃* J) :
    IsClosedIrreducible (⊤ : Subrepresentation (W.toRepresentation.comp e.toMonoidHom)) := by
  let X := W.toSubmodule
  let : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hW.1
  refine ⟨top_ne_bot, isClosed_univ, ?_⟩
  intro V _ hV
  let V' : Subrepresentation ρ :=
    { toSubmodule := V.toSubmodule.map X.subtype
      apply_mem_toSubmodule := by
        intro g
        obtain ⟨g, rfl⟩ := e.surjective g
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨W.toRepresentation (e g) x, V.apply_mem_toSubmodule g hx, rfl⟩ }
  have hmap : V'.toSubmodule ≤ W.toSubmodule := Submodule.map_subtype_le _ _
  have hc : IsClosed (V'.toSubmodule : Set H) := by
    change IsClosed (X.subtype '' (V.toSubmodule : Set X))
    exact hW.2.1.isClosedEmbedding_subtypeVal.isClosedMap _ hV
  have hinj : Function.Injective (Submodule.map X.subtype) :=
    Submodule.map_injective_of_injective Subtype.val_injective
  rcases hW.2.2 V' hmap hc with h0 | htop
  · left
    apply hinj
    rw [Submodule.map_bot]
    exact h0
  · right
    apply hinj
    change V'.toSubmodule = Submodule.map X.subtype ⊤
    rw [Submodule.map_top, Submodule.range_subtype]
    exact htop

/-- A common closed irreducible Hilbert constituent of two actions of the same group. -/
def CommonIsometricConstituent {I V V' : Type} [Group I]
    [AddCommGroup V] [Module ℂ V] [PseudoMetricSpace V]
    [AddCommGroup V'] [Module ℂ V'] [PseudoMetricSpace V']
    (τ : Representation ℂ I V) (τ' : Representation ℂ I V') : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : NormedSpace ℂ H) (_ : CompleteSpace H)
    (σ : Representation ℂ I H), IsClosedIrreducible (⊤ : Subrepresentation σ) ∧
    ∃ f : σ.IntertwiningMap τ, ∃ f' : σ.IntertwiningMap τ', Isometry f ∧ Isometry f'

/-- Transfer an infinite constituent through its chart, twisting its embedding in the
original summand to give an isometric embedding in the transported summand. -/
theorem commonIsometricConstituent_of_equiv_comp
    {G I J H V V' : Type} [Group G] [Group I] [Group J]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    [AddCommGroup V] [Module ℂ V] [PseudoMetricSpace V]
    [AddCommGroup V'] [Module ℂ V'] [PseudoMetricSpace V']
    {τ : Representation ℂ G V} {τ' : Representation ℂ G V'}
    {ρ : Representation ℂ J H}
    (i : I →* G) (θ : G ≃* G) (θInf : I ≃* I) (hθ : ∀ g, θ (i g) = i (θInf g))
    (e : I ≃* J) (ψ : J ≃* J) (hψ : ∀ g, ψ (e g) = e (θInf g))
    (W : Subrepresentation ρ) (hW : IsClosedIrreducible W)
    (f : W.toRepresentation.IntertwiningMap (τ.comp (i.comp e.symm.toMonoidHom)))
    (hf : Isometry f)
    (B : Representation.Equiv W.toRepresentation (W.toRepresentation.comp ψ.toMonoidHom))
    (hB : Isometry B) (U : Representation.Equiv (τ.comp θ.toMonoidHom) τ')
    (hU : Isometry U) : CommonIsometricConstituent (τ.comp i) (τ'.comp i) := by
  let σ : Representation ℂ I W.toSubmodule := W.toRepresentation.comp e.toMonoidHom
  let : CompleteSpace W.toSubmodule := hW.2.1.completeSpace_coe
  have hf' (g : I) (x : W.toSubmodule) : f (σ g x) = τ (i g) (f x) := by
    have h := LinearMap.congr_fun (f.isIntertwining' (e g)) x
    change f (σ g x) = τ (i (e.symm (e g))) (f x) at h
    rwa [e.symm_apply_apply] at h
  let f₀ : σ.IntertwiningMap (τ.comp i) :=
    { toLinearMap := f.toLinearMap
      isIntertwining' := fun g => LinearMap.ext (hf' g) }
  let f₁ : σ.IntertwiningMap (τ'.comp i) :=
    { toLinearMap := U.toLinearEquiv.toLinearMap.comp (f.toLinearMap.comp B.toLinearEquiv.toLinearMap)
      isIntertwining' := fun g => LinearMap.ext fun x => by
        change U (f (B (σ g x))) = τ' (i g) (U (f (B x)))
        have h := LinearMap.congr_fun (B.isIntertwining' (e g)) x
        change B (σ g x) = W.toRepresentation (ψ (e g)) (B x) at h
        rw [hψ] at h
        calc
          _ = U (f (σ (θInf g) (B x))) := congrArg (fun y => U (f y)) h
          _ = U (τ (θ (i g)) (f (B x))) := by rw [hf', hθ]
          _ = _ := LinearMap.congr_fun (U.isIntertwining' (i g)) (f (B x)) }
  exact ⟨W.toSubmodule, inferInstance, inferInstance, inferInstance, σ,
    isClosedIrreducible_top_comp W hW e, f₀, f₁, hf, hU.comp (hf.comp hB)⟩

end Langlands.Shimura.HarrisClozel
