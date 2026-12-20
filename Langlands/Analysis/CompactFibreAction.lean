import Langlands.Analysis.CompactInductionAction

/-! # Commuting actions on the fibres of compact induction -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped InnerProductSpace NNReal
open MeasureTheory MeasureTheory.Measure Topology

namespace Langlands.Analysis
open Langlands.Archimedean

variable {G F D : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {P K : Subgroup G} [CompactSpace K] (ν : Measure K) [IsHaarMeasure ν]
  (τ : ContRepresentation ℂ (P ⊓ K : Subgroup G) F)
  [Group D] (σ : D →* F →L[ℂ] F) (hσ : ∀ d k, σ d ∘L τ k = τ k ∘L σ d)

private local instance : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology (K : Set G))
private local instance : BorelSpace K := inferInstanceAs (BorelSpace (K : Set G))

local notation "Sec" => τ.coindV (subgroupInclusionHom inf_le_right)
local notation "H" => compactInductionSpace ν τ

private def onSection (d : D) (w : Sec) : Sec :=
  ⟨⟨fun x => σ d (w.val x), (σ d).continuous.comp w.val.continuous⟩, by
    apply (τ.mem_coindV _ _).mpr
    intro k x
    change σ d (w.val (subgroupInclusionHom inf_le_right k * x)) = τ k (σ d (w.val x))
    rw [(τ.mem_coindV _ _).mp w.property]
    exact DFunLike.congr_fun (hσ d k) (w.val x)⟩

omit [IsTopologicalGroup G] [T2Space G] in
private theorem onSection_eq (d : D) (w : Sec) :
    (σ d).compLpL 2 ν (compactSectionVector ν τ w).val =
      (compactSectionVector ν τ (onSection τ σ hσ d w)).val := by
  apply Lp.ext
  filter_upwards [(σ d).coeFn_compLpL (compactSectionVector ν τ w).val,
    compactSectionVector_ae ν τ w, compactSectionVector_ae ν τ (onSection τ σ hσ d w)]
    with k hk hw hdk
  rw [hk, hw, hdk]
  rfl

omit [IsTopologicalGroup G] [T2Space G] in
include hσ in
private theorem preservesSpace (d : D) (x : H) : (σ d).compLpL 2 ν x.val ∈ H := by
  refine (compactSectionVector_dense ν τ).induction ?_
    ((Submodule.isClosed_topologicalClosure _).preimage
      (((σ d).compLpL 2 ν).continuous.comp continuous_subtype_val)) x
  rintro _ ⟨w,rfl⟩
  rw [onSection_eq ν τ σ hσ]
  exact Subtype.property _

/-- A second group acts on the same compact realization by acting on each
fibre, provided its operators commute with the compact covariance. -/
def compactFibreAction : D →* H →L[ℂ] H where
  toFun d := (((σ d).compLpL 2 ν).comp (H).subtypeL).codRestrict H (preservesSpace ν τ σ hσ d)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [(σ 1).coeFn_compLpL w.val] with k hk
    change ((σ 1).compLpL 2 ν w.val) k = w.val k
    rw [hk, map_one]
    rfl
  map_mul' d e := by
    apply ContinuousLinearMap.ext
    intro w
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [(σ (d * e)).coeFn_compLpL w.val, (σ e).coeFn_compLpL w.val,
      (σ d).coeFn_compLpL ((σ e).compLpL 2 ν w.val)] with k hde he hd
    change ((σ (d * e)).compLpL 2 ν w.val) k = ((σ d).compLpL 2 ν ((σ e).compLpL 2 ν w.val)) k
    rw [hde, hd, he, map_mul]
    rfl

omit [IsTopologicalGroup G] [T2Space G] in
theorem compactFibreAction_ae (d : D) (w : H) :
    (compactFibreAction ν τ σ hσ d w).val =ᵐ[ν] fun k => σ d (w.val k) :=
  (σ d).coeFn_compLpL w.val

omit [IsTopologicalGroup G] [T2Space G] in
theorem compactFibreAction_norm (hn : ∀ d z, ‖σ d z‖ = ‖z‖) (d : D) (w : H) :
    ‖compactFibreAction ν τ σ hσ d w‖ = ‖w‖ := by
  have he : ∀ᵐ k ∂ν, ‖(compactFibreAction ν τ σ hσ d w).val k‖ = ‖w.val k‖ := by
    filter_upwards [compactFibreAction_ae ν τ σ hσ d w] with k hk
    rw [hk, hn]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.le))
    (Lp.norm_le_norm_of_ae_le (he.mono fun _ h => h.ge))

omit [IsTopologicalGroup G] [T2Space G] in
/-- Joint continuity for a family of isometric fibre actions, including
variation in the representation parameter. -/
theorem continuous_compactFibreAction {X : Type*} [TopologicalSpace X]
    (ρ : X → D →* F →L[ℂ] F) (hc : ∀ x d k, ρ x d ∘L τ k = τ k ∘L ρ x d)
    (s : X → D) (hn : ∀ x d z, ‖ρ x d z‖ = ‖z‖)
    (h : Continuous fun p : X × F => ρ p.1 (s p.1) p.2) :
    Continuous fun p : X × H => compactFibreAction ν τ (ρ p.1) (hc p.1) (s p.1) p.2 := by
  refine continuous_prod_of_dense_continuous_lipschitzWith' _ 1 (compactSectionVector_dense ν τ) ?_ ?_
  · intro x
    exact (AddMonoidHomClass.isometry_of_norm _
      (compactFibreAction_norm ν τ (ρ x) (hc x) (hn x) (s x))).lipschitzWith
  · rintro _ ⟨w,rfl⟩
    apply continuous_induced_rng.mpr
    have hf : Continuous fun x => (onSection τ (ρ x) (hc x) (s x) w).val := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      exact h.comp (continuous_fst.prodMk (w.val.continuous.comp continuous_snd))
    refine ((ContinuousMap.toLp 2 ν ℂ).continuous.comp hf).congr fun x => ?_
    exact (onSection_eq ν τ (ρ x) (hc x) (s x) w).symm

omit [IsTopologicalGroup G] [T2Space G] in
/-- Commutation with right translation follows from covariance on the full
group and the factorization into parabolic and compact factors. -/
theorem compactFibreAction_commute
    (hPK : ∀ g : G, ∃ p ∈ P, ∃ k ∈ K, g = p * k)
    (ρ : P →* F →L[ℂ] F) (hc : ∀ d p, σ d ∘L ρ p = ρ p ∘L σ d)
    (π : G →* H →L[ℂ] H)
    (ho : ∀ w : Sec, ∃ f : C(G,F), (∀ k : K, f k.val = w.val k) ∧
      (∀ g : G, ∀ᵐ k ∂ν, (π g (compactSectionVector ν τ w)).val k = f (k.val * g)) ∧
      ∀ (p : P) (g : G), f (p.val * g) = ρ p (f g)) (g : G) (d : D) :
    π g ∘L compactFibreAction ν τ σ hσ d = compactFibreAction ν τ σ hσ d ∘L π g := by
  apply ContinuousLinearMap.ext
  intro x
  refine (compactSectionVector_dense ν τ).induction ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨w,rfl⟩
  let w' := onSection τ σ hσ d w
  obtain ⟨f,hf,ht,hp⟩ := ho w
  obtain ⟨f',hf',ht',hp'⟩ := ho w'
  have he : ∀ y, f' y = σ d (f y) := by
    intro y
    obtain ⟨p,hp₀,k,hk,rfl⟩ := hPK y
    rw [hp' ⟨p,hp₀⟩, hp ⟨p,hp₀⟩, hf ⟨k,hk⟩, hf' ⟨k,hk⟩]
    exact (DFunLike.congr_fun (hc d ⟨p,hp₀⟩) (w.val ⟨k,hk⟩)).symm
  have hw : compactFibreAction ν τ σ hσ d (compactSectionVector ν τ w) =
      compactSectionVector ν τ w' := Subtype.ext (onSection_eq ν τ σ hσ d w)
  simp only [ContinuousLinearMap.comp_apply,hw]
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [ht' g, ht g, compactFibreAction_ae ν τ σ hσ d (π g (compactSectionVector ν τ w))]
    with k h₁ h₂ h₃
  rw [h₁,h₃,h₂,he]

end Langlands.Analysis
