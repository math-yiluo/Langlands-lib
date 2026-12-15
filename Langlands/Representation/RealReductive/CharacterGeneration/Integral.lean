import Langlands.Representation.RealReductive.CharacterExpansionData
import Langlands.Representation.RealReductive.GKCompositionClassStatement
import Langlands.Representation.RealReductive.LanglandsClassification.QuotientByLargestProperSubmodule

/-! # Integral span and the last factor in a composition series -/

set_option autoImplicit false

namespace Langlands.RealReductive.CharacterGeneration

open Langlands.Archimedean Langlands.VirtualRepresentation GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

open grothendieckGroup

/-- Write a member of the span using a finite list of actual objects. -/
theorem finite_expansion {S : Set (FiniteLengthHarishChandraModule.{u,v,w} R)}
    {x : grothendieckGroup.{u,v,w} R} (hx : x ∈ Submodule.span ℤ (ofObject R '' S)) :
    ∃ (n : ℕ) (a : Fin n → ℤ) (Y : Fin n → FiniteLengthHarishChandraModule.{u,v,w} R),
      (∀ j, Y j ∈ S) ∧ x = ∑ j, a j • ofObject R (Y j) := by
  obtain ⟨s, hs, c, hc⟩ := (Submodule.mem_span_image_iff_exists_fun ℤ).mp hx
  let e := (Fintype.equivFin ↥s).symm
  exact ⟨_, c ∘ e, fun i => e i, fun i => hs (e i).2,
    hc.symm.trans (e.sum_comp (fun j => c j • ofObject R j)).symm⟩

/-- If all irreducibles lie in a submodule, it contains the whole Grothendieck group. -/
theorem eq_top_of_irreducibles (hcomp : GKCompositionClassStatement.{u,v,w} R)
    (L : Submodule ℤ (grothendieckGroup.{u,v,w} R))
    (hirr : ∀ X : FiniteLengthHarishChandraModule.{u,v,w} R, X.val.IsIrreducible →
      ofObject R X ∈ L) : L = ⊤ := by
  have hall (X : FiniteLengthHarishChandraModule.{u,v,w} R) : ofObject R X ∈ L := by
    obtain ⟨s, hs, ht⟩ := gkCompositionSeries X.val.compactAction X.val.lieAction
      X.2.2.1 X.2.2.2 ⊥ ⊤ bot_le
    obtain ⟨h, hi, he⟩ := hcomp X s hs ht
    rw [he]
    exact L.sum_mem fun i _ => hirr _ (hi i)
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨f, rfl⟩ := (grothendieckRelations R).mkQ_surjective x
  rw [← integralBasis.linearCombination_repr f, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
  refine L.sum_mem fun i _ => ?_
  rw [map_smul]
  apply L.smul_mem
  change (grothendieckRelations R).mkQ (generator i) ∈ L
  induction i using Quotient.inductionOn with
  | _ X => exact hall X

/-- A surjective intertwiner carries the infinitesimal character to its target. -/
theorem character_quotient {X Y : GKModule.{u,v,w} R} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hξ : X.HasInfinitesimalCharacter ξ) (q : X.Space →ₗ[ℂ] Y.Space)
    (hq : X.IsIntertwiner Y q) (hs : Function.Surjective q) :
    Y.HasInfinitesimalCharacter ξ := by
  intro z
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hs y
  rw [← envelopingAction_intertwine X.lieAction Y.lieAction q hq.2, hξ z,
    Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]

theorem character_submodule {X : GKModule.{u,v,w} R} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hξ : X.HasInfinitesimalCharacter ξ) (U : X.StableLattice) :
    (X.ofStable U).HasInfinitesimalCharacter ξ := by
  intro z
  apply LinearMap.ext
  intro x
  let f : (X.ofStable U).Space →ₗ[ℂ] X.Space := U.val.subtype
  apply (show Function.Injective f from U.val.subtype_injective)
  rw [envelopingAction_intertwine (X.ofStable U).lieAction X.lieAction f
    (fun _ _ => rfl), hξ z, Module.algebraMap_end_apply, Module.algebraMap_end_apply, map_smul]

theorem character_unique {X : GKModule.{u,v,w} R} (hi : X.IsIrreducible)
    {ξ ψ : R.envelopingCenter →ₐ[ℂ] ℂ} (hξ : X.HasInfinitesimalCharacter ξ)
    (hψ : X.HasInfinitesimalCharacter ψ) : ξ = ψ := by
  have := hi.1
  obtain ⟨x, hx⟩ := exists_ne (0 : X.Space)
  apply AlgHom.ext
  intro z
  exact smul_left_injective ℂ hx (LinearMap.congr_fun ((hξ z).symm.trans (hψ z)) x)

/-- The kernel of a simple quotient is maximal. -/
theorem kernel_covBy {X Y : GKModule.{u,v,w} R} (hi : Y.IsIrreducible)
    (q : X.Space →ₗ[ℂ] Y.Space) (hq : X.IsIntertwiner Y q) (hs : Function.Surjective q) :
    hq.stableKernel ⋖ ⊤ := by
  have := hi.1
  have hcov : (⊥ : Y.StableLattice) ⋖ ⊤ := by
    refine ⟨lt_top_iff_ne_top.mpr (fun h => bot_ne_top (congrArg Subtype.val h)), ?_⟩
    intro U hu hv
    rcases hi.2 U.val U.prop.1 U.prop.2 with h | h
    · exact hu.ne (Subtype.ext h.symm)
    · exact hv.ne (Subtype.ext h)
  have he := covBy_map_of_leftInverse (stableComap q hq) (stableMap q hq)
    (stableComap_mono q hq) (stableMap_mono q hq)
    (stableMap_stableComap_of_surjective q hq hs) hcov
    (fun U hu _ => stableComap_stableMap_of_le q hq U hu.le)
  exact he

/-- Isomorphic finite length objects have equal classes. -/
theorem class_eq {X Y : FiniteLengthHarishChandraModule.{u,v,w} R}
    (he : X.val.IsEquivalent Y.val) : ofObject R X = ofObject R Y := by
  have h : harishChandraIsoClass X = harishChandraIsoClass Y := Quotient.sound he
  unfold ofObject
  rw [h]

/-- In a short exact sequence ending in a simple object, the final class lies in `L`
if the middle class and each simple quotient of a proper submodule lie there. -/
theorem quotient_mem (hcomp : GKCompositionClassStatement.{u,v,w} R)
    (L : Submodule ℤ (grothendieckGroup.{u,v,w} R))
    (X Y : FiniteLengthHarishChandraModule.{u,v,w} R) (hi : Y.val.IsIrreducible)
    (q : X.val.Space →ₗ[ℂ] Y.val.Space) (hq : X.val.IsIntertwiner Y.val q)
    (hs : Function.Surjective q) (hx : ofObject R X ∈ L)
    (hstep : ∀ U : X.val.StableLattice, U < ⊤ →
      ∀ Z : FiniteLengthHarishChandraModule.{u,v,w} R, Z.val.IsIrreducible →
      ∀ p : (X.val.ofStable U).Space →ₗ[ℂ] Z.val.Space,
        (X.val.ofStable U).IsIntertwiner Z.val p → Function.Surjective p → ofObject R Z ∈ L) :
    ofObject R Y ∈ L := by
  obtain ⟨s, hs₀, hs₁⟩ := gkCompositionSeries X.val.compactAction X.val.lieAction
    X.2.2.1 X.2.2.2 ⊥ hq.stableKernel bot_le
  have hk := kernel_covBy hi q hq hs
  have hlast : s.last ⋖ ⊤ := hs₁.symm ▸ hk
  let t : CompositionSeries X.val.StableLattice := s.snoc ⊤ hlast
  obtain ⟨h, hirr, he⟩ := hcomp X t ((RelSeries.head_snoc ..).trans hs₀)
    (RelSeries.last_snoc ..)
  let Z : Fin (s.length + 1) → FiniteLengthHarishChandraModule.{u,v,w} R := fun i =>
    ⟨X.val.subquotient (t i.castSucc) (t i.succ), h i⟩
  change ofObject R X = ∑ i : Fin (s.length + 1), ofObject R (Z i) at he
  have htop : (Z (Fin.last s.length)).val.IsEquivalent Y.val := by
    change (X.val.subquotient (t (Fin.last s.length).castSucc) (t (Fin.last s.length).succ)).IsEquivalent Y.val
    have h₁ : t (Fin.last s.length).castSucc = hq.stableKernel :=
      (RelSeries.snoc_castSucc ..).trans hs₁
    have h₂ : t (Fin.last s.length).succ = ⊤ := RelSeries.last_snoc ..
    rw [h₁, h₂]
    let U : X.val.StableLattice := ⊤
    exact isEquivalent_quotientOf (M := X.val.ofStable U) _ _ (q.comp U.val.subtype)
      ⟨fun k x => hq.1 k x.val, fun Z x => hq.2 Z x.val⟩
      (fun y => by obtain ⟨x, e⟩ := hs y; exact ⟨⟨x, Submodule.mem_top⟩, e⟩) rfl
  rw [Fin.sum_univ_castSucc, class_eq htop] at he
  rw [he] at hx
  refine (L.add_mem_iff_right ?_).mp hx
  refine L.sum_mem fun i _ => ?_
  have hlt : t i.castSucc.succ < ⊤ := by
    rw [← show t (Fin.last t.length) = ⊤ from RelSeries.last_snoc ..]
    exact t.strictMono (show i.val + 1 < s.length + 1 by omega)
  exact hstep _ hlt (Z i.castSucc) (hirr i.castSucc)
    ((t i.castSucc.castSucc).val.comap (t i.castSucc.succ).val.subtype).mkQ
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
      ((t i.castSucc.castSucc).val.comap (t i.castSucc.succ).val.subtype).mkQ_surjective

end Langlands.RealReductive.CharacterGeneration
