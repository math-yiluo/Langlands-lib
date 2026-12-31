import Langlands.Stabilization.Ordinary.Spectral.SourceTensor
import Langlands.Stabilization.Ordinary.RealizedCoverage

/-! # Coverage of projected tests by products with auxiliary places -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

open scoped Classical
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global Langlands.RestrictedTensor
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.SourceProducts

open DiscreteInduction DiscreteCoverage RealizedLevels RealizedLevels.Discrete
attribute [local instance] sourceSupportedGroup RationalTest.component_affine
  RationalTest.component_finiteType DiscreteCoverage.componentAffineHom

universe w r l
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

/-- Source conditions for transfer tensors, independent of a target group. -/
structure TensorLevels (D : DiscreteSystem.{w} G) (Lv : TransferLevels G)
    (E : Finset (Place F)) : Prop where
  arch : ∀ i, ArchFits (coordinates Lv D.ζ) i (D.component i).A
  integral : Lv.IntegralOutside E
  good : ∀ p : FinitePlace F, Sum.inr p ∉ E → (Lv.tests D.ζ).Good p

namespace TensorLevels

theorem of_transfer {S : Setting F} {d : S.Datum} {R : Realization d}
    {D : DiscreteSystem.{w} S.G} {T : TransferSetup R D.ζ} (P : TransferData T)
    (hK : ∀ i, ArchFits (coordinates T.sourceLevels D.ζ) i (D.component i).A) :
    TensorLevels D T.sourceLevels P.exceptional :=
  ⟨hK, P.good.sourceIntegral, fun p hp => (P.sourceGood p hp).1⟩

variable {D : DiscreteSystem.{w} G} {Lv : TransferLevels G} {E : Finset (Place F)}
  (H : TensorLevels D Lv E) (L : D.Level)

include H

theorem cofinal (W : Finset (Place F)) : (refinements Lv L W).Nonempty := by
  apply RealizedLevels.Discrete.cofinal L _ W
  intro i
  obtain ⟨N, _, hn⟩ := levels F G D.Z D.ζ Lv (E ∪ L.V)
    (fun w => Finset.mem_union_right E (L.arch w))
    (fun p hp => H.integral p (fun h => hp (Finset.mem_union_left _ h)))
    (fun p hp => H.good p (fun h => hp (Finset.mem_union_left _ h)))
    i _ (matches_component D i) (E ∪ L.V) subset_rfl
  exact ⟨N, hn⟩

/-- The same finite set works for every member of the family. At all
larger compatible levels only the old finite factors need be surjective. -/
theorem coverage {J : Type*} [Fintype J] (f : J → L.Tests) :
    ∃ V : Finset (Place F), E ∪ L.V ⊆ V ∧
      ∀ (M : D.Level) (r₀ : Refines L M) (h : (coordinates Lv D.ζ).Fits M M.V),
        V ⊆ M.V → CompatibleLevel Lv M →
        ∀ {A : SourceProducts.{r,l} ↥M.finite} (e : A.TensorMaps (Lv.tests D.ζ)),
          e.Covers V → ∀ j, r₀.enlarge (f j) ∈ Submodule.span ℂ (Set.range (e.product h)) := by
  obtain ⟨N, _, _, hn⟩ := H.cofinal L E
  choose U hu using fun j => threshold (RealizedLevels.coverage F G D.Z D.ζ Lv) H.arch ⟨N, hn⟩
    (AdelicDiscrete.extend L (f j))
  obtain ⟨K, hk, _, ck⟩ := H.cofinal L (E ∪ L.V ∪ Finset.univ.biUnion U)
  let hkf := fits D (fitsStatement F G D.Z D.ζ Lv) H.arch K
  have hs : E ∪ L.V ⊆ K.V := Finset.subset_union_left.trans hk
  refine ⟨K.V, hs, fun M r₀ h hkm cm A e he j => ?_⟩
  obtain ⟨x, hx⟩ := hu j K K.V hkf ((Finset.subset_biUnion_of_mem U
    (Finset.mem_univ j)).trans (Finset.subset_union_right.trans hk)) ck
  exact he.enlarge_mem hkm r₀ ((RealizedLevels.Discrete.adelic_transition
    (enlargement F G D.Z D.ζ Lv) hkf h hkm ck cm
    (fun p _ hp => H.good p (fun h₀ => hp (hs (Finset.mem_union_left _ h₀)))) x).trans hx)

/-- Choose a new finite place from any infinite set after finding the
threshold for the tests. The factor at that place only needs to lift a unit. -/
theorem with_auxiliary {J : Type*} [Fintype J] (f : J → L.Tests)
    {S : Set (FinitePlace F)} (hS : S.Infinite) :
    ∃ V : Finset (Place F), E ∪ L.V ⊆ V ∧
      ∃ (M : D.Level) (r₀ : Refines L M) (h : (coordinates Lv D.ζ).Fits M M.V) (v : M.finite),
        V ⊆ M.V ∧ CompatibleLevel Lv M ∧ v.val ∈ S ∧ Sum.inr v.val ∉ V ∧
        ∀ {A : SourceProducts.{r,l} ↥M.finite} (e : A.TensorMaps (Lv.tests D.ζ)),
          e.Covers V → ∀ j, r₀.enlarge (f j) ∈ Submodule.span ℂ (Set.range (e.product h)) := by
  obtain ⟨V, hv, hf⟩ := H.coverage.{w,r,l} L f
  have hi : (Sum.inr '' S : Set (Place F)).Infinite := hS.image Sum.inr_injective.injOn
  obtain ⟨_, ⟨p, hp, rfl⟩, hnew⟩ := hi.exists_notMem_finset V
  obtain ⟨M, hm, r₀, cm⟩ := H.cofinal L (insert (Sum.inr p) V)
  have hvm : V ⊆ M.V := (Finset.subset_insert _ _).trans hm
  let h := fits D (fitsStatement F G D.Z D.ζ Lv) H.arch M
  exact ⟨V, hv, M, r₀, h, ⟨p, (M.finite_spec p).mpr (hm (Finset.mem_insert_self _ _))⟩,
    hvm, cm, hp, hnew, hf M r₀ h hvm cm⟩

end TensorLevels
end Langlands.Stabilization.Ordinary.Spectral.SourceProducts
