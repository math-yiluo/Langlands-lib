import Langlands.Endoscopy.Weighted.OriginAdjointPolynomial
import Langlands.Endoscopy.Weighted.OriginChevalleyIwasawa
import Langlands.GroupScheme.Reductive.PinnedRootFixedness
import Mathlib.Data.List.OfFn

/-! # Iwasawa decomposition of a chart at the origin -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.Geometry.Building
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K
local notation "pin" => C.p.toSplitPinning
attribute [local instance] affineBaseChange

namespace Chart.SignedModel

variable (T : C.SignedModel)

private theorem transport_root (a : R) (s : K) :
    C.atChart ((pin).chevalleyRootCoordEquiv T.H (C.L.index.symm a) (.ofAdd s)).val =
      T.elem a (.ofAdd (T.sign a * s)) := by
  change _ = C.atChart ((pin).chevalleyRootCoordEquiv T.H (C.L.index.symm a)
    (.ofAdd (T.sign a * (T.sign a * s)))).val
  rcases T.unit a with h | h <;> simp [h]

private theorem integral_roots : ContainsIntegralRoots (pin) T.H ord
    ((C.splitStabilizer 0).comap C.atChart.toMonoidHom) := by
  intro j s hs
  obtain ⟨a, rfl⟩ := C.L.index.symm.surjective j
  rw [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, T.transport_root]
  exact T.stabilizes a _ (by rwa [AddValuation.map_mul, T.sign_ord, zero_add])

variable (C) in
private theorem root_label {χ : characterLattice (pin).torus}
    (h : χ ∈ relativeRoots (pin).inclusion) : ∃ a : R, (pin).rootDatum.root (C.L.index.symm a) = χ := by
  rw [relativeRoots_eq_roots, ← (pin).isRootDatum.2.1] at h
  obtain ⟨j, rfl⟩ := h
  exact ⟨C.L.index j, by rw [Equiv.symm_apply_apply]⟩

variable (C) in
private theorem root_order (θ : D.X →ₗ[ℤ] ℤ)
    (hθ : ∀ a : R, θ (D.datum.root a) ≠ 0) (l : List R)
    (hl : ∀ a : R, a ∈ l ↔ 0 < θ (D.datum.root a)) :
    ∃ ν : cocharacterLattice (pin).torus, IsGenericCocharacter (pin).inclusion ν ∧
      Set.range (fun t => (pin).rootDatum.root (C.L.index.symm (l.get t))) =
        RelativeRoot.indivisiblePositiveRoots (pin).inclusion ν := by
  obtain ⟨ν, hν⟩ := (pin).isSplitTorus.isPerfPair_latticePairing.bijective_right.surjective
    (θ.comp C.L.weight.symm.toLinearMap)
  have hpair (a : R) : latticePairing (pin).torus ((pin).rootDatum.root (C.L.index.symm a)) ν =
      θ (D.datum.root a) := by
    rw [← C.L.root, Equiv.apply_symm_apply]
    exact (LinearMap.congr_fun hν (C.L.weight (D.datum.root a))).trans
      (congrArg θ (C.L.weight.symm_apply_apply _))
  refine ⟨ν, ?_, ?_⟩
  · intro χ hχ
    obtain ⟨a, rfl⟩ := root_label C hχ
    rw [hpair]
    exact hθ a
  · ext χ
    constructor
    · rintro ⟨t, rfl⟩
      have ha := (pin).root_mem_relativeRoots (C.L.index.symm (l.get t))
      refine ⟨⟨ha, ?_⟩, ?_⟩
      · intro β hβ m hm he
        obtain ⟨b, rfl⟩ := root_label C hβ
        exact (pin).hasNoHigherRoots (C.L.index.symm b) m hm (he.symm ▸ ha)
      · rw [hpair]; exact (hl _).mp (List.get_mem _ _)
    · intro h
      obtain ⟨a, rfl⟩ := root_label C h.1.1
      have hpos := h.2
      rw [hpair] at hpos
      obtain ⟨t, ht⟩ := List.mem_iff_get.mp ((hl a).mpr hpos)
      exact ⟨t, congrArg (fun b : R => (pin).rootDatum.root (C.L.index.symm b)) ht⟩

private theorem ordered_parameters (l : List R) (hn : l.Nodup)
    (f : Fin l.length → rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G))
    (hf : ∀ t, f t ∈ rootGroupPoints (pin).inclusion
      ((pin).rootDatum.root (C.L.index.symm (l.get t)))) :
    ∃ s : R → K, C.atChart (List.ofFn f).prod =
      (l.map fun a => T.elem a (.ofAdd (s a))).prod := by
  have step (t : Fin l.length) : ∃ x : K, C.atChart (f t) = T.elem (l.get t) (.ofAdd x) := by
    let e := (pin).chevalleyRootCoordEquiv T.H (C.L.index.symm (l.get t))
    obtain ⟨z, hz⟩ := e.surjective ⟨f t, hf t⟩
    refine ⟨T.sign (l.get t) * z.toAdd, ?_⟩
    rw [← T.transport_root, ofAdd_toAdd]
    exact congrArg C.atChart (congrArg Subtype.val hz).symm
  choose x hx using step
  let s : R → K := Function.extend l.get x 0
  have hs (t : Fin l.length) : s (l.get t) = x t := hn.injective_get.extend_apply _ _ _
  refine ⟨s, ?_⟩
  rw [map_list_prod, List.map_ofFn, ← List.ofFn_getElem_eq_map]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext t
  change C.atChart (f t) = T.elem (l.get t) (.ofAdd (s (l.get t)))
  rw [hs, hx]

theorem iwasawa : T.rootElements.Iwasawa := by
  intro θ hθ l hn hl g
  obtain ⟨ν, hν, hr⟩ := root_order C θ hθ l hl
  have hi : Function.Injective (fun t => (pin).rootDatum.root (C.L.index.symm (l.get t))) :=
    (pin).rootDatum.root.injective.comp (C.L.index.symm.injective.comp hn.injective_get)
  obtain ⟨g', rfl⟩ := C.atChart.surjective g
  obtain ⟨t, f, hf, c, hc, hg⟩ := T.integral_roots.ordered ν hν _ hi hr g'
  obtain ⟨s, hs⟩ := T.ordered_parameters l hn f hf
  refine ⟨AffineWeil.sectionsCoeffEquiv K _ t, s, C.atChart c, hc, ?_⟩
  simp only [hg, map_mul, atChart_torus, hs, rootElements]

end Chart.SignedModel

/-- Every chart specified by Weyl words admits the ordered Iwasawa decomposition at its origin. -/
theorem originIwasawa : OriginIwasawaStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C W hw
  obtain ⟨T⟩ := Chart.SignedModel.nonempty hw
  exact ⟨T.rootElements, T.iwasawa⟩

end Langlands.Endoscopy.Weighted.Facet
