import Langlands.Endoscopy.Weighted.RootPairInertia
import Langlands.Endoscopy.Weighted.InducedPlaceWeight

/-! # Descent of the square of a root value -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard InducedDiagramProof Langlands.Ngo.Nonstandard

universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : BasedDatum} {Γ : Type v} [Group Γ]
  {σ : Γ →* D.datum.Aut} {M : Set D.I} {Z : ToralPoint D (SeparableClosure F)}
  {i : D.I} {d : ℝ}
local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

namespace ToralPoint.GaloisCorrection
variable {a θ : D.datum.Aut} {τ : Gal(SeparableClosure F/F)}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem index_mem (hc : GaloisCorrection Z M a τ θ)
    (hr : ∀ r ∈ M, ∀ s ∈ M, D.datum.reflectionPerm r s ∈ M)
    (hi : a.indexEquiv i ∈ M) : θ.indexEquiv i ∈ M := by
  have hw := hc.weyl
  rw [← leviWeyl_sub M hr M (Set.Subset.refl _)] at hw
  have hw' := leviWeyl_le _ hw
  rw [leviWeyl_univ] at hw'
  obtain ⟨w, he⟩ := hw'
  let B := subBased M hr
  let j : B.I := ⟨a.indexEquiv i, hi⟩
  have he' : w.val.weightEquiv = θ.weightEquiv * a.weightEquiv⁻¹ := he
  have hx : w.val.weightEquiv (B.datum.root j) = B.datum.root (w.val.indexEquiv j) :=
    RootPairing.Hom.root_weightMap_apply _ _ _ _
  have ha : a.weightEquiv (D.datum.root i) = D.datum.root (a.indexEquiv i) :=
    RootPairing.Hom.root_weightMap_apply _ _ _ _
  have ht : θ.weightEquiv (D.datum.root i) = D.datum.root (θ.indexEquiv i) :=
    RootPairing.Hom.root_weightMap_apply _ _ _ _
  change w.val.weightEquiv (D.datum.root (a.indexEquiv i)) =
    D.datum.root (w.val.indexEquiv j).val at hx
  rw [he'] at hx
  change (θ.weightEquiv * a.weightEquiv⁻¹) (D.datum.root (a.indexEquiv i)) =
    D.datum.root (w.val.indexEquiv j).val at hx
  rw [← ha, LinearEquiv.mul_apply, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply, ht] at hx
  rw [D.datum.root.injective hx]
  exact (w.val.indexEquiv j).property

theorem index_pair (hc : GaloisCorrection Z M a τ θ)
    (hr : ∀ r ∈ M, ∀ s ∈ M, D.datum.reflectionPerm r s ∈ M)
    (hi : a.indexEquiv i ∈ M) (ht : OnePair F Z M i d) :
    θ.indexEquiv i = i ∨ θ.indexEquiv i = D.datum.reflectionPerm i i := by
  by_contra! hn
  have hu := ht.unit _ (hc.index_mem hr hi) hn.1 hn.2
  have he : θ.weightEquiv (D.datum.root i) = D.datum.root (θ.indexEquiv i) :=
    RootPairing.Hom.root_weightMap_apply _ _ _ _
  rw [← he, hc.values, LocalField.algebraicExtensionAddValuation_invariant, ht.order,
    ← WithTop.coe_zero, WithTop.coe_inj] at hu
  exact ht.pos.ne' hu

theorem root_pair (hc : GaloisCorrection Z M a τ θ)
    (hr : ∀ r ∈ M, ∀ s ∈ M, D.datum.reflectionPerm r s ∈ M)
    (hi : a.indexEquiv i ∈ M) (ht : OnePair F Z M i d) :
    θ.weightEquiv (D.datum.root i) = D.datum.root i ∨
    θ.weightEquiv (D.datum.root i) = -D.datum.root i := by
  have he : θ.weightEquiv (D.datum.root i) = D.datum.root (θ.indexEquiv i) :=
    RootPairing.Hom.root_weightMap_apply _ _ _ _
  rcases hc.index_pair hr hi ht with h | h
  · exact Or.inl (by rw [he, h])
  · exact Or.inr (by rw [he, h, D.datum.root_reflectionPerm, D.datum.reflection_apply_self])

end ToralPoint.GaloisCorrection

variable (hr : ∀ r ∈ M, ∀ s ∈ M, D.datum.reflectionPerm r s ∈ M)
    (ha : ∀ g, (σ g).indexEquiv '' M = M)

include hr ha in
theorem ToralChart.root_pair {π : Gal(K/F) →* Γ}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {e : D.X ≃ₗ[ℤ] geometricCharacters T} (he : ToralChart M σ π Z e)
    (ht : ToralPoint.OnePair F Z M i d) (τ : Gal(K/F)) :
    latticeAction e τ (D.datum.root i) = D.datum.root i ∨
    latticeAction e τ (D.datum.root i) = -D.datum.root i := by
  obtain ⟨⟨w, hw, h⟩, hv⟩ := he τ
  rw [h] at hv ⊢
  obtain ⟨θ, hc, hθ⟩ := ToralPoint.GaloisCorrection.lift (a := σ (π τ)) (Z := Z)
    (τ := τ) hw hv
  rw [← hθ]
  exact hc.root_pair hr (ha (π τ) ▸ Set.mem_image_of_mem _ ht.mem) ht

/-- An element of the base field giving the square of the root value with specified order. -/
structure ToralPoint.RootSquare (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (Z : ToralPoint D (SeparableClosure F)) (i : D.I) (n : ℤ) where
  value : F
  square : algebraMap F (SeparableClosure F) value = Z (D.datum.root i) ^ 2
  order : FML.ord F value = n

namespace ToralPoint.RootSquare
variable {n : ℤ} (r : RootSquare F Z i n)

theorem isSquare_iff :
    IsSquare r.value ↔ ∀ τ : Gal(K/F), τ (Z (D.datum.root i)) = Z (D.datum.root i) := by
  constructor
  · rintro ⟨a, ha⟩ τ
    have hx := r.square.symm
    rw [ha, ← sq, map_pow] at hx
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hx with h | h
    · rw [h, AlgEquiv.commutes]
    · rw [h, map_neg, AlgEquiv.commutes]
  · intro h
    obtain ⟨a, ha⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr h
    refine ⟨a, (algebraMap F K).injective ?_⟩
    rw [r.square, ← sq, map_pow, ha]

theorem not_isSquare (ht : OnePair F Z M i (1/2)) : ¬ IsSquare r.value := by
  obtain ⟨τ, _, hn⟩ := ht.moved
  exact fun hs => hn (r.isSquare_iff.mp hs τ)

end ToralPoint.RootSquare

variable [Finite Γ] {π : UnramifiedQuotient F Γ} {b : RegularParameter π σ M}

include hr ha in
theorem RegularParameter.rootSquare (hz : toralOrbit M Z = b.val)
    (ht : ToralPoint.OnePair F Z M i d) (n : ℤ) (hn : d + d = n) :
    Nonempty (ToralPoint.RootSquare F Z i n) := by
  have hrng : Z (D.datum.root i) ^ 2 ∈ Set.range (algebraMap F K) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    intro τ
    obtain ⟨θ, hc⟩ := RegularParameter.exists_correction hz τ
    have hi : (σ (π.proj τ)).indexEquiv i ∈ M := by
      exact (ha (π.proj τ)) ▸ Set.mem_image_of_mem _ ht.mem
    rw [map_pow, ← hc.values]
    rcases hc.root_pair hr hi ht with h | h
    · rw [h]
    · rw [h, map_neg, neg_sq]
  obtain ⟨x, hx⟩ := hrng
  have hval : ν (algebraMap F K x) = ((n : ℝ) : WithTop ℝ) := by
    rw [hx, sq, AddValuation.map_mul, ht.order, ← WithTop.coe_add, hn]
  have h0 : x ≠ 0 := by
    intro h
    rw [h, map_zero, AddValuation.map_zero] at hval
    exact WithTop.top_ne_coe hval
  obtain ⟨m, hm⟩ : ∃ m : ℤ, FML.ord F x = (m : WithTop ℤ) := ⟨_, FML.ord_of_ne_zero F h0⟩
  rw [LocalField.algebraicExtensionAddValuation_base_of_ord_eq F K hm, WithTop.coe_inj] at hval
  have he : m = n := by exact_mod_cast hval
  exact ⟨⟨x, hx, he ▸ hm⟩⟩

theorem RootInduction.localRootSquare {Λ : Type*} [Group Λ] {ρ ω : Λ →* D.datum.Aut}
    {S : Set D.I} (E : RootInduction ρ ω S M) (f : Γ →* Λ)
    {c : RegularParameter π (ρ.comp f) S} (hz : toralOrbit S Z = c.val)
    (ht : ToralPoint.OnePair F Z M i d) (n : ℤ) (hn : d + d = n) :
    Nonempty (ToralPoint.RootSquare F Z i n) :=
  RegularParameter.rootSquare (fun r h s k => (E.levi_reflects r h s).mpr k)
    (fun g => E.levi.2 (f g)) (E.localProjects f c Z hz) ht n hn

end Langlands.Endoscopy.Weighted
