import Langlands.Ngo.Nonstandard.RationalSectionChart

/-! # Prescribing sections on rational truncated discs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat CameralJetCoordinates

variable {k L F : Type u} [Field k] [Field L] [Field F] {X : Over (sp k)} {n N : ℕ}
    {C : Over X.left} {δ : Fin n → FormalDisc X (𝟙 (sp k))}

namespace MarkedDisc

/-- A section of the coefficient space on each length `N` rational disc. -/
abbrev Target (C : Over X.left) (δ : Fin n → FormalDisc X (𝟙 (sp k))) (N : ℕ) :=
  ∀ i, test (δ i) (RingHom.id k) N ⟶ C

variable (u : Target C δ N) {I : Type u} (τ : ∀ i, DiscTrivialization C (δ i) I)

/-- The section restricts to the prescribed maps after extension of constants. -/
def Realizes (φ : k →+* L) (s : Parameter X C (Over.mk (sm φ))) : Prop :=
  ∀ i, toFamily (δ i) φ (Category.comp_id _) N ≫ s =
    testMap (δ i) φ (RingHom.comp_id φ) N ≫ u i

theorem target_change (φ : k →+* L) :
    jetEquiv δ τ φ N (fun i => testMap (δ i) φ (RingHom.comp_id φ) N ≫ u i) =
      φ ∘ jetEquiv δ τ (RingHom.id k) N u := by
  funext ⟨i,j,m⟩
  change coeffs L N (discEquiv (δ i) (τ i) φ N _ j) m =
    φ (coeffs k N (discEquiv (δ i) (τ i) (RingHom.id k) N (u i) j) m)
  rw [discEquiv_change, coeffs_tm]

theorem realizes_iff (φ : k →+* L) (s : Parameter X C (Over.mk (sm φ))) :
    Realizes u φ s ↔ jetTuple (N := N) φ (Category.comp_id _) δ τ s =
      φ ∘ jetEquiv δ τ (RingHom.id k) N u := by
  rw [← jetEquiv_field, ← target_change]
  exact funext_iff.symm.trans (jetEquiv δ τ φ N).injective.eq_iff.symm

theorem realizes_ground_iff (s : Parameter X C (Over.mk (𝟙 (sp k)))) :
    (∀ i, toFamily (δ i) (RingHom.id k) spec_id_comp N ≫ s = u i) ↔
      jetTuple (N := N) (RingHom.id k) spec_id_comp δ τ s = jetEquiv δ τ (RingHom.id k) N u := by
  rw [← jetEquiv_field]
  exact funext_iff.symm.trans (jetEquiv δ τ (RingHom.id k) N).injective.eq_iff.symm

variable [Algebra k L] [Algebra k F] (χ : L →ₐ[k] F)

theorem over_constants : sm χ.toRingHom ≫ Spec.algebraMap k L = Spec.algebraMap k F := by
  rw [show Spec.algebraMap k L = sm (algebraMap k L) from rfl, sm_comp,
    show χ.toRingHom.comp (algebraMap k L) = algebraMap k F from RingHom.ext χ.commutes]

def change (s : Parameter X C (Over.mk (Spec.algebraMap k L))) :
    Parameter X C (Over.mk (Spec.algebraMap k F)) :=
  (Over.pullback X.hom).map (Over.homMk (sm χ.toRingHom) (over_constants χ) :
    Over.mk (Spec.algebraMap k F) ⟶ Over.mk (Spec.algebraMap k L)) ≫ s

include τ in
theorem realizes_change_iff (s : Parameter X C (Over.mk (Spec.algebraMap k L))) :
    Realizes u (algebraMap k F) (change χ s) ↔ Realizes u (algebraMap k L) s := by
  rw [realizes_iff u τ, realizes_iff u τ, ← jetEquiv_field, ← jetEquiv_field]
  rw [funext_iff, funext_iff]
  refine forall_congr' fun p => ?_
  unfold change
  rw [jetEquiv_change δ τ (Category.comp_id _) (Category.comp_id _) χ.toRingHom
    (RingHom.ext χ.commutes) (over_constants χ) s p, Function.comp_apply, Function.comp_apply,
    ← χ.commutes]
  exact χ.injective.eq_iff

end MarkedDisc

namespace RationalSectionChart
open MarkedDisc
attribute [local instance] finite add mod finV

variable (R : RationalSectionChart C δ) [Fintype k]
    (hd : Function.Injective (fun i => (δ i).point)) (u : Target C δ N)

/-- The vector prescribed by a tuple of sections on the marked neighbourhoods. -/
abbrev value (R : RationalSectionChart C δ) (u : Target C δ N) : idx n R.I N → k :=
  jetEquiv δ R.τ (RingHom.id k) N u

theorem interpolate (h : Function.Surjective (R.coordinates hd N).ev) :
    ∃ s : Parameter X C (Over.mk (𝟙 (sp k))),
      ∀ i, toFamily (δ i) (RingHom.id k) spec_id_comp N ≫ s = u i := by
  obtain ⟨v,hv⟩ := h (R.value u)
  exact ⟨groundSection R.e v, (realizes_ground_iff u R.τ _).mpr ((R.ev hd N v).symm.trans hv)⟩

variable [Algebra k L]

omit [Fintype k] in
theorem geometric_realizes_iff (s : Parameter X C (Over.mk (Spec.algebraMap k (AlgebraicClosure k)))) :
    Realizes u (algebraMap k (AlgebraicClosure k)) s ↔
      jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp
        (geometricDisc δ) (geometricChart δ R.τ) s =
          fun j => algebraMap k (AlgebraicClosure k) (R.value u j) := by
  let φ := algebraMap k (AlgebraicClosure k)
  have h : sm φ ≫ 𝟙 (sp k) = Spec.algebraMap k (AlgebraicClosure k) := Category.comp_id _
  unfold geometricDisc geometricChart
  rw [tuple_extendChart φ h _ spec_id_comp φ h δ R.τ (RingHom.id_comp φ)]
  exact realizes_iff u R.τ φ s

omit [Fintype k] in
theorem change_representedSections [Algebra k F] (χ : L →ₐ[k] F) (v : L ⊗[k] R.V) :
    change χ (representedSections R.e L v) =
      representedSections R.e F (TensorProduct.map χ.toLinearMap LinearMap.id v) := by
  let b := Module.Free.chooseBasis k R.V
  let f : Over.mk (Spec.algebraMap k F) ⟶ Over.mk (Spec.algebraMap k L) :=
    Over.homMk (sm χ.toRingHom) (over_constants χ)
  let x := (b.baseChange L).equivFun v
  let y := (b.baseChange F).equivFun (TensorProduct.map χ.toLinearMap LinearMap.id v)
  have he : f ≫ (spaceEquiv _ (algebraMap k L)).symm x =
      (spaceEquiv _ (algebraMap k F)).symm y := by
    apply (spaceEquiv _ (algebraMap k F)).injective
    rw [Equiv.apply_symm_apply]
    funext i
    change coord (sm χ.toRingHom ≫ ((spaceEquiv _ (algebraMap k L)).symm x).left) i = _
    rw [coord_change]
    change χ (spaceEquiv _ (algebraMap k L) ((spaceEquiv _ (algebraMap k L)).symm x) i) = _
    rw [Equiv.apply_symm_apply]
    unfold x y
    induction v using TensorProduct.inductionOn with
    | tmul a z => simp [Module.Basis.equivFun_apply]
    | add _ _ h h' => simp only [map_add, Pi.add_apply, h, h']
  change (Over.pullback X.hom).map f ≫ (Over.pullback X.hom).map
    ((spaceEquiv _ (algebraMap k L)).symm x) ≫ evaluation X R.e = _
  rw [← Category.assoc, ← Functor.map_comp, he]
  rfl

variable (χ : L →ₐ[k] AlgebraicClosure k) (v : L ⊗[k] R.V)

theorem realizes_iff_sectionOver :
    Realizes u (algebraMap k L) (representedSections R.e L v) ↔
      jetTuple (N := N) (RingHom.id (AlgebraicClosure k)) spec_id_comp
        (R.coordinates hd N).δ (R.coordinates hd N).τ ((R.coordinates hd N).sectionOver χ v) =
          fun j => algebraMap k (AlgebraicClosure k) (R.value u j) := by
  rw [← realizes_change_iff u R.τ χ, R.change_representedSections χ v]
  exact R.geometric_realizes_iff u _

end RationalSectionChart
end Langlands.Ngo.Nonstandard
