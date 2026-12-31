import Langlands.Stabilization.Local.WeightedPadic.FixedCentralProjection
import Langlands.Stabilization.Local.WeightedPadic.CentralApartmentPairingProof
import Langlands.GroupScheme.Rational.FixedSubtorusReflections

/-! # Averaging on the rational character group -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace BruhatTits.Cartan

universe u

namespace CentralProjection

section Average

variable {X : Type*} [AddCommGroup X] (a : X →+ X) (d : ℕ)

private def total : X →+ X where
  toFun χ := ∑ j ∈ Finset.range d, a^[j] χ
  map_zero' := by
    have h (j : ℕ) : a^[j] 0 = 0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', ih, map_zero]
    simp [h]
  map_add' x y := by
    have h (j : ℕ) : a^[j] (x + y) = a^[j] x + a^[j] y := by
      induction j with
      | zero => rfl
      | succ j ih => simp only [Function.iterate_succ_apply', ih, map_add]
    simp only [h, Finset.sum_add_distrib]

private theorem shift (h : ∀ x, a^[d] x = x) (x : X) :
    (∑ j ∈ Finset.range d, a^[j+1] x) = total a d x := by
  let f (j : ℕ) := a^[j] x
  change (∑ j ∈ Finset.range d, f (j+1)) = ∑ j ∈ Finset.range d, f j
  apply add_right_cancel (b := f 0)
  rw [← Finset.sum_range_succ' f, Finset.sum_range_succ, show f d = f 0 from h x]

private theorem fixes_total (h : ∀ x, a^[d] x = x) (x : X) :
    a (total a d x) = total a d x := by
  refine Eq.trans ?_ (shift a d h x)
  change a (∑ j ∈ Finset.range d, a^[j] x) = _
  simp only [map_sum, Function.iterate_succ_apply']

private def avg : (X →+ ℝ) →ₗ[ℝ] (X →+ ℝ) where
  toFun l := (d : ℝ)⁻¹ • l.comp (total a d)
  map_add' l m := by rw [AddMonoidHom.add_comp, smul_add]
  map_smul' c l := by
    change (d : ℝ)⁻¹ • (c • l).comp (total a d) = c • _
    rw [smul_comm]
    rfl

private theorem avg_apply (hd : 0 < d) (l : X →+ ℝ) (x : X) :
    (d : ℝ) * avg a d l x = ∑ j ∈ Finset.range d, l (a^[j] x) := by
  change (d : ℝ) * ((d : ℝ)⁻¹ * l (∑ j ∈ Finset.range d, a^[j] x)) = _
  rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hd.ne'), map_sum]

private theorem avg_inv (h : ∀ x, a^[d] x = x) (l : X →+ ℝ) (x : X) :
    avg a d l (a x) = avg a d l x := by
  have he : total a d (a x) = total a d x := by
    refine Eq.trans ?_ (shift a d h x)
    simp only [Function.iterate_succ_apply]
    rfl
  change (d : ℝ)⁻¹ * l (total a d (a x)) = (d : ℝ)⁻¹ * l (total a d x)
  rw [he]

private theorem avg_eq (hd : 0 < d) (l : X →+ ℝ) (x : X)
    (hx : ∀ j : ℕ, l (a^[j] x) = l x) : avg a d l x = l x := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℝ) |>.mpr hd.ne')
  rw [avg_apply a d hd]
  simp only [hx, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

private theorem avg_invariant (hd : 0 < d) (l : X →+ ℝ) (hl : ∀ x, l (a x) = l x) :
    avg a d l = l := by
  apply AddMonoidHom.ext
  intro x
  apply avg_eq a d hd
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', hl, ih]

end Average

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} {θ : G ≅ G} {σ : T ≅ T} {g : Over.mk (𝟙 _) ⟶ G.X}

set_option backward.isDefEq.respectTransparency false

/-- Evaluation intertwines torus transport with pullback on characters,
including for an inner correction. -/
theorem eval_congr (h : i ≫ θ.hom ≫ (G.innerIso g).hom = CommGroupScheme.groupHom σ.hom ≫ i)
    (x : V T) (χ : rationalCharacters G) :
    restrictionEvaluation i (cocharacterRealCongr σ x) χ =
      restrictionEvaluation i x (characterRestrict θ.hom χ) := by
  change eval T (torusCharacterRestrict i χ) (cocharacterMapReal σ.hom x) =
    eval T (torusCharacterRestrict i (characterRestrict θ.hom χ)) x
  rw [Geometry.Building.eval_cocharacterMapReal]
  congr 2
  change Additive.ofMul (CommGroupScheme.groupHom σ.hom ≫ i ≫ χ.toMul) =
    Additive.ofMul (i ≫ θ.hom ≫ χ.toMul)
  congr 1
  rw [← Category.assoc, ← h, Category.assoc, Category.assoc, χ.comp_innerIso_hom]

variable [IsAffineHom G.X.hom]

private theorem central_congr
    (h : i ≫ θ.hom ≫ (G.innerIso g).hom = CommGroupScheme.groupHom σ.hom ≫ i)
    {x : V T} (hx : x ∈ relativeCentralDirections i) :
    cocharacterRealCongr σ x ∈ relativeCentralDirections i := by
  rw [mem_relativeCentralDirections] at hx ⊢
  intro α hα
  change eval T α (cocharacterMapReal σ.hom x) = 0
  rw [Geometry.Building.eval_cocharacterMapReal]
  exact hx _ (FixedSubtorusReflection.hom_comp_mem_relativeRoots (θ ≪≫ G.innerIso g) σ h hα)

end CentralProjection

open CentralProjection

set_option maxHeartbeats 1000000 in
/-- Realize the averaged functional on the center and identify its kernel
on the fixed apartment by testing against the central representative. -/
theorem fixedCentralProjection : FixedCentralProjectionStatement.{u} := by
  intro F _ G _ T i hG hi
  let := hi.isSplitSubtorus.mono
  intro θ σ g h d hd hper
  obtain ⟨hb, ho⟩ := centralApartmentPairing i hG hi
  let E := restrictionEvaluation i
  let a := characterRestrict θ.hom
  let C := relativeCentralDirections i
  let c := LinearEquiv.ofBijective (E.domRestrict C) hb
  let P := C.subtype.comp (c.symm.toLinearMap.comp (avg a d))
  have pc (l) : P l ∈ C := (c.symm (avg a d l)).property
  have pe (l) : E (P l) = avg a d l := c.apply_symm_apply _
  have pf (l) : cocharacterRealCongr σ (P l) = P l := by
    apply congrArg Subtype.val (a₁ := (⟨_, central_congr h (pc l)⟩ : C)) (a₂ := ⟨_, pc l⟩)
    apply hb.1
    change E (cocharacterRealCongr σ (P l)) = E (P l)
    apply AddMonoidHom.ext
    intro χ
    refine (eval_congr h _ χ).trans ?_
    change E (P l) (a χ) = E (P l) χ
    rw [pe, avg_inv a d hper]
  have hx (x) (hfix : cocharacterRealCongr σ x = x) : E (P (E x)) = E x := by
    rw [pe]
    apply avg_invariant a d hd
    intro χ
    exact (eval_congr h x χ).symm.trans (by rw [hfix])
  constructor
  · refine ⟨⟨P, pc, pf, ?_, ?_, ?_⟩⟩
    · intro l χ
      rw [show restrictionEvaluation i (P l) = _ from pe l]
      exact avg_apply a d hd l χ
    · intro l χ
      rw [show restrictionEvaluation i (P l) = _ from pe l]
      apply avg_eq a d hd
      intro j
      rw [Function.iterate_fixed (show a χ.val = χ.val from χ.property) j]
    · intro x hxc hfix
      exact congrArg Subtype.val (hb.1 (a₁ := (⟨_, pc (E x)⟩ : C)) (a₂ := ⟨x, hxc⟩)
        (hx x hfix))
  · intro n e hw x hfix
    have he := hx x hfix
    constructor
    · intro hz y hy _
      apply (ho e hw x).mp _ y hy
      change E x = 0
      rw [← he, pe]
      apply AddMonoidHom.ext
      intro χ
      change (d : ℝ)⁻¹ * E x (total a d χ) = 0
      rw [show E x (total a d χ) = 0 from hz ⟨_, fixes_total a d hper χ⟩, mul_zero]
    · intro hz χ
      have hz' : E (x - P (E x)) = 0 := by rw [map_sub, he, sub_self]
      have hsub := (ho e hw _).mp hz' _ (pc (E x))
      rw [map_sub, inner_sub_right, hz _ (pc _) (pf _), zero_sub, neg_eq_zero] at hsub
      have hp : P (E x) = 0 := e.injective ((inner_self_eq_zero.mp hsub).trans (map_zero e).symm)
      rw [hp, map_zero] at he
      change E x χ.val = 0
      rw [← he]
      rfl

#check fixedCentralProjection

end Langlands.Stabilization.Local.WeightedPadic
