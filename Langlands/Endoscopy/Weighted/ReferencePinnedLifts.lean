import Langlands.Endoscopy.Weighted.ReferenceTitsAction
import Langlands.Endoscopy.TransferFactor.ChiDataCochain

/-! # Geometric and dual Tits actions for the absolute words -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted.AbsoluteWord.TitsAction
open GroupScheme Group.RootBase TransferFactor LinearAlgebra.RootDatumEllipticDescent
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option backward.isDefEq.respectTransparency false

section Geometric
open TransferFactor.Splitting
variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
private local instance : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
private local instance : p.rootDatum.IsReduced := p.isReduced

private theorem section_simple {v : p.rootDatum.weylGroup → normalizerPoints p.inclusion}
    (h : IsCanonicalTitsSection p v) (i : p.base.support) : v (simple p.base i) = p.titsNormalizerPoint i := by
  have he : len p.base (simple p.base i) = 1 := by
    simpa [len_one] using (len_mul_ofIdx p.base 1 i.property).1 (by
      rw [map_one,Equiv.Perm.one_apply]; exact RootPairing.Base.isPos_of_mem_support i.property)
  have hv : v ([i].map (simple p.base)).prod = ([i].map p.titsNormalizerPoint).prod :=
    h.2.1 [i] ((minimal_iff p.base [i]).mpr (by simp [he]))
  simpa only [List.map_singleton,List.prod_singleton] using hv

/-- Specialize the canonical section defect to the square of a simple reflection. -/
theorem simple_square (i : p.base.support) :
    (p.titsNormalizerPoint i).val * (p.titsNormalizerPoint i).val =
      rationalPoints.map p.inclusion (corootValue p i (-1)) := by
  obtain ⟨v,h⟩ := canonicalTitsProduct K G p
  have he : v 1 = 1 := h.2.1 [] (fun _ _ => Nat.zero_le _)
  have hi : p.base.IsPos i := RootPairing.Base.isPos_of_mem_support i.property
  let w := simple p.base i
  have hw : w * w = 1 := ofIdx_mul_self _ _
  have hwi : w⁻¹ = w := ofIdx_inv _ _
  have hwv : v w = p.titsNormalizerPoint i := section_simple p h i
  have hv := h.2.2 w w
  rw [hwv,hw,he,Subgroup.coe_one,mul_one,hwi,inv_one] at hv
  rw [hv]
  apply congrArg (rationalPoints.map p.inclusion)
  rw [finprod_eq_single _ i.val]
  · rw [finprod_eq_if,ite_eq_left]
    · rfl
    · exact ⟨hi,fun h => (isPos_reflectionPerm_self_iff p.base i).mp h hi,hi⟩
  · intro a ha
    rw [finprod_eq_if,ite_eq_right]
    exact fun h => ha (eq_of_isPos_of_not_isPos_reflectionPerm p.base i.property h.1 h.2.1)

theorem simple_label (i : p.base.support) (a : p.rootIndex) :
    (p.titsNormalizerPoint i).val * rationalPoints.map p.inclusion (corootValue p a (-1)) =
      rationalPoints.map p.inclusion (corootValue p (p.rootDatum.reflectionPerm i a) (-1)) *
        (p.titsNormalizerPoint i).val := by
  have hc := mul_inv_eq_iff_eq_mul.mp
    (p.conj_map_inclusion (p.titsNormalizerPoint i) (corootValue p a (-1)))
  have hw : weylAction p.inclusion (p.titsNormalizerPoint i) = (simple p.base i).val.weightEquiv := by
    rw [p.weylAction_titsNormalizerPoint]
    exact LinearEquiv.toLinearMap_inj.mp rfl
  rw [corootValue_map p _ _ hw] at hc
  exact hc

variable {L H : Type} [Group L] [Group H] [MulDistribMulAction L H]
  (f : L →* p.rootDatum.Aut)

/-- The geometric data are evaluated in any image of the geometric points,
with the action tested on the pinned representatives and coroot signs. -/
def geometric (lift : p.rootDatum.weylGroup →* L) (hl : ∀ w, f (lift w) = w.val)
    (e : rationalPoints G →* H)
    (hr : ∀ (g : L) (i : p.base.support), g • e (p.titsNormalizerPoint i).val =
      e (p.titsNormalizerPoint (starSimple p.base (f g) i)).val)
    (ht : ∀ (g : L) i, g • e (rationalPoints.map p.inclusion (corootValue p i (-1))) =
      e (rationalPoints.map p.inclusion (corootValue p ((basedProj p.base (f g)).indexEquiv i) (-1)))) :
    Lifts (G := H) (U := rationalPoints p.torus.toGrp) p.base f where
  lift := lift
  projects := hl
  j := e.comp (rationalPoints.map p.inclusion)
  t i := corootValue p i (-1)
  s i := e (p.titsNormalizerPoint i).val
  v w := e ((canonicalTitsProduct K G p).choose w).val
  reduced l he := by
    have h := (canonicalTitsProduct K G p).choose_spec.2.1 l ((minimal_iff p.base l).mpr he)
    change e ((canonicalTitsProduct K G p).choose (l.map (simpleReflection p)).prod).val = _
    rw [h]
    change e ((normalizerPoints p.inclusion).subtype (l.map p.titsNormalizerPoint).prod) = _
    rw [map_list_prod,map_list_prod,List.map_map,List.map_map]
    rfl
  square i := by rw [← map_mul,simple_square]; rfl
  opposite i := by rw [corootValue_neg,← map_inv,inv_neg_one]
  label i a := by simp only [MonoidHom.comp_apply,← map_mul,simple_label]
  rootAction := hr
  torusAction := ht
end Geometric

section Dual
open Parameter DualTits
variable {I X Y L W : Type} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  [Finite I] [P.IsReduced] {b : P.Base} [Group W] {n : ℕ} {grp : Subgroup (ComplexGL n × W)}
  {j : (Multiplicative Y →* ℂˣ) →* ComplexGL n} {x : I → Multiplicative ℂ →* ComplexGL n}
  [Group L] [MulDistribMulAction L (ComplexGL n)] (f : L →* P.Aut)

omit [Finite I] [P.IsReduced] in
theorem aut_sign (g : P.Aut) (i : I) : autDual P g (tensorPoint P.toLinearMap (-1) (P.root i)) =
    tensorPoint P.toLinearMap (-1) (P.root (g.indexEquiv i)) := by
  rw [← RootPairing.Hom.root_weightMap_apply]
  refine MonoidHom.ext fun y => ?_
  change (-1 : ℂˣ) ^ (P.toLinearMap (P.root i) (g.toHom.coweightMap (Multiplicative.toAdd y))) =
    (-1 : ℂˣ) ^ (P.toLinearMap (g.weightEquiv (P.root i)) (Multiplicative.toAdd y))
  rw [RootPairing.Equiv.toLinearMap_weightEquiv]
  rfl

/-- Pinning preservation on the torus and the positive simple root maps
suffices for the dual action. -/
def dual (lift : P.weylGroup →* L) (hl : ∀ w, f (lift w) = w.val)
    (s : SimpleLifts grp b j x) (hr : ∀ a ∈ b.support, IsDualRootHom grp j (P.coroot a) (x a))
    (ha : ∀ g : L, ∃ c : ComplexGL n, ∃ w : W, (c,w) ∈ grp ∧
      (∀ z, g • z = c * z * c⁻¹) ∧
      (∀ t, c * j t * c⁻¹ = j (autDual P (basedProj b (f g)) t)) ∧
      ∀ a ∈ b.support, ∀ z, c * x a z * c⁻¹ = x ((basedProj b (f g)).indexEquiv a) z) :
    Lifts (G := ComplexGL n) (U := Multiplicative Y →* ℂˣ) b f where
  lift := lift
  projects := hl
  j := j
  t i := tensorPoint P.toLinearMap (-1) (P.root i)
  s := simpleTits s
  v := tits s
  reduced _ h := tits_eq s h
  square := simpleTits_sq hr s
  opposite i := by rw [P.root_eq_neg_iff.mpr rfl,← tensorPoint_inv,inv_neg_one]
  label i a := by
    have h := mul_inv_eq_iff_eq_mul.mp (simpleTits_conj s i (tensorPoint P.toLinearMap (-1) (P.root a)))
    rw [weylDual_tensorPoint_root] at h
    exact h
  rootAction g i := by
    obtain ⟨c,w,hc,he,ht,hx⟩ := ha g
    rw [he]
    exact simpleTits_conj_aut s hc ht (fun a h => (basedProj_mem b (f g) a).mp h) hx i
  torusAction g i := by
    obtain ⟨c,w,hc,he,ht,hx⟩ := ha g
    rw [he,ht,aut_sign]
end Dual
end Langlands.Endoscopy.Weighted.AbsoluteWord.TitsAction
