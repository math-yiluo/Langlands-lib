import Langlands.Endoscopy.MW.CentreGalois
import Langlands.Endoscopy.MW.SemiCentreProof
import Langlands.GroupScheme.Rational.NormalizerGaloisAction
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # Corrected field automorphisms on the twisted centre -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison
universe u

attribute [local instance] SplitPinning.towerAffine SplitPinning.towerFiniteType

namespace CentralFibre
open private points_inner points_trans from Langlands.Endoscopy.MW.CentralTransportProof

/-- Simultaneous comparison of the group and space maps by one inner correction. -/
theorem Represents.adjust {k : Type u} [Field k] [IsAlgClosed k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {p : SplitPinning G} {q : SplitPinning H} {α : G ≅ G} {β : H ≅ H} {σ : k ≃+* k}
    {f f' : rationalPoints G ≃* rationalPoints H} {D D' : rationalPoints G → rationalPoints H}
    {c : Centre p α → Centre q β} (hc : Represents p q α β D c)
    (hf : SemiPin p q σ f) (hf' : SemiPin p q σ f') (z : rationalPoints H)
    (h : ∀ x, f' x = z * f x * z⁻¹) (hd : ∀ x, D' x = adjustPoint β z (D x)) :
    Represents p q α β D' c := by
  have e : f.trans (rationalPoints.mapEquiv (H.innerIso z)) = f' := by
    apply MulEquiv.ext
    intro x
    rw [MulEquiv.trans_apply, points_inner, h]
  have hz := correction_central hf z (e.symm ▸ hf')
  rw [funext hd]
  exact hc.central ⟨z, hz⟩

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : SplitPinning (baseChanged F k G)} (α : G ≅ G)
  {σ τ : k ≃ₐ[F] k} {v w : rationalPoints (baseChanged F k G)}

local notation "β" => CategoryTheory.Functor.mapIso (baseChange (baseMap F k)) α
local notation "ρ" => rationalConjugate F k G

omit [IsAffineHom G.X.hom] in
theorem conjugate_twist (σ : k ≃ₐ[F] k) (x : rationalPoints (baseChanged F k G)) :
    ρ σ (rationalPoints.mapEquiv β x) = rationalPoints.mapEquiv β (ρ σ x) :=
  rationalConjugate_naturality F k α.hom σ x

omit [IsAffineHom G.X.hom] in
theorem corrected_twoSided (σ : k ≃ₐ[F] k) (v : rationalPoints (baseChanged F k G)) :
    TwoSided β β ((ρ σ).trans (MulAut.conj v)) (adjustPoint β v ∘ ρ σ) := by
  intro x y
  simp only [Function.comp_apply, adjustPoint, MulEquiv.trans_apply, MulAut.conj_apply,
    map_mul, map_inv, conjugate_twist]
  constructor <;> group

omit [IsAffineHom G.X.hom] in
theorem corrected_comp (σ τ : k ≃ₐ[F] k) (v w : rationalPoints (baseChanged F k G)) :
    adjustPoint β (v * ρ σ w) ∘ ρ (σ * τ) =
      (adjustPoint β v ∘ ρ σ) ∘ (adjustPoint β w ∘ ρ τ) := by
  funext x
  simp only [Function.comp_apply, adjustPoint, rationalConjugate_mul, map_mul, map_inv,
    conjugate_twist]
  group

variable [IsAlgClosed k]

private def Lifted {H : GroupScheme (Spec (CommRingCat.of k))}
    (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (f : MulAut (rationalPoints H)) : Prop :=
  ∃ E : (Over.pullback b).mapGrp.obj H ≅ H, ∀ x : rationalPoints H,
    f x = baseChangeBasePoint b H x ≫ E.hom.hom.hom

private theorem align_scalar {H : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] (q : SplitPinning H) (s : k ≃+* k)
    (f : MulAut (rationalPoints H))
    (h : Lifted (Spec.map (CommRingCat.ofHom s.toRingHom)) f) :
    ∃ v, SemiPin q q s (f.trans (MulAut.conj v)) := by
  obtain ⟨E, hE⟩ := h
  let D : (baseChange (Spec.map (CommRingCat.ofHom s.toRingHom))).obj H ≅ H := E
  obtain ⟨v, a, ha⟩ := alignment (q.baseChangeAlong s) q D
  refine ⟨v, a, fun x => ?_⟩
  rw [ha, points_trans, points_inner, MulEquiv.trans_apply, MulAut.conj_apply, hE]
  rfl

omit [IsAlgClosed k] [IsAffineHom G.X.hom] [Algebra F k] in
private theorem lifted_of_descent (b : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of F))
    (a : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of k)) (ha : a ≫ b = b)
    (G : GroupScheme (Spec (CommRingCat.of F)))
    (f : MulAut (rationalPoints ((baseChange b).obj G)))
    (hf : ∀ n : rationalPoints ((baseChange b).obj G), f n =
      baseChangeBasePoint a ((baseChange b).obj G) n ≫
        (descentBaseChangeIso b a ha G).hom.hom.hom) :
    Lifted a f := ⟨descentBaseChangeIso b a ha G, hf⟩

omit [IsAlgClosed k] [IsAffineHom G.X.hom] in
private theorem lifted_galois (σ : k ≃ₐ[F] k) : Lifted (galoisBaseMap F k σ) (ρ σ) :=
  lifted_of_descent (algebraBaseMap F k) (galoisBaseMap F k σ) (galoisBaseMap_over F k σ)
    G (ρ σ) (rationalConjugate_eq_baseChange_descent (G := G) F k σ)

theorem exists_correction (p : SplitPinning (baseChanged F k G)) (σ : k ≃ₐ[F] k) :
    ∃ v, IsCorrection p σ v := by
  apply align_scalar p σ.toRingEquiv (ρ σ)
  have h : Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom) = galoisBaseMap F k σ := rfl
  rw [h]
  exact lifted_galois σ

theorem IsCorrection.mul (hv : IsCorrection p σ v) (hw : IsCorrection p τ w) :
    IsCorrection p (σ * τ) (v * ρ σ w) := by
  have e := SemiPin.comp hw hv
  have h : ((ρ τ).trans (MulAut.conj w)).trans ((ρ σ).trans (MulAut.conj v)) =
      (ρ (σ * τ)).trans (MulAut.conj (v * ρ σ w)) := by
    apply MulEquiv.ext
    intro x
    simp only [MulEquiv.trans_apply, MulAut.conj_apply, rationalConjugate_mul]
    simp only [map_mul, map_inv]
    group
  rw [h] at e
  exact e

variable [LocallyOfFiniteType G.X.hom]

theorem exists_perm (p : SplitPinning (baseChanged F k G)) (σ : k ≃ₐ[F] k) :
    ∃ a : Equiv.Perm (GeometricCentre p α), ∀ v, IsCorrection p σ v →
      Represents p p β β (adjustPoint β v ∘ ρ σ) a := by
  obtain ⟨v, hv⟩ := exists_correction p σ
  obtain ⟨a, ha, _⟩ := (semiCentre p p σ.toRingEquiv β β _ _ hv
    (corrected_twoSided α σ v)).2.1
  refine ⟨a, fun w hw => ha.adjust hv hw (w * v⁻¹) ?_ ?_⟩
  · intro x
    simp only [MulEquiv.trans_apply, MulAut.conj_apply]
    group
  · intro x
    simp only [Function.comp_apply, adjustPoint, map_mul, map_inv]
    group

end CentralFibre
open CentralFibre

theorem centreGalois : CentreGaloisStatement.{u} := by
  intro F k _ _ _ _ G _ _ p α
  refine ⟨exists_correction p, fun _ _ _ _ hv hw => hv.mul hw, ?_⟩
  choose A hA using exists_perm α p
  have hm : ∀ σ τ, A (σ * τ) = A σ * A τ := by
    intro σ τ
    obtain ⟨v, hv⟩ := exists_correction p σ
    obtain ⟨w, hw⟩ := exists_correction p τ
    have h := hA (σ * τ) _ (hv.mul hw)
    rw [corrected_comp α] at h
    exact Equiv.ext (congrFun (h.unique ((hA τ w hw).comp (hA σ v hv))))
  have h1 : A 1 = 1 := by
    apply mul_left_cancel (a := A 1)
    rw [← hm, mul_one, mul_one]
  refine ⟨⟨⟨A, h1⟩, hm⟩, hA, fun B hB => ?_⟩
  apply MonoidHom.ext
  intro σ
  obtain ⟨v, hv⟩ := exists_correction p σ
  exact Equiv.ext (congrFun ((hB σ v hv).unique (hA σ v hv)))

end Langlands.Endoscopy.MW
