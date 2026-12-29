import Langlands.Endoscopy.Weighted.FacetInclusionTorus
import Langlands.Endoscopy.Weighted.FacetOriginFibre
import Langlands.Endoscopy.Weighted.FacetOriginGaloisLifts
import Langlands.Endoscopy.Weighted.FacetRationalLift
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Galois.Local.SeparableUnramifiedArithmeticProof

/-! # Rational lifts of toral reductions of the full fixer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open Langlands.GroupScheme LocalGalois.Separable IsLocalRing
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "kbar" => AlgebraicClosure k

/-- A lift of a residue by a root of unity of order prime to the residue characteristic. -/
def TameFrame.TeichLift (B : TameFrame A) (x : K) (z : kbar) : Prop :=
  B.ReducesTo x z ∧ ∃ n : ℕ, IsUnit (n : O) ∧ x ^ n = 1

namespace TameFrame.TeichLift

theorem unique {x y : K} {z : kbar} (hx : B.TeichLift x z) (hy : B.TeichLift y z) :
    x = y := by
  obtain ⟨⟨ix, rx⟩, m, hm, ex⟩ := hx
  obtain ⟨⟨iy, ry⟩, n, hn, ey⟩ := hy
  let a : O := ⟨x, ix⟩
  let b : O := ⟨y, iy⟩
  have ea : a ^ m = 1 := by
    apply Subtype.ext
    change (sepClosureIntegers F).subtype (a ^ m) = (sepClosureIntegers F).subtype 1
    rw [map_pow, map_one]
    exact ex
  have eb : b ^ n = 1 := by
    apply Subtype.ext
    change (sepClosureIntegers F).subtype (b ^ n) = (sepClosureIntegers F).subtype 1
    rw [map_pow, map_one]
    exact ey
  have er : IsLocalRing.residue O a = IsLocalRing.residue O b :=
    B.extensionIntegersResidue.injective (rx.trans ry.symm)
  have e : a = b := eq_of_pow_eq_one_of_sub_mem
    (show IsUnit ((m * n : ℕ) : O) by rw [Nat.cast_mul]; exact hm.mul hn)
    (by rw [pow_mul, ea, one_pow]) (by rw [Nat.mul_comm m n, pow_mul, eb, one_pow])
    (by rw [← residue_eq_zero_iff, map_sub, er, sub_self])
  exact congrArg Subtype.val e

theorem mul {x y : K} {z w : kbar} (hx : B.TeichLift x z) (hy : B.TeichLift y w) :
    B.TeichLift (x * y) (z * w) := by
  obtain ⟨rx, m, hm, ex⟩ := hx
  obtain ⟨ry, n, hn, ey⟩ := hy
  refine ⟨Facet.OriginCoords.reduces_mul rx ry, m * n, ?_, ?_⟩
  · rw [Nat.cast_mul]
    exact hm.mul hn
  · rw [mul_pow, pow_mul x m n, ex, one_pow, one_mul, Nat.mul_comm m n, pow_mul y n m, ey, one_pow]

theorem galois {x : K} {z : kbar} {τ : TameOperator k} {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ)
    (hx : B.TeichLift x z) : B.TeichLift (σ x) (τ.gamma z) := by
  obtain ⟨rx, n, hn, ex⟩ := hx
  exact ⟨Facet.OriginCoords.reduces_galois hσ rx, n, hn, by rw [← map_pow, ex, map_one]⟩

theorem exists_unit (P : TameGrading B) (z : kbarˣ) :
    ∃ x : Kˣ, B.TeichLift (x : K) (z : kbar) := by
  let a : O := fixedFieldIntegerInclusion F (P.teich z)
  have hr : B.integerResidue a = z := by
    change B.residue ((fixedFieldResidueEquiv F).symm
      (fixedFieldResidueEquiv F (IsLocalRing.residue _ (P.teich z)))) = _
    rw [RingEquiv.symm_apply_apply, P.residue_teich]
  obtain ⟨m, hm, he⟩ := P.teich_order z z.ne_zero
  let n := Nat.card k ^ m - 1
  have hn : IsUnit (n : O) := by
    rw [← residue_ne_zero_iff_isUnit]
    intro h
    have hn' : (n : kbar) = 0 := by
      rw [← map_natCast B.integerResidue, show B.integerResidue (n : O) =
        B.extensionIntegersResidue (IsLocalRing.residue O (n : O)) from rfl, h, map_zero]
    have hq : (Nat.card k : kbar) = 0 := by
      let := Fintype.ofFinite k
      rw [← map_natCast (algebraMap k kbar), Nat.card_eq_fintype_card,
        Nat.cast_card_eq_zero k, map_zero]
    rw [show n = Nat.card k ^ m - 1 from rfl, Nat.cast_sub (Nat.one_le_pow _ _ Nat.card_pos),
      Nat.cast_pow, hq, zero_pow hm.ne', Nat.cast_one, zero_sub] at hn'
    exact neg_ne_zero.mpr one_ne_zero hn'
  have ha : a ^ n = 1 := by
    unfold a n
    rw [← map_pow, he, map_one]
  have hu : IsUnit a := IsUnit.of_pow_eq_one ha (by
    intro e
    rw [e, Nat.cast_zero] at hn
    exact not_isUnit_zero hn)
  refine ⟨Units.map (sepClosureIntegers F).subtype.toMonoidHom hu.unit, ⟨a.property, hr⟩, n, hn, ?_⟩
  change (sepClosureIntegers F).subtype a ^ n = 1
  rw [← map_pow, ha, map_one]

end TameFrame.TeichLift

namespace Facet.Chart.OriginModel

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {C : Chart R P} {S : SplitChart R k}
  {t : Transport R k} {v : ToralPoint D ℚ}

private theorem teich_torus (C : Chart R P)
    (z : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar) :
    ∃ b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K, ∀ χ : D.X,
      B.TeichLift (Lie.characterValue (C.L.weight χ) b : K)
        (Lie.characterValue (S.L.weight χ) z : kbar) := by
  choose f hf using fun χ : D.X =>
    TameFrame.TeichLift.exists_unit P (Lie.characterValue (S.L.weight χ) z)
  let φ : D.X →+ Additive Kˣ := AddMonoidHom.mk' (fun χ => Additive.ofMul (f χ))
    fun χ ψ => by
      change Additive.ofMul (f (χ + ψ)) = Additive.ofMul (f χ * f ψ)
      apply congrArg Additive.ofMul
      apply Units.ext
      have h := hf (χ + ψ)
      have he : Lie.characterValue (S.L.weight (χ + ψ)) z =
          Lie.characterValue (S.L.weight χ) z * Lie.characterValue (S.L.weight ψ) z := by
        rw [map_add]
        unfold Lie.characterValue
        rw [← map_mul]
        exact congrArg _ (comp_groupHom_add z _ _)
      rw [he, Units.val_mul] at h
      exact TameFrame.TeichLift.unique h (TameFrame.TeichLift.mul (hf χ) (hf ψ))
  obtain ⟨b, hb⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq C.p.isSplitTorus
    (φ.comp C.L.weight.symm.toLinearMap.toAddMonoidHom)
  refine ⟨b, fun χ => ?_⟩
  rw [hb]
  change B.TeichLift (f (C.L.weight.symm (C.L.weight χ)) : K) _
  rw [LinearEquiv.symm_apply_apply]
  exact hf χ

private theorem torus_commute (b c : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    Commute (C.point b) (C.point c) := by
  have he := (Commute.all b c).map (affinePointsTarget C.p.toSplitPinning.torus.toGrp
    C.p.toSplitPinning.inclusion (CommAlgCat.of (CommRingCat.of K) K))
  exact ((he.map (Lie.affineBaseChangeEquiv F K C.G K)).map (MulAut.conj C.g))

private theorem eq_of_torus_pow {z z' : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar}
    {n : ℕ} (hp : (S.point z' * (S.point z)⁻¹) ^ (ringChar k ^ n) = 1) : z' = z := by
  have : Mono S.p.toSplitPinning.inclusion.hom.hom := S.p.isMaximalTorus.2.1.mono_overHom
  have he : (z' * z⁻¹) ^ (ringChar k ^ n) = 1 := by
    apply (cancel_mono S.p.toSplitPinning.inclusion.hom.hom).mp
    apply (Lie.affineBaseChangeEquiv k kbar S.G kbar).injective
    rw [MonObj.pow_comp, MonObj.mul_comp, GrpObj.inv_comp, MonObj.one_comp,
      map_pow, map_mul, map_inv, map_one]
    exact hp
  have : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have : CharP kbar (ringChar k) :=
    charP_of_injective_algebraMap (algebraMap k kbar).injective (ringChar k)
  apply mul_inv_eq_one.mp
  apply S.torus_ext
  intro χ
  apply Units.ext
  apply (iterateFrobenius kbar (ringChar k) n).injective
  have hχ := congrArg (fun b => (Lie.characterValue (S.L.weight χ) b : kbar)) he
  simpa only [iterateFrobenius_def, Lie.characterValue, MonObj.pow_comp, MonObj.one_comp,
    map_pow, map_one, Units.val_pow_eq_pow_val, Units.val_one, one_pow] using hχ

variable (M : C.OriginModel S)

/-- Two integral sections above the same reduction, one fixed by corrected
Galois action, give a discrepancy killed by a power of the residue characteristic. -/
private theorem translated_reduction_pow (σ : Gal(K/F)) (c : GeometricLie.Points K C.G)
    {a a' x : M.model.integralSections} (ha : M.IsGaloisImage σ c a a')
    (hx : M.IsGaloisImage σ c x x) (he : M.reduce a = M.reduce x) :
    ∃ n : ℕ, (M.reduce a' * (M.reduce a)⁻¹) ^ (ringChar k ^ n) = 1 := by
  have hy : M.IsGaloisImage σ c (a * x⁻¹) (a' * x⁻¹) := by
    apply (M.isGaloisImage_iff σ c _ _).mpr
    simp only [map_mul, map_inv, (M.isGaloisImage_iff σ c a a').mp ha,
      (M.isGaloisImage_iff σ c x x).mp hx]
  obtain ⟨n, hn⟩ := M.reduce_pow_eq_one_of_conj_galois σ c _ _ hy
    (by rw [map_mul, map_inv, he, mul_inv_cancel])
  exact ⟨n, by simpa only [map_mul, map_inv, he] using hn⟩

/-- The Teichmüller torus point above a toral fixer reduction is fixed by Galois.
The shift used in defining that reduction need only carry the fixer into the model. -/
private theorem teich_fixed (ht : C.Realizes t)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) (hle : C.fixer v ≤ M.integral h)
    (g : C.fixer v) {z : Lie.AffinePoints S.p.toSplitPinning.torus.toGrp kbar}
    (hz : M.fixerReduction h hle g = S.point z)
    {b : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hb : ∀ χ : D.X, B.TeichLift (Lie.characterValue (C.L.weight χ) b : K)
      (Lie.characterValue (S.L.weight χ) z : kbar))
    (a : M.model.integralSections)
    (ha : (sectionsEquiv C.G).symm (M.model.integralPointMap a) = C.point b)
    (hra : M.reduce a = S.point z) (σ : Gal(K/F)) : σ • C.point b = C.point b := by
  obtain ⟨τ, hσ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨b', eb, vb⟩ := ht.torus τ σ hσ b
  have hv (χ : D.X) : B.TeichLift (Lie.characterValue (C.L.weight (t.weight τ χ)) b' : K)
      (τ.gamma (Lie.characterValue (S.L.weight χ) z : kbar)) := by
    rw [← vb]
    exact TameFrame.TeichLift.galois hσ (hb χ)
  obtain ⟨a', z', ha', hr', hra'⟩ := M.torus b' (by
    intro χ
    obtain ⟨ψ, rfl⟩ := (t.weight τ).surjective χ
    exact (hv ψ).1.choose)
  have hi : M.IsGaloisImage σ (C.originCorrection h σ) a a' := by
    obtain ⟨h', eh, -⟩ := ht.torus τ σ hσ h
    have hc : Commute (C.originCorrection h σ) (C.point b') := by
      rw [originCorrection, eh]
      exact (torus_commute h b').mul_left (torus_commute h' b').inv_left
    rw [IsGaloisImage, ha, ha', MulEquiv.symm_apply_apply, eb, hc.eq, mul_inv_cancel_right]
  obtain ⟨x, rx, hx⟩ := M.exists_fixer_section_corrected hle g σ
  obtain ⟨n, hn⟩ := M.translated_reduction_pow σ _ hi (x := x) hx
    (hra.trans (rx.trans hz).symm)
  have he : z' = z := by
    apply eq_of_torus_pow (n := n) (S := S)
    change M.reduce a' = S.point z' at hra'
    rwa [hra', hra] at hn
  subst z'
  rw [eb]
  apply congrArg C.point
  apply EquivariantCharacterValueDescent.eq_of_characterValue_eq C.p.isSplitTorus
  intro φ
  obtain ⟨χ, rfl⟩ := C.L.weight.surjective φ
  obtain ⟨ψ, rfl⟩ := (t.weight τ).surjective χ
  apply Units.ext
  exact TameFrame.TeichLift.unique ⟨hr' _, (hv ψ).2⟩ (hb _)

/-- A toral reduction of an element of the full fixer is realized by a
rational point of the chart torus in that fixer. -/
theorem exists_onTorus_of_fixerReduction (ht : C.Realizes t)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) (hle : C.fixer v ≤ M.integral h)
    (g : C.fixer v) (hz : ∃ z, M.fixerReduction h hle g = S.point z) :
    ∃ b : C.fixer v, C.OnTorus b.val ∧ M.fixerReduction h hle b = M.fixerReduction h hle g := by
  obtain ⟨z, hz⟩ := hz
  obtain ⟨b, hb⟩ := teich_torus (S := S) C z
  obtain ⟨a, z', ha, hr, hra⟩ := M.torus b (fun χ => (hb χ).1.choose)
  have he : z' = z := by
    apply S.torus_ext
    intro χ
    exact Units.ext ((hr χ).choose_spec.symm.trans (hb χ).1.choose_spec)
  subst z'
  change M.reduce a = S.point z at hra
  have hfix := M.teich_fixed ht h hle g hz hb a ((MulEquiv.symm_apply_eq _).mpr ha) hra
  obtain ⟨b₀, hb₀⟩ := OriginFibre.exists_geometric C.G (C.point b) hfix
  have ht₀ : C.OnTorus b₀ := ⟨b, hb₀⟩
  have hgen (c : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
      M.model.integralPointMap a = conjugate (C.point c) b₀ := by
    change M.model.integralPointMap a =
      sectionsEquiv C.G (C.point c * geometricPoint C.G b₀ * (C.point c)⁻¹)
    rw [hb₀, (torus_commute c b).eq, mul_inv_cancel_right, ha]
  have hzero : C.Shift 0 1 := by
    intro r
    refine ⟨LiftGrade.tame_zero, ?_⟩
    change (Lie.characterValue _ (1 : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : K) =
      B.power 0 LiftGrade.tame_zero
    rw [CocharacterDatum.characterValue_one, Units.val_one, LiftGrade.power_zero]
  have hf : C.Fixes 0 b₀ := OriginFibre.integral_le_fixer M hzero
    (show b₀ ∈ M.integral 1 from ⟨a, hgen 1⟩)
  let x : C.fixer v := ⟨b₀, ht₀.fixes hf v⟩
  exact ⟨x, ht₀, (OriginFibre.reduction_eq_of_section M hle x a (hgen h)).trans
    (hra.trans hz.symm)⟩

end Facet.Chart.OriginModel

end Langlands.Endoscopy.Weighted
