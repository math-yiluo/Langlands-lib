import Langlands.Global.AdelicCharacterParameterPullback
import Langlands.Global.AdelicEisensteinPositiveParametersProof
import Langlands.Global.AdelicExponentPolynomialIntegral
import Langlands.Global.AdelicNestedSplitComponents
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof
import Langlands.Global.AdelicWeylParameterEquivalence

/-! # Restriction of polynomial orbits along nested standard parabolics -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints

/-- Complex parameter pullback is bijective for an injective integral character
restriction of finite index. -/
theorem AdelicGroupPoints.parameterRestrict_bijective_of_finiteIndex
    {F : Type u} [Field F] {H B : GroupScheme (Spec (CommRingCat.of F))}
    (i : B ⟶ H) (hi : Function.Injective (characterRestrict i))
    (hindex : (characterRestrict i).range.FiniteIndex) :
    Function.Bijective (parameterRestrict i) := by
  refine ⟨?_, ?_⟩
  · change Function.Injective ((characterRestrict i).toIntLinearMap.lTensor ℂ)
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hi
  · intro ν
    induction ν using TensorProduct.inductionOn with
    | tmul z χ =>
      let d := (characterRestrict i).range.index
      have hd : (d : ℂ) ≠ 0 := by exact_mod_cast hindex.index_ne_zero
      refine ⟨(z / (d : ℂ)) ⊗ₜ[ℤ] characterIndexLift F H B i hi χ, ?_⟩
      rw [complexCharacterParameterPullback_tmul, restrict_characterIndexLift]
      change (z / (d : ℂ)) ⊗ₜ[ℤ] (d • χ) = z ⊗ₜ[ℤ] χ
      rw [← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      have hscale : (d : ℤ) • (z / (d : ℂ)) = z := by
        rw [Nat.cast_smul_eq_nsmul ℤ, nsmul_eq_mul, mul_comm, div_mul_cancel₀ _ hd]
      rw [hscale]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩

namespace StandardParabolicFamily

section Restriction

variable {F : Type u} [Field F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "splitInclusion[" j "]" => (fam.a j ≫ fam.l j)

private theorem splitRestriction_injective (p : Idx) :
    Function.Injective (characterRestrict splitInclusion[p]) :=
  characterRestrict_splitComponent_injective
    (⟨⟨fam.T, fam.i, fam.ν, p.val, fam.f p⟩, fam.isCompatible p⟩ :
      ParabolicRootPresentation (fam.p p) (fam.l p) (fam.a p))

private theorem splitRestriction_finiteIndex (p : Idx) :
    (characterRestrict splitInclusion[p]).range.FiniteIndex := by
  have hsurj := (fam.isCompatible p).levi.characterRestrict_bijective.surjective
  have hrange : (characterRestrict splitInclusion[p]).range =
      (characterRestrict (fam.a p)).range := by
    rw [characterRestrict_comp, AddMonoidHom.range_comp,
      AddMonoidHom.range_eq_top.mpr hsurj, AddSubgroup.map_top]
  rw [hrange]
  exact (fam.isCompatible p).splitComponent.finiteIndex_range_characterRestrict
    (fam.isCompatible p).levi.isConnectedReductive

private def splitParameterEquiv (p : Idx) :
    ComplexCharacterParameter F (fam.P p) ≃ₗ[ℂ] ComplexCharacterParameter F (fam.A p).toGrp :=
  LinearEquiv.ofBijective (parameterRestrict splitInclusion[p])
    (parameterRestrict_bijective_of_finiteIndex _
      (fam.splitRestriction_injective p) (fam.splitRestriction_finiteIndex p))

local notation "nestedInclusion[" j ", " h "]" =>
  (CommGroupScheme.groupHom (fam.nestedSplitComponentHom h) ≫ splitInclusion[j])

/-- Restrict a raw exponent of `Q` to `A_P`, viewed as a parameter of `P`. -/
def nestedExponentRestrict {q p : Idx} (hQP : q ≤ p) :
    ComplexCharacterParameter F (fam.P q) →ₗ[ℂ] ComplexCharacterParameter F (fam.P p) :=
  (fam.splitParameterEquiv p).symm.toLinearMap.comp (parameterRestrict nestedInclusion[q, hQP])

/-- The parameter of `P` restricts to the pullback of the original `Q`-exponent
on the actual split component of `P`. -/
theorem parameterRestrict_nestedExponentRestrict {q p : Idx} (hQP : q ≤ p)
    (ν : ComplexCharacterParameter F (fam.P q)) :
    parameterRestrict splitInclusion[p] (fam.nestedExponentRestrict hQP ν) =
      parameterRestrict nestedInclusion[q, hQP] ν :=
  (fam.splitParameterEquiv p).apply_symm_apply _

private def nestedLogMap {q p : Idx} (hQP : q ≤ p) :
    RealCharacterDual F (fam.P p) →ₗ[ℝ] RealCharacterDual F (fam.P q) :=
  (realCharacterDualMap F (fam.A p).toGrp (fam.P q) nestedInclusion[q, hQP]).comp
    (realCharacterDualExtend F (fam.P p) (fam.A p).toGrp splitInclusion[p]
      (fam.splitRestriction_injective p))

variable [NumberField F]

private theorem exists_nestedExponentRestrict_point {q p : Idx} (hQP : q ≤ p)
    (a : fam.positiveSplitComponent p) :
    ∃ b : fam.positiveSplitComponent q,
      map F (fam.P q) G (fam.p q) b = map F (fam.P p) G (fam.p p) a ∧
      characterLog F (fam.P q) b = fam.nestedLogMap hQP (characterLog F (fam.P p) a) ∧
      ∀ ν : ComplexCharacterParameter F (fam.P q),
        parameterPower F (fam.P p) (fam.nestedExponentRestrict hQP ν) a =
          parameterPower F (fam.P q) ν b := by
  obtain ⟨x, hx, hxa⟩ := a.property
  have ha : map F (fam.A p).toGrp (fam.P p) splitInclusion[p] x = a := hxa
  let c := fam.nestedSplitComponentHom hQP
  let b := AdelicGroupPoints.map F (fam.A p).toGrp (fam.P q) nestedInclusion[q, hQP] x
  have hb : b ∈ fam.positiveSplitComponent q := by
    refine ⟨map F (fam.A p).toGrp (fam.A q).toGrp (CommGroupScheme.groupHom c) x,
      PositiveRealTorus.map_intrinsicSubgroup_le F (fam.A p) (fam.A q) c ⟨x, hx, rfl⟩, ?_⟩
    exact (map_comp_apply_of_hom (p := splitInclusion[q]) (CommGroupScheme.groupHom c) x).symm
  refine ⟨⟨b, hb⟩, ?_, ?_, fun ν => ?_⟩
  · have he : nestedInclusion[q, hQP] ≫ fam.p q = splitInclusion[p] ≫ fam.p p := by
      calc
        nestedInclusion[q, hQP] ≫ fam.p q =
            ((CommGroupScheme.groupHom c ≫ fam.a q ≫ fam.l q ≫
              fam.nestedParabolicHom hQP) ≫ fam.p p) := by
          simp only [c, Category.assoc, fam.nestedParabolicHom_comp hQP]
        _ = splitInclusion[p] ≫ fam.p p :=
          congrArg (fun i : (fam.A p).toGrp ⟶ fam.P p => i ≫ fam.p p)
            (fam.nestedSplitComponentHom_parabolic_comp hQP)
    change map F (fam.P q) G (fam.p q) b = _
    rw [← ha, show b = AdelicGroupPoints.map F _ _ nestedInclusion[q, hQP] x from rfl,
      ← map_comp_apply_of_hom, ← map_comp_apply_of_hom, he]
  · let : (characterRestrict splitInclusion[p]).range.FiniteIndex :=
      fam.splitRestriction_finiteIndex p
    change characterLog F (fam.P q) b = _
    dsimp only [b]
    rw [← ha, characterLog_map, characterLog_map]
    simp only [nestedLogMap, LinearMap.comp_apply, realCharacterDualExtend_map]
  · change _ = parameterPower F (fam.P q) ν b
    rw [← ha, ← parameterPower_pullback, fam.parameterRestrict_nestedExponentRestrict hQP]
    exact parameterPower_pullback nestedInclusion[q, hQP] ν x

/-- A `Q`-polynomial orbit along the positive split component restricts to the
positive split component of `P` with the same degree bound. -/
def NestedPolynomialOrbitRestrictionStatement : Prop :=
  ∀ (q p : Idx) (hQP : q ≤ p) (ν : ComplexCharacterParameter F (fam.P q)) (k : ℕ)
    (f : AdelicGroupPoints F G → ℂ),
    fam.HasPolynomialOrbit q ν k f →
      fam.HasPolynomialOrbit p (fam.nestedExponentRestrict hQP ν) k f

theorem nestedPolynomialOrbitRestriction : fam.NestedPolynomialOrbitRestrictionStatement := by
  intro q p hQP ν k f hf g
  obtain ⟨poly, hp, he⟩ := hf g
  refine ⟨poly ∘ fam.nestedLogMap hQP, polynomialFunctions_comp_linear _ hp, fun a ha => ?_⟩
  obtain ⟨b, hambient, hlog, hvalue⟩ := fam.exists_nestedExponentRestrict_point hQP ⟨a, ha⟩
  have hw := hvalue (-ν)
  rw [map_neg] at hw
  simp only [unnormalizedAction] at he ⊢
  change f (map F (fam.P p) G (fam.p p) a * g) *
    parameterPower F (fam.P p) (-(fam.nestedExponentRestrict hQP ν)) a =
      poly (fam.nestedLogMap hQP (characterLog F (fam.P p) a))
  rw [hw, ← hambient, ← hlog]
  exact he b b.property

end Restriction

section Normalization

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {q p : StandardIndex F G fam.i fam.ν}

/-- Restricting the half-modulus parameter of `Q` to the outer split component
gives the half-modulus parameter of `P`. -/
theorem nestedExponentRestrict_halfModulusParameter (hQP : q ≤ p) :
    fam.nestedExponentRestrict hQP (halfModulusParameter F (fam.P q)) =
      halfModulusParameter F (fam.P p) := by
  let r : ParabolicRootPresentation (fam.p p) (fam.l p) (fam.a p) :=
    ⟨⟨fam.T, fam.i, fam.ν, p.val, fam.f p⟩, fam.isCompatible p⟩
  apply (eisensteinPositiveParameters F G (fam.P p) (fam.M p) (fam.A p)
    (fam.p p) (fam.l p) (fam.a p) r).2
  funext a
  obtain ⟨b, hab, -, hv⟩ := fam.exists_nestedExponentRestrict_point hQP a
  exact (hv _).trans (standardNestedHalfModulusCompatibility F G fam q p hQP a b hab)

end Normalization

end StandardParabolicFamily

end Langlands.Global
