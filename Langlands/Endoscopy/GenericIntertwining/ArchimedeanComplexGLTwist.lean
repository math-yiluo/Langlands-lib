import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLTransport
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexLeviAssembly
import Langlands.Representation.Archimedean.ComplexStandardDeterminantTwist
import Langlands.Representation.Archimedean.ComplexLargeStandardIrreducibleReduction
import Langlands.Representation.Archimedean.PairBlockExponent

/-! # Imaginary determinant twists of complex Hilbert GL parameters -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
  Langlands.LocalFactor.Archimedean
open ComplexDeterminantTwist
open scoped Matrix.Norms.Operator Manifold ContDiff TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe w
variable {n : ℕ} {π : HilbertRepresentation.{0,w} (GeneralLinear n ℂ)} {ds es : List ComplexCharacterData}

local notation "I" => matrixModel ℂ n
local notation "K" => unitaryCompact ℂ n
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- Transport a complex Hilbert parameter along a change whose action on the
standard modules is given by an explicit compact-finite equivalence. -/
theorem IsComplexHilbertParameter.change (h : IsComplexHilbertParameter π ds)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (D : BlockChange ℂ n)
    (hr : es.length = n) (ho : Langlands.Archimedean.IsComplexLanglandsOrdered es)
    (e : kFiniteFunctions (complexStandardModule n ds) K ≃ₗ[ℂ]
      kFiniteFunctions (complexStandardModule n es) K)
    (hK : ∀ (k : U) v, complexStandardRep n es k (e v) =
      e (complexStandardRep n ds (D.onK k) v))
    (hX : ∀ (X : M) v, complexStandardLie n es ((1 : ℂ) ⊗ₜ[ℝ] X) (e v) =
      e (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] (mfderiv I I D.α 1 X)) v) +
        Archimedean.rightDerivative I X D.χ 1 • e v) :
    IsComplexHilbertParameter (D.change π) es := by
  obtain ⟨b, _, hb, _, _, A, hA, ha⟩ := h
  obtain ⟨b', hb', he'⟩ := exists_irreducibleAdmissibleBlock (glComplex n)
    (glComplex_maximalCompact n) rfl (D.change π) (D.unitary π hu) (D.irreducible π hi)
  obtain ⟨m, hm, hmK, hmX⟩ := D.exists_map π (b := b) (b' := b') hb he'
  let B := m.comp (A.comp e.symm.toLinearMap)
  have hB (v) : B (e v) = m (A v) := by simp [B]
  refine ⟨b', hb', he', hr, ho, B, ?_, ?_, ?_⟩
  · intro h0
    apply hA
    apply LinearMap.ext
    intro v
    apply hm
    rw [← hB, h0, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  · intro k f
    obtain ⟨hf, eq⟩ := (isComplexStandardIntertwining_id n es).1 k f
    refine ⟨hf, ?_⟩
    rw [show (⟨_, hf⟩ : kFiniteFunctions (complexStandardModule n es) K) = _ from eq]
    obtain ⟨v, rfl⟩ := e.surjective f
    rw [LinearMap.id_apply, hK, hB, hB, ha.map_complexStandardRep, hmK]
  · intro X f
    obtain ⟨hf, eq⟩ := (isComplexStandardIntertwining_id n es).2 X f
    refine ⟨hf, ?_⟩
    rw [show (⟨_, hf⟩ : kFiniteFunctions (complexStandardModule n es) K) = _ from eq]
    obtain ⟨v, rfl⟩ := e.surjective f
    rw [LinearMap.id_apply, hX, map_add, map_smul, hB, hB, ha.map_complexStandardLie, hmX]

theorem complex_det_character (s : ℂ) (g : GeneralLinear n ℂ) :
    detCharacter (characterOfParams 0 s).character g =
      (‖(g : M).det‖ : ℂ) ^ (2 * s) := by
  rw [detCharacter, ComplexCharacterData.character_eq, characterOfParams_weight,
    characterOfParams_exponent, zpow_zero, one_mul]
  rfl

theorem complex_det_character_compact (s : ℂ) {k : GeneralLinear n ℂ} (hk : k ∈ K) :
    detCharacter (characterOfParams 0 s).character k = 1 := by
  have hn : ‖(k : M).det‖ = 1 := CStarRing.norm_of_mem_unitary (Matrix.det_of_mem_unitary hk)
  rw [complex_det_character, hn, Complex.ofReal_one, Complex.one_cpow]

/-- The imaginary determinant character in the complex absolute value convention. -/
def complexTwist (n : ℕ) (s : ℂ) (hs : s.re = 0) : BlockChange ℂ n where
  α := MonoidHom.id _
  surj := Function.surjective_id
  smooth := contMDiff_id
  compact := fun h => h
  χ := ⟨⟨detCharacter (characterOfParams 0 s).character,
    detCharacter_one (n := n) (characterOfParams 0 s).character⟩,
    detCharacter_mul (n := n) (characterOfParams 0 s).character⟩
  smoothχ := contMDiff_detCharacter (n := n) (characterOfParams 0 s).character
  norm := fun g => ComplexClassical.norm_character_of_exponent_re_zero
    (d := characterOfParams 0 s) hs (GeneralLinear.determinant g)
  trivial := fun hk => complex_det_character_compact s hk

private theorem position_mul (d : ComplexCharacterData) (ds : List ComplexCharacterData)
    (hr : ds.length = n) (i : Fin n) (z : ℂˣ) :
    complexPositionCharacter (ds.map fun c => c.mul d) i z =
      complexPositionCharacter ds i z * (d.character z : ℂ) :=
  complexPositionCharacter_map_mul d ds i (hr.symm ▸ i.2) z

private def forward (d : ComplexCharacterData) (ds : List ComplexCharacterData)
    (hr : ds.length = n) :=
  @ComplexDeterminantTwist.kFiniteDetMul n d.character (complexPositionCharacter ds)
    (complexPositionCharacter (ds.map fun c => c.mul d)) (position_mul d ds hr)

private def backward (d : ComplexCharacterData) (ds : List ComplexCharacterData)
    (hr : ds.length = n) :=
  @ComplexDeterminantTwist.kFiniteDetMul n d.character⁻¹
    (complexPositionCharacter (ds.map fun c => c.mul d))
    (complexPositionCharacter ds) (complexPositionCharacter_map_mul_inv d ds hr)

/-- Multiply each inducing character by `d`, with inverse given by the reciprocal
determinant character on principal-series functions. -/
def complexDetEquiv (d : ComplexCharacterData) (ds : List ComplexCharacterData)
    (hr : ds.length = n) :
    kFiniteFunctions (complexStandardModule n ds) K ≃ₗ[ℂ]
      kFiniteFunctions (complexStandardModule n (ds.map fun c => c.mul d)) K where
  toLinearMap := forward d ds hr
  invFun := backward d ds hr
  left_inv := by
    intro f
    apply Subtype.ext
    funext g
    change detCharacter d.character⁻¹ g * (detCharacter d.character g * f.val g) = f.val g
    rw [← mul_assoc, detCharacter_inv_mul, one_mul]
  right_inv := by
    intro f
    apply Subtype.ext
    funext g
    change detCharacter d.character g * (detCharacter d.character⁻¹ g * f.val g) = f.val g
    rw [← mul_assoc, mul_comm (detCharacter d.character g), detCharacter_inv_mul, one_mul]

theorem IsBoundedComplex.twist (h : IsBoundedComplex ds) (s : ℂ) (hs : s.re = 0) :
    IsBoundedComplex (ds.map fun d => d.mul (characterOfParams 0 s)) := by
  intro d hd
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd
  rw [ComplexCharacterData.exponent_mul, characterOfParams_exponent, Complex.add_re, h e he, hs,
    zero_add]

theorem complexDetEquiv_lie (d : ComplexCharacterData) (hr : ds.length = n)
    (X : M) (v : kFiniteFunctions (complexStandardModule n ds) K) :
    complexStandardLie n (ds.map fun c => c.mul d) ((1 : ℂ) ⊗ₜ[ℝ] X)
        (complexDetEquiv d ds hr v) =
      complexDetEquiv d ds hr (complexStandardLie n ds ((1 : ℂ) ⊗ₜ[ℝ] X) v) +
        Archimedean.rightDerivative I X (detCharacter (n := n) d.character) 1 •
          complexDetEquiv d ds hr v := by
  apply Subtype.ext
  funext g
  have hL := principalSeriesLie_one_tmul_apply_coe ℂ n (complexPositionCharacter ds) X v
  have hR := principalSeriesLie_one_tmul_apply_coe ℂ n
    (complexPositionCharacter (ds.map fun c => c.mul d)) X (complexDetEquiv d ds hr v)
  change (principalSeriesLie ℂ n (complexPositionCharacter (ds.map fun c => c.mul d))
      ((1 : ℂ) ⊗ₜ[ℝ] X) (complexDetEquiv d ds hr v)).val g =
    detCharacter d.character g *
      (principalSeriesLie ℂ n (complexPositionCharacter ds) ((1 : ℂ) ⊗ₜ[ℝ] X) v).val g +
    Archimedean.rightDerivative I X (detCharacter (n := n) d.character) 1 *
      (detCharacter d.character g * v.val g)
  rw [hR, hL]
  have hv : ContMDiff I 𝓘(ℝ, ℂ) ∞ v.val := v.property.1.1
  exact (rightDerivative_detMul d.character hv X g).trans (by ring)

theorem complexDetEquiv_rep (d : ComplexCharacterData) (hr : ds.length = n)
    (k : U) (hk : detCharacter d.character (Unitary.toUnits k) = 1)
    (v : kFiniteFunctions (complexStandardModule n ds) K) :
    complexStandardRep n (ds.map fun c => c.mul d) k (complexDetEquiv d ds hr v) =
      complexDetEquiv d ds hr (complexStandardRep n ds k v) := by
  apply Subtype.ext
  funext g
  change detCharacter d.character (g * Unitary.toUnits k) * v.val (g * Unitary.toUnits k) =
    detCharacter d.character g * v.val (g * Unitary.toUnits k)
  rw [detCharacter_mul, hk, mul_one]

private theorem det_order (d : ComplexCharacterData) (ho : IsComplexLanglandsOrdered ds) :
    IsComplexLanglandsOrdered (ds.map fun c => c.mul d) := by
  rw [IsComplexLanglandsOrdered, List.pairwise_map]
  exact ho.imp fun {x y} hxy => by
    simp only [ComplexCharacterData.exponent_mul, Complex.add_re]
    exact add_le_add hxy (le_refl d.exponent.re)

private theorem det_K (D : BlockChange ℂ n) (d : ComplexCharacterData)
    (hα : D.α = MonoidHom.id _) (hχ : (D.χ : GeneralLinear n ℂ → ℂ) = detCharacter d.character)
    (hr : ds.length = n) (k : U) (v : kFiniteFunctions (complexStandardModule n ds) K) :
    complexStandardRep n (ds.map fun c => c.mul d) k (complexDetEquiv d ds hr v) =
      complexDetEquiv d ds hr (complexStandardRep n ds (D.onK k) v) := by
  have hk : D.onK k = k := by
    apply Subtype.ext
    change (D.α (Unitary.toUnits k)).val = k.val
    rw [hα]
    rfl
  rw [hk]
  exact complexDetEquiv_rep d hr k ((congrFun hχ (Unitary.toUnits k)).symm.trans
    (D.trivial (k := Unitary.toUnits k) k.property)) v

private theorem det_X (D : BlockChange ℂ n) (d : ComplexCharacterData)
    (hα : D.α = MonoidHom.id _) (hχ : (D.χ : GeneralLinear n ℂ → ℂ) = detCharacter d.character)
    (hr : ds.length = n) (X : M) (v : kFiniteFunctions (complexStandardModule n ds) K) :
    complexStandardLie n (ds.map fun c => c.mul d) ((1 : ℂ) ⊗ₜ[ℝ] X)
        (complexDetEquiv d ds hr v) =
      complexDetEquiv d ds hr (complexStandardLie n ds
        ((1 : ℂ) ⊗ₜ[ℝ] (mfderiv I I D.α 1 X)) v) +
        Archimedean.rightDerivative I X D.χ 1 • complexDetEquiv d ds hr v := by
  have hd : mfderiv I I D.α 1 X = X := by
    rw [hα]
    change mfderiv I I (@id (GeneralLinear n ℂ)) 1 X = X
    rw [mfderiv_id]
    rfl
  rw [hd, hχ]
  exact complexDetEquiv_lie d hr X v

set_option backward.isDefEq.respectTransparency true in
theorem IsComplexHilbertParameter.det (h : IsComplexHilbertParameter π ds)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (D : BlockChange ℂ n)
    (d : ComplexCharacterData) (hα : D.α = MonoidHom.id _)
    (hχ : (D.χ : GeneralLinear n ℂ → ℂ) = detCharacter d.character) :
    IsComplexHilbertParameter (D.change π) (ds.map fun c => c.mul d) := by
  have hr : ds.length = n := h.choose_spec.2.2.1
  have ho : IsComplexLanglandsOrdered ds := h.choose_spec.2.2.2.1
  have hl : (ds.map fun c => c.mul d).length = n := by rw [List.length_map, hr]
  have hK := det_K (ds := ds) D d hα hχ hr
  have hX := det_X (ds := ds) D d hα hχ hr
  with_reducible
    exact @IsComplexHilbertParameter.change n π ds (ds.map fun c => c.mul d) h hu hi D
      hl (det_order d ho) (complexDetEquiv d ds hr) hK hX

/-- The Hilbert twist by `‖det‖^(2s)` multiplies every character in the
complex Langlands list by the character of weight zero and exponent `s`. -/
theorem IsComplexHilbertParameter.twist (h : IsComplexHilbertParameter π ds)
    (hu : π.IsUnitary) (hi : π.IsIrreducible) (s : ℂ) (hs : s.re = 0) :
    IsComplexHilbertParameter ((complexTwist n s hs).change π)
      (ds.map fun d => d.mul (characterOfParams 0 s)) :=
  h.det hu hi (complexTwist n s hs) (characterOfParams 0 s) rfl rfl

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
