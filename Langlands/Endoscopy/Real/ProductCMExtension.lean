import Langlands.Global.Arithmetic.CMHalfWeightFiniteControl
import Langlands.Global.Arithmetic.CMAntisymmetrization
import Langlands.Global.Arithmetic.HarrisCMFiniteRealCharacterExtensionProof
import Langlands.Topology.ComplexCharacterExtension

/-! # An extension criterion for the norm-one prescription over a CM field -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.AdelicFunctoriality Global.CMHalfWeight Global.CMUnramifiedInfinity
  Global.Harris.CMFiniteRealCharacterExtension ClassFieldTheory.Global
open NumberField (IsCMField maximalRealSubfield)

universe u
variable {E : Type u} [Field E] [NumberField E] [IsCMField E]

local instance : CommGroup (IdeleClasses E) := inferInstance

/-- The preimage of the integral ideles by the conjugation ratio. -/
def domain (E : Type u) [Field E] [NumberField E] [IsCMField E] : Subgroup (Ideles E) :=
  (integralIdeles E).comap ideleConjugationRatio.toMonoidHom

theorem open_domain : IsOpen (domain E : Set (Ideles E)) :=
  isOpen_integralIdeles.preimage ideleConjugationRatio.continuous

theorem integral_le : integralIdeles E ≤ domain E := by
  intro x hx
  change ideleConjugationRatio x ∈ integralIdeles E
  exact integral_ideleConjugationRatio (x := x) hx

theorem finite_mem (w : FinitePlace E)
    (hw : finitePlaceEquiv (IsCMField.complexConj E).toRingEquiv w = w)
    (a : (FiniteCompletion E w)ˣ) : finiteIdeleInclusion E w a ∈ domain E := by
  let y := finiteIdeleInclusion E w a
  let c := finitePlaceEquiv (IsCMField.complexConj E).toRingEquiv
  have off (p : FinitePlace E) (hp : p ≠ w) : ideleCoordinate p y = 1 :=
    ideleCoordinate_ofAdicCompletion_of_ne hp a
  change ideleConjugationRatio y ∈ integralIdeles E
  intro p
  have he : Valued.v (ideleCoordinate p (ideleConj y) : FiniteCompletion E p) =
      Valued.v (ideleCoordinate (c p) y : FiniteCompletion E (c p)) :=
    finiteCompletionEquiv_valuation (IsCMField.complexConj E).toRingEquiv p _
  have hv : Valued.v (ideleCoordinate (c p) y : FiniteCompletion E (c p)) =
      Valued.v (ideleCoordinate p y : FiniteCompletion E p) := by
    by_cases h : p = w
    · subst p
      rw [show c w = w from hw]
    · have hc : c p ≠ w := fun e => h (c.injective (e.trans hw.symm))
      rw [off (c p) hc, off p h, Units.val_one, Units.val_one, map_one, map_one]
  change Valued.v (ideleCoordinate p (y / ideleConj y) : FiniteCompletion E p) = 1
  rw [map_div, Units.val_div_eq_div_val, map_div₀, he, hv, div_self]
  exact (map_ne_zero _).mpr (ideleCoordinate p y).ne_zero

theorem ratio_sign (ht : NumberField.Units.torsionOrder E = 2)
    (a : Eˣ) (ha : diagonalUnits E a ∈ domain E) :
    conjugationRatio a = 1 ∨ conjugationRatio a = -1 := by
  change ideleConjugationRatio (diagonalUnits E a) ∈ integralIdeles E at ha
  rw [ideleConjugationRatio_diagonal] at ha
  obtain ⟨ζ, he⟩ := exists_torsion_of_integral_conjugationRatio a ha
  have hz := NumberField.Units.pow_torsionOrder_eq_one E ζ.property
  rw [ht] at hz
  have hs : conjugationRatio a ^ 2 = 1 := by rw [← he, ← map_pow, hz, map_one]
  have hs' : (conjugationRatio a : E) ^ 2 = 1 := congrArg Units.val hs
  exact (sq_eq_one_iff.mp hs').imp Units.ext Units.ext

/-- Agreement on every idele whose image in the norm-one torus is integral at
    all finite places. -/
def Agrees (D : Ideles E →ₜ* ℂˣ) (χ : HeckeCharacter E) : Prop :=
  ∀ x ∈ domain E, χ.onIdeles x = D x

variable {D : Ideles E →ₜ* ℂˣ} {χ : HeckeCharacter E}

theorem extend (ht : NumberField.Units.torsionOrder E = 2)
    (hf : ∀ x, ideleConjugationRatio x = 1 → D x = 1)
    (b : Eˣ) (hb : conjugationRatio b = -1) (hD : D (diagonalUnits E b) = 1) :
    ∃ χ : HeckeCharacter E, Agrees D χ := by
  let U := domain E
  let j : U →ₜ* Ideles E := ⟨U.subtype, continuous_subtype_val⟩
  let f := (ideleClassMap E).comp j
  have hop : IsOpenMap f :=
    (QuotientGroup.isOpenQuotientMap_mk (N := principalIdeles E)).isOpenMap.domRestrict open_domain
  have hk : f.toMonoidHom.ker ≤ (D.comp j).toMonoidHom.ker := by
    intro x hx
    have hp : x.val ∈ principalIdeles E := (QuotientGroup.eq_one_iff _).mp hx
    obtain ⟨a, ha⟩ := hp
    change diagonalUnits E a = x.val at ha
    change D x.val = 1
    rw [← ha]
    rcases ratio_sign ht a (ha.symm ▸ x.property) with h | h
    · apply hf
      rw [ideleConjugationRatio_diagonal, h, map_one]
    · have e : D (diagonalUnits E a / diagonalUnits E b) = 1 := by
        apply hf
        rw [map_div, ideleConjugationRatio_diagonal, ideleConjugationRatio_diagonal, h, hb, div_self']
      rwa [map_div, hD, div_one] at e
  obtain ⟨ψ, he⟩ := Topology.exists_continuous_complex_character_of_open_map f hop (D.comp j) hk
  exact ⟨ψ, fun x hx => DFunLike.congr_fun he ⟨x, hx⟩⟩

namespace Agrees

theorem fixed (h : Agrees D χ) (hf : ∀ x, ideleConjugationRatio x = 1 → D x = 1)
    (x : Ideles E) (hx : ideleConj x = x) : χ.onIdeles x = 1 := by
  have he : ideleConjugationRatio x = 1 := div_eq_one.mpr hx.symm
  rw [h x (show ideleConjugationRatio x ∈ integralIdeles E from he.symm ▸ (integralIdeles E).one_mem),
    hf x he]

theorem real (h : Agrees D χ) (hf : ∀ x, ideleConjugationRatio x = 1 → D x = 1)
    (x : Ideles (maximalRealSubfield E)) : χ.onIdeles (ideleInclusion x) = 1 :=
  h.fixed hf _ (ideleConj_ideleInclusion x)

theorem conjugate (h : Agrees D χ) (hf : ∀ x, ideleConjugationRatio x = 1 → D x = 1)
    (x : IdeleClasses E) : χ (ideleClassComplexConj x) = (χ x)⁻¹ := by
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
  change χ.onIdeles (ideleConj y) = (χ.onIdeles y)⁻¹
  rw [eq_inv_iff_mul_eq_one, ← map_mul]
  apply h.fixed hf
  rw [map_mul, ideleConj_ideleConj, mul_comm]

theorem infinity (h : Agrees D χ) (x : (InfiniteAdeles E)ˣ) :
    χ.atInfinity x = D (infiniteIdelesInclusion E x) :=
  h _ (integral_le (infiniteIdelesInclusion_mem x))

theorem finite (h : Agrees D χ) (w : FinitePlace E)
    (hw : finitePlaceEquiv (IsCMField.complexConj E).toRingEquiv w = w)
    (a : (FiniteCompletion E w)ˣ) :
    χ.finiteComponent w a = D (finiteIdeleInclusion E w a) :=
  h _ (finite_mem w hw a)

theorem unramified (h : Agrees D χ)
    (hu : ∀ x ∈ integralIdeles E, ((x : Ideles E) : Adeles E).1 = 1 → D x = 1)
    (w : FinitePlace E) : χ.IsUnramifiedAt w := by
  apply isUnramifiedAt_of_integral
  intro x hx he
  exact (h x (integral_le hx)).trans (hu x hx he)

theorem unitary (h : Agrees D χ) (hu : ∀ x ∈ integralIdeles E, ‖(D x : ℂ)‖ = 1) :
    χ.IsUnitary := by
  intro c
  obtain ⟨x, hx, he⟩ := pow_classExponent_mem c
  change ideleClassMap E x = c ^ classExponent E at he
  have hp : ‖(χ c : ℂ)‖ ^ classExponent E = 1 := by
    rw [← norm_pow, ← Units.val_pow_eq_pow_val, ← map_pow, ← he]
    change ‖(χ.onIdeles x : ℂ)‖ = 1
    rw [h x (integral_le hx), hu x hx]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one classExponent_pos.ne').mp
    (hp.trans (one_pow _).symm)

end Agrees
end Langlands.Endoscopy.Real.ProductGlobalization.CM
