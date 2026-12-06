import Langlands.Shimura.Unitary.DivisionAdelicInvolutionLocal
import Langlands.TraceFormula.AdelicPlaceFactorization

/-! # One archimedean factor of the division adelic group -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped TensorProduct CategoryTheory.MonObj
open Langlands.ClassFieldTheory.Global Langlands.Global.AdelicFunctoriality
open Langlands.GroupScheme
open Langlands.TraceFormula

namespace Langlands.Global.AdelicGroupPoints

universe u

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left] (v : Place F)

/-- The complementary adelic factor consists of points with identity coordinate at `v`. -/
abbrev placeComplement : Subgroup (AdelicGroupPoints F G) :=
  (atPlace F G v).toMonoidHom.ker

omit [IsAffine G.X.left] in
@[simp] theorem atPlace_placeComplement (x : placeComplement F G v) :
    atPlace F G v x.val = 1 :=
  x.property

/-- The one-place direct product used in adelic test factorization. -/
abbrev placeProduct : PlaceGroupPoints F G v × placeComplement F G v ≃ₜ*
    AdelicGroupPoints F G :=
  adelicPlaceDecomposition F G v

/-- Away from `v`, the complementary component has the original coordinates. -/
theorem placeProduct_symm_snd_atPlace (x : AdelicGroupPoints F G)
    {j : Place F} (hj : j ≠ v) :
    atPlace F G j (((placeProduct F G v).symm x).2 : AdelicGroupPoints F G) =
      atPlace F G j x := by
  have h := atPlace_adelicPlaceDecomposition_of_ne F G v j hj
    ((adelicPlaceDecomposition F G v).symm x)
  rw [(adelicPlaceDecomposition F G v).apply_symm_apply x] at h
  exact h.symm

/-- Agreement of all coordinates away from `v` determines the complementary component. -/
theorem placeProduct_symm_snd_eq {x y : AdelicGroupPoints F G}
    (h : ∀ j, j ≠ v → atPlace F G j x = atPlace F G j y) :
    ((placeProduct F G v).symm x).2 = ((placeProduct F G v).symm y).2 := by
  apply Subtype.ext
  apply ext_atPlace F G
  intro j
  by_cases hj : j = v
  · subst j
    rw [atPlace_placeComplement, atPlace_placeComplement]
  · rw [placeProduct_symm_snd_atPlace F G v x hj,
      placeProduct_symm_snd_atPlace F G v y hj, h j hj]

end Langlands.Global.AdelicGroupPoints

namespace Langlands.Shimura.HarrisClozel

open Langlands.Global Langlands.Global.AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]

omit [NumberField E] in
/-- CM conjugation fixes every archimedean place of the CM field. -/
theorem conjInfinitePlace_eq_self (v : NumberField.InfinitePlace F) :
    conjInfinitePlace E v = v := by
  ext x
  let : IsCMField F := IsCMField.ofCMExtension E F
  exact IsCMField.infinitePlace_complexConj F v x

variable [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom

variable (v : NumberField.InfinitePlace F)

/-- The twist on the division group at an archimedean place. -/
def divisionRealPlaceInvolution :
    PlaceGroupPoints F Gd (.inl v) →* PlaceGroupPoints F Gd (.inl v) :=
  (atPlace F Gd (.inl v)).toMonoidHom.comp ((θ).comp (ofPlace F Gd (.inl v)))

/-- The real-place projection intertwines the global and archimedean twists. -/
theorem atPlace_divisionAdelicInvolution_real (x : AdelicGroupPoints F Gd) :
    atPlace F Gd (.inl v) (divisionAdelicInvolution D x) =
      divisionRealPlaceInvolution D v (atPlace F Gd (.inl v) x) := by
  change _ = atPlace F Gd (.inl v)
    (divisionAdelicInvolution D (ofPlace F Gd (.inl v) (atPlace F Gd (.inl v) x)))
  rw [atPlace_divisionAdelicInvolution_infinite D v x,
    atPlace_divisionAdelicInvolution_infinite D v (ofPlace F Gd (.inl v) _)]
  congr 1
  have hv : (Sum.inl (conjInfinitePlace E v) : Place F) = .inl v :=
    congrArg Sum.inl (conjInfinitePlace_eq_self (E := E) v)
  rw [hv, atPlace_ofPlace_same]

/-- The twist preserves the complementary adelic subgroup at a real place. -/
def divisionRealComplementInvolution :
    placeComplement F Gd (.inl v) →* placeComplement F Gd (.inl v) :=
  ((θ).comp (placeComplement F Gd (.inl v)).subtype).codRestrict _ fun x => by
    apply MonoidHom.mem_ker.mpr
    change atPlace F Gd (.inl v) (divisionAdelicInvolution D x.val) = 1
    rw [atPlace_divisionAdelicInvolution_real D v, atPlace_placeComplement, map_one]

private theorem divisionAdelicInvolution_ofRealPlace (x : PlaceGroupPoints F Gd (.inl v)) :
    divisionAdelicInvolution D (ofPlace F Gd (.inl v) x) =
      ofPlace F Gd (.inl v) (divisionRealPlaceInvolution D v x) := by
  apply ext_atPlace F Gd
  rintro (w | p)
  · by_cases hw : w = v
    · subst w
      rw [atPlace_divisionAdelicInvolution_real D v, atPlace_ofPlace_same, atPlace_ofPlace_same]
    · have h₁ : (Sum.inl (conjInfinitePlace E w) : Place F) ≠ .inl v := by
        rw [conjInfinitePlace_eq_self]
        exact fun h => hw (Sum.inl_injective h)
      have h₂ : (Sum.inl w : Place F) ≠ .inl v := fun h => hw (Sum.inl_injective h)
      rw [atPlace_divisionAdelicInvolution_infinite, atPlace_ofPlace_of_ne _ _ _ _ h₁,
        map_one, atPlace_ofPlace_of_ne _ _ _ _ h₂]
  · rw [atPlace_divisionAdelicInvolution_finite,
      atPlace_ofPlace_of_ne _ _ _ _ Sum.inr_ne_inl,
      map_one, atPlace_ofPlace_of_ne _ _ _ _ Sum.inr_ne_inl]

/-- The adelic direct product intertwines the twists on the two factors. -/
theorem divisionAdelicInvolution_placeProduct
    (p : PlaceGroupPoints F Gd (.inl v) × placeComplement F Gd (.inl v)) :
    divisionAdelicInvolution D (placeProduct F Gd (.inl v) p) =
      placeProduct F Gd (.inl v)
        (divisionRealPlaceInvolution D v p.1, divisionRealComplementInvolution D v p.2) := by
  change θ (ofPlace F Gd (.inl v) p.1 * (p.2 : AdelicGroupPoints F Gd)) =
    ofPlace F Gd (.inl v) (divisionRealPlaceInvolution D v p.1) * θ p.2.val
  rw [map_mul]
  exact congrArg (fun z => z * θ p.2.val) (divisionAdelicInvolution_ofRealPlace D v p.1)

end Langlands.Shimura.HarrisClozel
