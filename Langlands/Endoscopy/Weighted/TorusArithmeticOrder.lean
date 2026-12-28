import Langlands.Endoscopy.Weighted.TorusResidueQuotient
import Langlands.Endoscopy.Weighted.TorusIndexProof
import Langlands.Endoscopy.Weighted.TorusClassCount
import Langlands.Endoscopy.Weighted.TameFrobenius
import Langlands.Endoscopy.Weighted.TameFrameExistenceProof
import Langlands.GroupScheme.Torus.CharacterGaloisOpenStabilizer
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Rational.StandardCocharacterFiniteness

/-! # The compact torus order from inertia and arithmetic Frobenius -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Ngo.Nonstandard
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.Henniart.Laumon
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.TorusIndex

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
local notation "Ω" => SeparableClosure F
local notation "ρ" => characterLattice.galoisRepresentation F Ω T
local notation "I" => separableInertia F

/-- The quotient of geometric characters by inertia differences and `φ - q`. -/
abbrev ArithmeticQuotient (φ : Gal(Ω/F)) :=
  ResidueQuotient ρ I φ (Nat.card 𝓀[F])

include hT in
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem character_period (φ : Gal(Ω/F)) : ∃ m : ℕ, 0 < m ∧ ∀ x, ρ (φ ^ m) x = x := by
  obtain ⟨E,hE,hfix⟩ :=
    characterLattice.exists_finiteDimensional_galoisRepresentation_eq_self (K := Ω) T hT
  have := Subgroup.quotient_finite_of_isOpen E.fixingSubgroup E.fixingSubgroup_isOpen
  obtain ⟨m,hm,_,he⟩ := Subgroup.exists_pow_mem_of_index_ne_zero
    (Subgroup.index_ne_zero_of_finite (H := E.fixingSubgroup)) φ
  exact ⟨m,hm,hfix _ he⟩

include hT in
theorem arithmetic_finite (φ : Gal(Ω/F)) : Finite (ArithmeticQuotient T φ) := by
  have : Module.Finite ℤ (geometricCharacters T) :=
    (GaloisPinningData.isSplitTorus_separableClosure T hT).finite_characterLattice
  obtain ⟨m,hm,h⟩ := character_period T hT φ
  exact finite_quotient ρ I φ 𝓀[F] hm h

section Characters
variable {k : Type*} [Field k] [Finite k] {A : FieldFrame k F} (B : TameFrame A)
local notation "κ" => AlgebraicClosure k

include hT in
theorem character_iff {φ : Gal(Ω/F)}
    (hφ : SepClosed.absoluteResidueHom F Ω φ = Galois.FiniteField.arithmeticFrobenius 𝓀[F])
    (f : geometricCharacters T → κˣ) :
    f ∈ residueCharacters ρ I φ k ↔ (∀ x y, f (x + y) = f x * f y) ∧
      (∀ (g : Gal(Ω/F)) (x : geometricCharacters T), (f (ρ g x) : κ) = B.residueAut g (f x : κ)) ∧
      ∃ n : TameIndex (ringChar k), ∀ x, (f x : κ) ^ n.val = 1 := by
  have hres : B.residueAut φ = Galois.FiniteField.arithmetic k κ :=
    (B.residueAut_eq_arithmetic_iff_absolute φ).mpr hφ
  constructor
  · intro hf
    obtain ⟨m,hm,h⟩ := character_period T hT φ
    let N := frobeniusIndex k m hm
    have hn (x : geometricCharacters T) : (f x : κ) ^ N.val = 1 := by
      rw [← Units.val_pow_eq_pow_val]
      exact congrArg Units.val (character_bound ρ I φ k hm h ⟨f,hf⟩ x)
    refine ⟨hf.1, ?_, N, hn⟩
    intro g x
    have ho := characterLattice.isOpen_setOf_galoisRepresentation_eq T hT x (ρ g x)
    obtain ⟨r,i,hi,he,hr⟩ := B.exists_frobenius_pow_mul_mem
      (isFrobeniusLift_of_arithmetic F φ hφ) N g ho (show ρ g x = ρ g x from rfl)
    have hp (s : ℕ) (y : geometricCharacters T) : f (ρ (φ ^ s) y) = f y ^ (Nat.card k ^ s) := by
      induction s with
      | zero => simp
      | succ s ih =>
        rw [pow_succ' φ, map_mul, Module.End.mul_apply, hf.2.2, ih, ← pow_mul, pow_succ]
    change ρ (φ ^ r * i) x = ρ g x at he
    rw [← he, ← B.residueAut_eq_of_roots hr (hn x), map_mul, Module.End.mul_apply,
      hp, hf.2.1 i hi x, Units.val_pow_eq_pow_val, map_mul, map_pow, hres,
      (B.residueAut_eq_one_iff i).mpr hi, mul_one, arithmetic_pow_apply]
  · rintro ⟨ha,he,_⟩
    refine ⟨ha, fun i hi x => Units.ext ?_, fun x => Units.ext ?_⟩
    · rw [he, (B.residueAut_eq_one_iff i).mpr hi]
      rfl
    · rw [he, hres, arithmeticFrobenius_apply, Units.val_pow_eq_pow_val]

end Characters

/-- Every arithmetic lift gives the compact index, with no choice of splitting
field or of integral model of the torus in the formula. -/
theorem compactOrder_eq [IsAffine T.X.left] {φ : Gal(Ω/F)}
    (hφ : SepClosed.absoluteResidueHom F Ω φ = Galois.FiniteField.arithmeticFrobenius 𝓀[F]) :
    LieSumData.compactOrder T hT = Nat.card (ArithmeticQuotient T φ) := by
  have : Module.Finite ℤ (geometricCharacters T) :=
    (GaloisPinningData.isSplitTorus_separableClosure T hT).finite_characterLattice
  obtain ⟨A⟩ := (nonempty_fieldFrame_iff (F := F) (k := 𝓀[F])).mpr rfl
  obtain ⟨B⟩ := tameFrameExistence A
  obtain ⟨m,hm,h⟩ := character_period T hT φ
  refine Eq.trans ?_ (residueCharacters_card ρ I φ 𝓀[F] hm h)
  exact index_eq_card B (LinearEquiv.refl ℤ (geometricCharacters T)) hT
    (residueCharacters ρ I φ 𝓀[F]) (character_iff T hT B hφ)

end Langlands.Endoscopy.Weighted.TorusIndex
