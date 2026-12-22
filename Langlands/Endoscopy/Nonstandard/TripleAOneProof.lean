import Langlands.Endoscopy.Nonstandard.TripleAOne
import Langlands.Endoscopy.Weighted.DiagramLieCoverTorus
import Langlands.Endoscopy.Weighted.PairedToralLabelProof
import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.Endoscopy.Weighted.DiagramStandardLeviProof
import Langlands.GroupScheme.Rational.CubicSplitPinningTypeA2
import Langlands.GroupScheme.Reductive.StarActionIndependenceProof
import Langlands.GroupScheme.SimplyConnected.TrivialStarInnerTwist
import Langlands.GroupScheme.SpecialLinearWeilRootGroups

/-! # Doubling of stable classes in the split rank-one model -/

noncomputable section
namespace Langlands.Endoscopy.Nonstandard

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted LocalDuality
open scoped _root_.CategoryTheory.MonObj

namespace TripleAOneProof

section Scaling

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- A rational multiple of an element of a stable toral class lies in the
class of the same multiple of the torus vector. -/
theorem smul_mem (d : GaloisPinningData F K G) {X : ToralPoint (pinningDatum d) K}
    {Y : Additive (lieKernel G F)} (c : F) (hY : Y ∈ stableToralClass d X) :
    c • Y ∈ stableToralClass d (algebraMap F K c • X) := by
  obtain ⟨g, hg⟩ := (DiagramLieCoverTorus.mem_iff_vec d X Y).mp hY
  refine (DiagramLieCoverTorus.mem_iff_vec d _ _).mpr ⟨g, ?_⟩
  rw [LinearMap.map_smulₛₗ, LinearMap.map_smul, hg, LinearMap.map_smul]
  rfl

/-- Multiplication by a nonzero rational scalar maps a stable toral class onto
the class of the scaled torus vector. -/
theorem image_smul (d : GaloisPinningData F K G) (X : ToralPoint (pinningDatum d) K)
    {c : F} (hc : c ≠ 0) :
    (fun V => c • V) '' stableToralClass d X = stableToralClass d (algebraMap F K c • X) := by
  ext Z
  constructor
  · rintro ⟨Y, hY, rfl⟩
    exact smul_mem d c hY
  · intro hZ
    refine ⟨c⁻¹ • Z, ?_, smul_inv_smul₀ hc Z⟩
    have h := smul_mem d c⁻¹ hZ
    rwa [smul_smul, ← map_mul, inv_mul_cancel₀ hc, map_one, one_smul] at h

theorem regular_smul {D : BasedDatum} {X : ToralPoint D K} (hX : ToralRegular X) {c : K}
    (hc : c ≠ 0) : ToralRegular (c • X) := fun i => by
  rw [LinearMap.smul_apply, smul_eq_mul]
  exact mul_ne_zero hc (hX i)

end Scaling

section Classes

variable {F K : Type} [Field F] [Field K] [Algebra F K] (A : DiagramPinned F K)

/-- The regular stable class `c • C` for a nonzero rational scalar `c`. -/
def scaleClass {c : F} (hc : c ≠ 0) (C : RegularStableClass A) : RegularStableClass A :=
  ⟨(fun V => c • V) '' C.val, C.2.1.image _, by
    obtain ⟨-, X, hX, hC⟩ := C.2
    refine ⟨algebraMap F K c • X, regular_smul hX ((map_ne_zero _).mpr hc), ?_⟩
    rw [hC, image_smul A.pin X hc]⟩

theorem scaleClass_val {c : F} (hc : c ≠ 0) (C : RegularStableClass A) :
    (scaleClass A hc C).val = (fun V => c • V) '' C.val :=
  rfl

theorem scaleClass_inv {c : F} (hc : c ≠ 0) (C : RegularStableClass A) :
    scaleClass A (inv_ne_zero hc) (scaleClass A hc C) = C := by
  apply Subtype.ext
  change (fun V => c⁻¹ • V) '' ((fun V => c • V) '' C.val) = C.val
  rw [Set.image_image]
  simp only [inv_smul_smul₀ hc, Set.image_id']

theorem scaleClass_inv' {c : F} (hc : c ≠ 0) (C : RegularStableClass A) :
    scaleClass A hc (scaleClass A (inv_ne_zero hc) C) = C := by
  apply Subtype.ext
  change (fun V => c • V) '' ((fun V => c⁻¹ • V) '' C.val) = C.val
  rw [Set.image_image]
  simp only [smul_inv_smul₀ hc, Set.image_id']

/-- Doubling as a bijection of regular stable classes. -/
def doubling [CharZero F] : RegularStableClass A ≃ RegularStableClass A where
  toFun := scaleClass A (two_ne_zero' F)
  invFun := scaleClass A (inv_ne_zero (two_ne_zero' F))
  left_inv := scaleClass_inv A (two_ne_zero' F)
  right_inv := scaleClass_inv' A (two_ne_zero' F)

end Classes

section Model

variable (F K : Type) [Field F] [Field K] [Algebra F K]

/-- The pivot diagonal torus gives a pinning of split `SL₂` whose torus is split over `F`. -/
theorem exists_pin : ∃ p : GaloisPinningData F K
    (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)), IsSplitTorus p.torus.toGrp := by
  obtain ⟨p, e, -⟩ := exists_galoisPinning_of_splitMaximalTorus (K := K)
    (SpecialLinear.isConnectedReductive F (Fin 2) 0)
    (SpecialLinear.diagonalTorus (0 : Fin 2) (CommRingCat.of F))
    (SpecialLinear.isMaximalTorus_diagonalTorus (0 : Fin 2) F)
    ((SpecialLinear.isSplitTorus_diagonalTorus (Fin 2) 0 F).baseChange _)
  refine ⟨p, IsSplitTorus.of_iso ?_ (SpecialLinear.isSplitTorus_diagonalTorus (Fin 2) 0 F)⟩
  exact ⟨CommGroupScheme.groupHom e.hom, CommGroupScheme.groupHom e.inv,
    congrArg Additive.toMul e.hom_inv_id, congrArg Additive.toMul e.inv_hom_id⟩

/-- Split `SL₂` with a pinning along a split maximal torus over `F`. -/
def model : DiagramPinned F K where
  group := SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  pin := (exists_pin F K).choose

theorem galoisAction_eq_one (σ : K ≃ₐ[F] K) : (model F K).pin.galoisAction σ = 1 := by
  apply StarActionIndependence.equiv_ext_of_weightMap
  intro χ
  rw [StarActionIndependence.galoisAction_weightMap_apply]
  exact TrivialStarInnerTwist.galoisRepresentation_of_isSplitTorus _
    (exists_pin F K).choose_spec σ χ

theorem chamber : (model F K).RationalChamber := by
  intro σ
  symm
  apply (model F K).pin.starAction_eq_galoisAction
  rw [galoisAction_eq_one]
  exact Subgroup.one_mem _

variable [CharZero F] [IsAlgClosure F K]

theorem quasiSplit : IsQuasiSplit (model F K).group :=
  quasiSplit_of_rationalChamber diagramStandardLevi (model F K) (chamber F K)

/-- The homothety of ratio two as a triple from the model to itself. -/
def triple : Triple (model F K) (model F K) where
  first := quasiSplit F K
  second := quasiSplit F K
  chamber₁ := chamber F K
  chamber₂ := chamber F K
  j := Isogeny.homothety (model F K).datum (Units.mk0 2 (by norm_num))
  galois σ := by
    rw [galoisAction_eq_one]
    refine ⟨Set.image_id _, Set.image_id _, fun x => ?_, fun y => ?_⟩
    · exact LinearEquiv.map_smul _ (2 : ℚ) x
    · exact LinearEquiv.map_smul _ (2 : ℚ) y
  τ := Equiv.refl _
  b _ := 2
  positive _ := Iff.rfl
  simple _ := Iff.rfl
  roots _ := ⟨by norm_num, rfl⟩
  coroots _ := rfl
  sc₁ := SpecialLinear.isSimplyConnected (Fin 2) F
  sc₂ := SpecialLinear.isSimplyConnected (Fin 2) F

variable [CharZero K]

theorem lieMap_eq (X : ToralPoint (model F K).datum K) :
    (triple F K).toLeviTriple.lieMap X = (2 : K) • X := by
  apply LinearMap.ext
  intro χ
  change toralTransport _ K _ X χ = _
  rw [toralTransport_eval _ X (x := χ) (y := χ + χ)]
  · rw [map_add, LinearMap.smul_apply, two_smul]
  · change (2 : ℚ) • Nonstandard.ratMap _ χ = Nonstandard.ratMap _ (χ + χ)
    rw [two_smul, map_add]

theorem corresponds_iff (Y Z : (model F K).lie) :
    (triple F K).toLeviTriple.Corresponds Y Z ↔
      ∃ C : RegularStableClass (model F K), Y ∈ C.val ∧
        Z ∈ (fun V => (2 : F) • V) '' C.val := by
  have h2 : (2 : K) = algebraMap F K 2 := (map_ofNat _ 2).symm
  constructor
  · rintro ⟨X, hX, hY, hZ⟩
    refine ⟨⟨stableToralClass (model F K).pin X, ⟨Y, hY⟩, X, hX, rfl⟩, hY, ?_⟩
    change Z ∈ (fun V => (2 : F) • V) '' stableToralClass (model F K).pin X
    rw [image_smul _ X (two_ne_zero' F), ← h2, ← lieMap_eq]
    exact hZ
  · rintro ⟨C, hY, hZ⟩
    obtain ⟨-, X, hX, hC⟩ := C.2
    rw [hC] at hY hZ
    refine ⟨X, hX, hY, ?_⟩
    rw [lieMap_eq, h2, ← image_smul _ X (two_ne_zero' F)]
    exact hZ

end Model

end TripleAOneProof

open TripleAOneProof in
/-- The split rank-one model of `Spin₃` and `Sp₂` realizes the doubling triple. -/
theorem tripleAOne : TripleAOneStatement := by
  intro F K _ _ _ _ _ _
  exact ⟨model F K, triple F K, rfl,
    ⟨SpecialLinear.BinarySymplectic.symplecticIso (CommRingCat.of F)⟩, rfl, rfl,
    fun _ => rfl, lieMap_eq F K, corresponds_iff F K, doubling (model F K), fun _ => rfl⟩

end Langlands.Endoscopy.Nonstandard
