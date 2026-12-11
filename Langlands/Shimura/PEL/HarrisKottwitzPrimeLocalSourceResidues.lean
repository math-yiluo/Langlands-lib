import Langlands.AbelianScheme.Tate.AwayRationalScalars
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalPrincipalReduction

/-! # Residue coordinates of the away reference lattice -/

noncomputable section

open scoped TensorProduct BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open NumberField _root_.Algebra Langlands.Global Langlands.Shimura.PEL
open Langlands.GroupScheme.Tate (Index)
open PrimeToRationalProfiniteIntegerAdeleComparison (integralEquiv)

private theorem primeToReduction_eq_zero_iff {p : ℕ} (m : PrimeToModulus p)
    (x : PrimeToProfiniteIntegerRing p) :
    PrimeToProfiniteIntegerRing.reduction m x = 0 ↔
      ∃ y : PrimeToProfiniteIntegerRing p, (m.val.val : PrimeToProfiniteIntegerRing p) * y = x := by
  constructor
  · intro hx
    let a (n : PrimeToModulus p) := (PrimeToProfiniteIntegerRing.reduction n x).val
    let j (n : PrimeToModulus p) : PrimeToModulus p :=
      ⟨m.val * n.val, Nat.Coprime.mul_left m.property n.property⟩
    have hred {n k : PrimeToModulus p} (h : n.val.val ∣ k.val.val) : (a k : ZMod n.val.val) =
        PrimeToProfiniteIntegerRing.reduction n x := by
      have : NeZero k.val.val := ⟨k.val.property.ne'⟩
      calc
        _ = ResidueLimit.transition h (a k : ZMod k.val.val) := (map_natCast _ _).symm
        _ = _ := (congrArg (ResidueLimit.transition h) (ZMod.natCast_zmod_val
          (PrimeToProfiniteIntegerRing.reduction k x))).trans (ResidueLimit.compatible x n k h)
    have hd (n : PrimeToModulus p) : m.val.val ∣ a (j n) :=
      (ZMod.natCast_eq_zero_iff _ _).mp ((hred (dvd_mul_right m.val.val n.val.val)).trans hx)
    let y : PrimeToProfiniteIntegerRing p := ⟨fun n => ((a (j n) / m.val.val : ℕ) : ZMod n.val.val),
      by
        intro n k hnk
        have he := congrArg ZMod.val
          (hred (n := j n) (k := j k) (Nat.mul_dvd_mul_left m.val.val hnk))
        rw [ZMod.val_natCast] at he
        change a (j k) % (m.val.val * n.val.val) = a (j n) at he
        change ResidueLimit.transition hnk ((a (j k) / m.val.val : ℕ) : ZMod k.val.val) =
          ((a (j n) / m.val.val : ℕ) : ZMod n.val.val)
        rw [map_natCast, ← he, Nat.mod_mul_right_div_self, ZMod.natCast_mod]⟩
    refine ⟨y, ?_⟩
    apply ResidueLimit.ext
    intro n
    rw [map_mul, map_natCast]
    change (m.val.val : ZMod n.val.val) * ((a (j n) / m.val.val : ℕ) : ZMod n.val.val) = _
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (hd n)]
    exact hred (dvd_mul_left n.val.val m.val.val)
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast]
    simp

variable {p : ℕ}
    {h : RationalProfiniteIntegerAdeleComparison} (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (k : Index (fun m : ℕ => Nat.Coprime m p))

local notation "R" => PrimeToFiniteAdeles p
local notation "R₀" => primeToIntegralFiniteAdeles p
local notation "m" => (⟨⟨k.val, k.property.1⟩, k.property.2⟩ : PrimeToModulus p)

/-- Reduction of integral away adeles at an invertible level index. -/
def awayIntegralResidue : R₀ →+* ZMod k.val :=
  (PrimeToProfiniteIntegerRing.reduction m).comp (integralEquiv hAway).symm.toRingHom

theorem awayIntegralResidue_surjective : Function.Surjective (awayIntegralResidue hAway k) :=
  (ResidueLimit.reduction_surjective m).comp (integralEquiv hAway).symm.surjective

theorem awayIntegralResidue_eq_zero_iff (x : R₀) :
    awayIntegralResidue hAway k x = 0 ↔ ∃ y : R₀, (k.val : R₀) * y = x := by
  change PrimeToProfiniteIntegerRing.reduction m ((integralEquiv hAway).symm x) = 0 ↔ _
  rw [primeToReduction_eq_zero_iff]
  constructor
  · rintro ⟨y, hy⟩
    change (k.val : PrimeToProfiniteIntegerRing p) * y = _ at hy
    refine ⟨integralEquiv hAway y, ?_⟩
    simpa only [map_mul, map_natCast, RingEquiv.apply_symm_apply] using
      congrArg (integralEquiv hAway) hy
  · rintro ⟨y, rfl⟩
    refine ⟨(integralEquiv hAway).symm y, ?_⟩
    change (k.val : PrimeToProfiniteIntegerRing p) * (integralEquiv hAway).symm y = _
    rw [map_mul, map_natCast]

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    [Dat.ReferenceLattice]

local notation "V" => R ⊗[ℚ] A
local notation "Λ" => Dat.awayReferenceLattice
local notation "Ixs" => Fin (Module.finrank ℤ Dat.referenceLattice)
local notation "basis" => Dat.referenceAwayBasis

theorem referenceLattice_finrank : Module.finrank ℤ Dat.referenceLattice =
    2 * (Module.finrank ℚ E * n ^ 2) := by
  let : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq fun q =>
    ((algebraMap E K).map_rat_algebraMap q).symm
  have hr : Module.finrank ℤ Dat.referenceLattice = Module.finrank ℚ A := by
    let b := (Module.finBasis ℤ Dat.referenceLattice).extendOfIsLattice ℚ
    simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b).symm
  rw [hr, ← Module.finrank_mul_finrank ℚ K A, ← Module.finrank_mul_finrank ℚ E K,
    D.dimension, IsQuadraticExtension.finrank_eq_two E K]
  ac_rfl

/-- A vector is in the away reference lattice exactly when its coordinates are integral. -/
theorem mem_awayReferenceLattice_iff (v : V) :
    v ∈ Λ ↔ ∀ i, (basis).repr v i ∈ R₀ := by
  classical
  let := referenceAwayScalarModule (A := A) (p := p)
  rw [Dat.awayReferenceLattice_eq_span_basis]
  constructor
  · intro hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨j, rfl⟩ := hv
      intro i
      rw [Module.Basis.repr_self, Finsupp.single_apply]
      split_ifs
      · exact (R₀).one_mem
      · exact (R₀).zero_mem
    | zero => intro i; simpa only [map_zero, Finsupp.zero_apply] using (R₀).zero_mem
    | add x y _ _ hx hy => intro i; simpa using (R₀).add_mem (hx i) (hy i)
    | smul r x _ hx =>
      intro i
      change (basis).repr ((r : R) • x) i ∈ R₀
      simpa using (R₀).mul_mem r.property (hx i)
  · intro hv
    rw [← (basis).sum_repr v]
    apply Submodule.sum_mem
    intro i _
    change (⟨(basis).repr v i, hv i⟩ : R₀) • (basis) i ∈ Submodule.span R₀ (Set.range (basis))
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Coordinates on the integral away span in the basis extended from the
integer reference lattice. -/
def awayReferenceCoordinates : Λ ≃ₗ[R₀] (Ixs → R₀) where
  toFun v := fun i =>
    ⟨(basis).repr v.val i, (mem_awayReferenceLattice_iff Dat v.val).mp v.property i⟩
  invFun r := ⟨(basis).equivFun.symm (fun i => (r i : R)), by
    apply (mem_awayReferenceLattice_iff Dat _).mpr
    intro i
    change (basis).equivFun ((basis).equivFun.symm (fun j => (r j : R))) i ∈ R₀
    rw [LinearEquiv.apply_symm_apply]
    exact (r i).property⟩
  left_inv v := by
    apply Subtype.ext
    exact (basis).equivFun.symm_apply_apply v.val
  right_inv r := by
    funext i
    apply Subtype.ext
    exact congrFun ((basis).equivFun.apply_symm_apply (fun i => (r i : R))) i
  map_add' v w := by
    funext i
    apply Subtype.ext
    exact congrArg (fun f => f i) ((basis).repr.map_add v.val w.val)
  map_smul' r v := by
    funext i
    apply Subtype.ext
    exact congrArg (fun f => f i) ((basis).repr.map_smul (r : R) v.val)

local notation "coords" => Dat.awayReferenceCoordinates

private def sourceResidues : Λ →+ (Ixs → ZMod k.val) :=
  AddMonoidHom.pi fun i => (awayIntegralResidue hAway k).toAddMonoidHom.comp
    ((LinearMap.proj i).comp (coords).toLinearMap).toAddMonoidHom

private theorem sourceResidues_eq_zero_iff (v : Λ) :
    sourceResidues hAway k Dat v = 0 ↔ ∃ u : Λ, k.val • u = v := by
  let f : Λ ≃+ (Ixs → R₀) := (coords).toAddEquiv
  constructor
  · intro hv
    have hr (i : Ixs) : ∃ u : R₀, (k.val : R₀) * u = (coords) v i :=
      (awayIntegralResidue_eq_zero_iff hAway k _).mp (congrFun hv i)
    choose u hu using hr
    refine ⟨f.symm u, f.injective ?_⟩
    calc
      f (k.val • f.symm u) = k.val • f (f.symm u) :=
        f.toAddMonoidHom.map_nsmul k.val (f.symm u)
      _ = k.val • u := congrArg (fun z : Ixs → R₀ => k.val • z) (f.apply_symm_apply u)
      _ = f v := funext fun i => (nsmul_eq_mul k.val (u i)).trans (hu i)
  · rintro ⟨w, rfl⟩
    funext i
    change awayIntegralResidue hAway k (f (k.val • w) i) = 0
    exact (awayIntegralResidue_eq_zero_iff hAway k _).mpr ⟨f w i,
      (nsmul_eq_mul k.val (f w i)).symm.trans
        (congrFun (f.toAddMonoidHom.map_nsmul k.val w) i).symm⟩

/-- The quotient of the reference lattice by the level index, in ordered residue coordinates. -/
def awayReferenceResidueCoordinates :
    Dat.awayReferenceResidue k.val ≃+ (Ixs → ZMod k.val) := by
  let r := sourceResidues hAway k Dat
  let f : Dat.awayReferenceResidue k.val →+ (Ixs → ZMod k.val) :=
    QuotientAddGroup.lift _ r (fun v hv => (sourceResidues_eq_zero_iff hAway k Dat v).mpr hv)
  refine AddEquiv.ofBijective f ⟨?_, ?_⟩
  · intro a b he
    induction a using QuotientAddGroup.induction_on with
    | H v =>
      induction b using QuotientAddGroup.induction_on with
      | H w =>
        change r v = r w at he
        apply QuotientAddGroup.eq_iff_sub_mem.mpr
        exact (sourceResidues_eq_zero_iff hAway k Dat _).mp (by
          change r (v - w) = 0
          rw [r.map_sub v w, he, sub_self])
  · intro y
    choose v hv using fun i => awayIntegralResidue_surjective hAway k (y i)
    refine ⟨QuotientAddGroup.mk ((coords).symm v), funext (fun i => ?_)⟩
    change awayIntegralResidue hAway k ((coords) ((coords).symm v) i) = y i
    rw [LinearEquiv.apply_symm_apply, hv]

@[simp] theorem awayReferenceResidueCoordinates_mk (v : Λ) (i : Ixs) :
    awayReferenceResidueCoordinates hAway k Dat (QuotientAddGroup.mk v) i =
      awayIntegralResidue hAway k ((coords) v i) := rfl

/-- The residue coordinates indexed by twice the prescribed abelian dimension. -/
def orderedAwayReferenceResidueCoordinates :
    Dat.awayReferenceResidue k.val ≃+ (Fin (2 * (Module.finrank ℚ E * n ^ 2)) → ZMod k.val) :=
  (awayReferenceResidueCoordinates hAway k Dat).trans
    (AddEquiv.arrowCongr (finCongr Dat.referenceLattice_finrank) (AddEquiv.refl _))

#print axioms primeToReduction_eq_zero_iff
#print axioms awayIntegralResidue_surjective
#print axioms sourceResidues_eq_zero_iff
#print axioms awayIntegralResidue_eq_zero_iff
#print axioms referenceLattice_finrank
#print axioms mem_awayReferenceLattice_iff
#print axioms awayReferenceCoordinates
#print axioms awayReferenceResidueCoordinates
#print axioms awayReferenceResidueCoordinates_mk
#print axioms orderedAwayReferenceResidueCoordinates

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
