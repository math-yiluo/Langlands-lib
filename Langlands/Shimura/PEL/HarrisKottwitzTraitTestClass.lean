import Langlands.Shimura.PEL.HarrisKottwitzTraitCrystal
import Langlands.Shimura.PEL.HarrisKottwitzPositionLattice
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres

/-! # The regular elliptic class of a fixed tuple in Hodge position -/
noncomputable section
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzGlobal KottwitzLocal KottwitzDual
open _root_.CategoryTheory _root_.AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
set_option quotPrecheck false
set_option maxHeartbeats 1500000
open CentralSimpleUnitaryData HarrisKottwitzPrimeLocalTuple IntegralRepresentation
open KottwitzUnramified Global.PrimeToFiniteAdeleCoordinates IsLocalRing

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    [Module.Finite ℚ A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E (algebraMap L K) τ₀)}
private local instance {p : ℕ} [Fact p.Prime] (J : PadicField.{0} p) : CharZero J.Carrier :=
  Algebra.charZero_of_charZero (Padic p) J.Carrier
set_option Elab.async false
set_option linter.unusedSectionVars false
open private isRegularRational_of_stableConj from
  Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres

variable [IsCMField K]
section Test
variable {p : ℕ} [Fact p.Prime]
    {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
    {θ : ℂ →+* PadicAlgCl p} {j : ℕ}
    (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction j)
local notation "G" => T.ExtensionPoints
local notation "J" => T.extension.field.Carrier
local notation "σ" => T.extension.frobenius.restrictScalars ℚ
local notation "R" => matrixOrder T.geometric (T.extension.embedding.restrictScalars ℚ)

/-- The twisted conjugacy orbit meets the support of the local test. -/
def HasHodgeTranslate (δ : G) : Prop :=
  ∃ y : G, (↑(y⁻¹ * δ * T.twist y) : G ⧸ T.extensionSubgroup) ∈ T.phi.val.support

theorem hasHodgeTranslate_iff (δ : G) : HasHodgeTranslate T δ ↔
    ∃ (y : G) (k l : T.extensionSubgroup), y⁻¹ * δ * T.twist y = k.val * T.representative * l.val := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨y, factor_of_phi_mem_support T hy⟩
  · rintro ⟨y, k, l, he⟩
    refine ⟨y, (phi_mem_support_iff T).mpr ⟨k, ?_⟩⟩
    rw [he]
    exact (QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact l.property)).symm

theorem twist_mem_level_iff (x : G) : T.twist x ∈ T.extensionSubgroup ↔ x ∈ T.extensionSubgroup := by
  exact and_congr (frobenius_mem_testOrder T x.val.1.val) (frobenius_mem_testOrder T x.val.1.inv)

/-- The translated position tested on the tangent quotient amounts to twisting
both the representative and the translating coordinate. -/
theorem hasHodgeTranslate_shift (δ : G) : HasHodgeTranslate T δ ↔
    ∃ (x : G) (k l : T.extensionSubgroup),
      x⁻¹ * δ * T.twist x = k.val * T.twist T.representative * l.val := by
  have ht : Function.Bijective T.twist :=
    (D.rationalInvolution.pointsEquiv σ).bijective
  have shift (y : G) : (δ * T.twist y)⁻¹ * δ * T.twist (δ * T.twist y) =
      T.twist (y⁻¹ * δ * T.twist y) := by
    rw [mul_inv_rev, mul_assoc (T.twist y)⁻¹, inv_mul_cancel]
    simp only [map_mul, map_inv, mul_one, mul_assoc]
  rw [hasHodgeTranslate_iff]
  constructor
  · rintro ⟨y, k, l, he⟩
    refine ⟨δ * T.twist y, ⟨_, (twist_mem_level_iff T _).mpr k.property⟩,
      ⟨_, (twist_mem_level_iff T _).mpr l.property⟩, ?_⟩
    rw [shift, he, map_mul, map_mul]
  · rintro ⟨x, ⟨k,hk⟩, ⟨l,hl⟩, he⟩
    obtain ⟨y, hy⟩ := ht.2 (δ⁻¹ * x)
    obtain ⟨k,rfl⟩ := ht.2 k
    obtain ⟨l,rfl⟩ := ht.2 l
    refine ⟨y, ⟨k, (twist_mem_level_iff T _).mp hk⟩, ⟨l, (twist_mem_level_iff T _).mp hl⟩, ht.1 ?_⟩
    rw [← shift, hy, mul_inv_cancel_left, map_mul, map_mul]
    exact he

variable {T} {δ : T.ExtensionPoints}

theorem HasHodgeTranslate.conditions (h : HasHodgeTranslate T δ) :
    HasVirtualLattice (D := D) T.extension δ ∧
      HasVirtualCocharacter T.extension T.geometric C.hodgeFunction δ := by
  obtain ⟨y,k,l,he⟩ := (hasHodgeTranslate_iff T δ).mp h
  exact ⟨lattice_of_test_coset (T := T) y k l he, cocharacter_of_test_coset (T := T) y k l he⟩

variable {t₀ : KottwitzTriple D p T.extension.field.Carrier}

/-- The regular elliptic index of an admissible triple. -/
def VirtualAdmissible.index (h : VirtualAdmissible T.extension C T.geometric t₀)
    (hdiv : D.IsDivision) : frobeniusRegularEllipticClasses T := by
  let q : frobeniusEllipticClasses T := Quotient.mk _ ⟨t₀, h.matching⟩
  have he : KottwitzTriple.Equivalent σ q.out.val t₀ := Quotient.exact (Quotient.out_eq q)
  exact ⟨q, isRegularRational_of_stableConj hdiv h.regular he.1.symm⟩

theorem VirtualAdmissible.index_spec (h : VirtualAdmissible T.extension C T.geometric t₀)
    (hdiv : D.IsDivision) : KottwitzTriple.Equivalent σ
      (tripleRepresentative D C T (h.index (T := T) hdiv).val) t₀ :=
  Quotient.exact (Quotient.out_eq (h.index (T := T) hdiv).val)

/-- The three conjugacies determine the index uniquely. -/
theorem VirtualAdmissible.eq_index_iff (h : VirtualAdmissible T.extension C T.geometric t₀)
    (hdiv : D.IsDivision) (a : frobeniusRegularEllipticClasses T) :
    a = h.index (T := T) hdiv ↔ KottwitzTriple.Equivalent σ (tripleRepresentative D C T a.val) t₀ := by
  constructor
  · rintro rfl
    exact h.index_spec (T := T) hdiv
  · intro he
    apply Subtype.ext
    exact (Quotient.out_eq a.val).symm.trans (Quotient.sound he)

end Test

variable
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U : TameLevel D p}
    {g : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p}
    {v : FinitePlacesAbove K (rationalPrimePlace p)}
    {RW : IntegralRepresentation Dat P hAway compatibility
      (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹))}
    {m : ℕ} {y : traitGeometricBase v ⟶ RW.scheme}
    (t : FixedTuple RW
      (CompactOpenLevel.heckeLeft U U (MulOpposite.op g⁻¹))
      (CompactOpenLevel.heckeRight U U (MulOpposite.op g⁻¹))
      (traitGeometricFrobenius v m) y)

private local instance : QuasiSeparatedSpace (traitGeometricBase v).obj.left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec (.of (LocalResidueClosure v.1))))

variable
    (η : t.representative.tuple.AwayFrame hAway compatibility (traitAwayPoint v))
    (hη : t.representative.level.orbit (traitAwayPoint v) =
      TameOrbit.mk _ (fun x => η.1 x))
variable (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
variable (hdiv : D.IsDivision) (q₀ : ℕ) [Fact q₀.Prime] (hq : q₀ ≠ p)
    (cq : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace q₀) n)
    (wq : FinitePlacesAbove K (rationalPrimePlace q₀)) (f : D.toSecondKindInvolution.rationalInvolution.PrimeToPoints p → ℂ)
    (hs : HasRegularAwaySupportAt D q₀ hq cq wq f) (hf : f (t.traitFramedFrobenius η hη) ≠ 0)
variable (Δ : VirtualDieudonne p (LocalResidueClosure v.1))
variable {θ : ℂ →+* PadicAlgCl p}
local notation "f₀" => localDegree p θ C.hodgeFunction
variable (T : TestDatum.{0, 0, 0, 0} c θ C.hodgeFunction (inertiaDegree v * m / localDegree p θ C.hodgeFunction))
    (d₀ : D.rationalInvolution.Points T.extension.field.Carrier)
    (hm : 0 < m) (hv : v = harrisPlace p θ C.distinguishedEmbedding)
    (h₀ : TraitCrystalComparison t T.extension d₀ Δ) (ht : HasHodgeTranslate T d₀)
local notation "tπ" => traitCMTriple t η hη c hdiv q₀ hq cq wq f hs hf T.extension d₀
include hm hv h₀ ht

/-- The frame comparison and support suffice for admissibility. -/
theorem traitCMTriple_supported : VirtualAdmissible T.extension C T.geometric tπ :=
  traitCMTriple_frame_admissible t η hη c hdiv q₀ hq cq wq f hs hf Δ T d₀ hm hv h₀
    ht.conditions.1 ht.conditions.2

/-- The fixed tuple gives a regular index whose chosen representative is
related by the three prescribed conjugacies to the tuple's framed triple. -/
theorem traitCMTriple_exists_index : ∃! a : frobeniusRegularEllipticClasses T,
    KottwitzTriple.Equivalent (T.extension.frobenius.restrictScalars ℚ)
      (tripleRepresentative D C T a.val) tπ := by
  have ha := traitCMTriple_supported t η hη c hdiv q₀ hq cq wq f hs hf Δ T d₀ hm hv h₀ ht
  exact ⟨_, ha.index_spec (T := T) hdiv, fun a => (ha.eq_index_iff (T := T) hdiv a).mpr⟩

end Langlands.Shimura.PEL.KottwitzPointCount
