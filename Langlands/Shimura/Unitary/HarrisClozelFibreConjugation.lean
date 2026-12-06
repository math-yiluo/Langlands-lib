import Langlands.Shimura.Unitary.HarrisClozelSignOrbitalAverage
import Langlands.TraceFormula.TwistedOrbitalConjugation
import Langlands.BaseChange.RegularTransferMeasures

/-! # Twisted conjugation inside a regular twisted norm fibre -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open scoped TensorProduct
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.HarrisClozel

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Generic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [BorelSpace G] in
private theorem map_eq_transportOrbitSubgroupMeasure {H H' : Subgroup G} (h : H' = H)
    (μ : Measure H) (e : H → H') (he : ∀ c, (e c).val = c.val) :
    Measure.map e μ = transportOrbitSubgroupMeasure h μ := by
  subst h
  have he' : e = id := funext fun c => Subtype.ext (he c)
  subst he'
  exact Measure.map_id

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] in
/-- Carrying a measure along an equality of subgroups keeps Haar measures. -/
theorem transportOrbitSubgroupMeasure_isHaarMeasure {H H' : Subgroup G} (h : H' = H)
    (μ : Measure H)
    [μ.IsHaarMeasure] : (transportOrbitSubgroupMeasure h μ).IsHaarMeasure := by
  subst h
  exact ‹μ.IsHaarMeasure›

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [BorelSpace G] in
/-- Carrying a measure along an equality of subgroups keeps regularity. -/
theorem transportOrbitSubgroupMeasure_regular {H H' : Subgroup G} (h : H' = H)
    (μ : Measure H)
    [μ.Regular] : (transportOrbitSubgroupMeasure h μ).Regular := by
  subst h
  exact ‹μ.Regular›

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [BorelSpace G] in
/-- Carrying a measure along an equality of subgroups keeps right invariance. -/
theorem transportOrbitSubgroupMeasure_isMulRightInvariant {H H' : Subgroup G} (h : H' = H)
    (μ : Measure H)
    [μ.IsMulRightInvariant] : (transportOrbitSubgroupMeasure h μ).IsMulRightInvariant := by
  subst h
  exact ‹μ.IsMulRightInvariant›

omit [T2Space G] [LocallyCompactSpace G] in
/-- Carrying both measures along an equality of subgroups keeps compatibility. -/
theorem isCompatible_transportOrbitMeasures {H H' : Subgroup G} (h : H' = H) (μG : Measure G)
    (μ : Measure H) [μ.IsMulRightInvariant]
    [(transportOrbitSubgroupMeasure h μ).IsMulRightInvariant]
    (ν : Measure (LeftQuotient H)) (hν : IsCompatible H μG μ ν) :
    IsCompatible H' μG (transportOrbitSubgroupMeasure h μ) (transportOrbitQuotientMeasure h ν) := by
  subst h
  exact hν

omit [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- Carrying a quotient measure along two equalities of subgroups is carrying it along
their composite. -/
theorem transportOrbitQuotientMeasure_trans {H H' H'' : Subgroup G} (h₁ : H'' = H')
    (h₂ : H' = H) (ν : Measure (LeftQuotient H)) :
    transportOrbitQuotientMeasure h₁ (transportOrbitQuotientMeasure h₂ ν) =
      transportOrbitQuotientMeasure (h₁.trans h₂) ν := by
  subst h₁
  subst h₂
  rfl

/-- Twisted conjugation by an element commuting with the twisted centralizer, when it
keeps the embedded centralizer, preserves the twisted orbital integral for the quotient
measure carried along the equality of centralizers. -/
theorem twistedOrbitalIntegral_twistedConj_eq_of_commute (θ : G →* G) (x g : G)
    (hC : twistedCentralizer θ (twistedConj θ g x) = twistedCentralizer θ x)
    (hcomm : ∀ c ∈ twistedCentralizer θ x, g⁻¹ * c * g = c)
    (hclosed : IsClosed (twistedCentralizer θ x : Set G))
    (μG : Measure G) [μG.IsMulLeftInvariant]
    (μC : Measure (twistedCentralizer θ x)) [μC.IsHaarMeasure] [μC.Regular]
    [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θ x)))
    (hν : IsCompatible (twistedCentralizer θ x) μG μC ν) (f : G → ℂ) :
    twistedOrbitalIntegral θ (twistedConj θ g x) (transportOrbitQuotientMeasure hC ν) f =
      twistedOrbitalIntegral θ x ν f := by
  let μC' := transportOrbitSubgroupMeasure hC μC
  let : μC'.IsHaarMeasure := transportOrbitSubgroupMeasure_isHaarMeasure hC μC
  let : μC'.Regular := transportOrbitSubgroupMeasure_regular hC μC
  let : μC'.IsMulRightInvariant := transportOrbitSubgroupMeasure_isMulRightInvariant hC μC
  have h₁ := isCompatible_twistedQuotientConj (θ := θ) (x := g) (δ := x) μC μG ν hν
  have hμ : Measure.map (TraceFormula.twistedCentralizerConj θ g x) μC = μC' :=
    map_eq_transportOrbitSubgroupMeasure hC μC _ (fun c => hcomm c.val c.property)
  let : (Measure.map (TraceFormula.twistedCentralizerConj θ g x) μC).IsMulRightInvariant :=
    map_twistedCentralizerConj_isMulRightInvariant θ g x μC
  have h₂ := isCompatible_transportOrbitMeasures hC μG μC ν hν
  have hclosed' : IsClosed (twistedCentralizer θ (twistedConj θ g x) : Set G) := hC ▸ hclosed
  let : BorelSpace (twistedCentralizer θ (twistedConj θ g x)) :=
    Subtype.borelSpace (· ∈ twistedCentralizer θ (twistedConj θ g x))
  have heq := IsCompatible.eq_smul_of_subgroup_smul hclosed' h₂ h₁ (c := 1)
    (by rw [one_smul, hμ])
  rw [one_smul] at heq
  rw [heq]
  exact twistedOrbitalIntegral_twistedQuotientConj θ g x ν f

end Generic

section Division

open Langlands.ClassFieldTheory.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] {n : ℕ}
  (D : CentralSimpleUnitaryData E F A n) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "σ" => D.toSecondKindInvolution
local notation "s" => D.involution.baseChange (Adeles E)
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "N₀" => (s).twistedNorm (baseChangeUnit (Adeles E) δ)

private local instance : Field (D.involution.normCentralizer δ) :=
  regularNormCentralizerField σ δ hreg.out

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [IsScalarTower E F A] in
/-- The scalar extension of the norm centralizer of a regular twisted norm is commutative,
being a tensor product of the field `normCentralizer δ` with a commutative algebra. -/
private theorem baseChangeNormCentralizer_mul_comm
    (a b : (s).normCentralizer (baseChangeUnit (Adeles E) δ)) : a * b = b * a := by
  let Φ := (regularNormTensorTowerEquiv σ δ (Adeles E)).toRingEquiv.trans
    (normCentralizerBaseChangeEquiv (Adeles E) D.involution δ).toRingEquiv
  obtain ⟨a', rfl⟩ := Φ.surjective a
  obtain ⟨b', rfl⟩ := Φ.surjective b
  rw [← _root_.map_mul, ← _root_.map_mul]
  exact congrArg Φ (@mul_comm _ (Algebra.TensorProduct.instCommSemiring
    (R := regularNormFixedField σ δ) (A := D.involution.normCentralizer δ)
    (B := regularNormFixedField σ δ ⊗[E] Adeles E)).toCommMagma a' b')

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] [IsScalarTower E F A] in
/-- Two adelic units commuting with the extended regular norm commute with each other. -/
theorem commute_of_commute_baseChangeRegularNorm (x y : (Adeles E ⊗[E] A)ˣ)
    (hx : Commute x N₀) (hy : Commute y N₀) : Commute x y := by
  have huv : (s).normCentralizerUnitsOfCommute (baseChangeUnit (Adeles E) δ) x hx *
      (s).normCentralizerUnitsOfCommute (baseChangeUnit (Adeles E) δ) y hy =
      (s).normCentralizerUnitsOfCommute (baseChangeUnit (Adeles E) δ) y hy *
      (s).normCentralizerUnitsOfCommute (baseChangeUnit (Adeles E) δ) x hx :=
    Units.ext (baseChangeNormCentralizer_mul_comm D δ _ _)
  have h := congrArg ((s).normCentralizerUnitsVal (baseChangeUnit (Adeles E) δ)) huv
  rw [_root_.map_mul, _root_.map_mul, normCentralizerUnitsVal_ofCommute,
    normCentralizerUnitsVal_ofCommute] at h
  exact h

omit [Algebra.IsCentral F A] hreg in
private theorem mem_normOneTwistedCentralizer_iff (x z : Nd) :
    z ∈ twistedCentralizer θN x ↔
      coord z.val ∈ twistedCentralizer (s).inverseUnits (coord x.val) := by
  rw [mem_twistedCentralizer, mem_twistedCentralizer]
  have ht : coord (θN z).val = (s).inverseUnits (coord z.val) :=
    divisionAdelicTensorUnitsEquiv_involution D z.val
  rw [← ht, ← _root_.map_inv, ← _root_.map_mul, ← _root_.map_mul, (coord).injective.eq_iff]
  exact Subtype.val_injective.eq_iff.symm

omit [Algebra.IsCentral F A] hreg in
private theorem coord_twistedConj (g x : Nd) :
    coord (twistedConj θN g x).val =
      twistedConj (s).inverseUnits (coord g.val) (coord x.val) := by
  have ht : coord (θN g).val = (s).inverseUnits (coord g.val) :=
    divisionAdelicTensorUnitsEquiv_involution D g.val
  rw [twistedConj_apply, twistedConj_apply, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, _root_.map_mul, _root_.map_mul, _root_.map_inv, ht]

private theorem commute_of_inv_mul_mul_eq {M : Type*} [Group M] (a b : M)
    (h : a⁻¹ * b * a = b) : Commute a b := by
  rw [mul_assoc, inv_mul_eq_iff_eq_mul] at h
  exact h.symm

omit [Algebra.IsCentral F A] hreg in
/-- A norm-one conjugator between two points of the regular norm fibre commutes with
the norm. -/
private theorem commute_twistedNorm_of_twistedConj (x g : Nd)
    (hx : (s).twistedNorm (coord x.val) = N₀)
    (hg : (s).twistedNorm (coord (twistedConj θN g x).val) = N₀) :
    Commute (coord g.val) N₀ := by
  rw [coord_twistedConj, twistedNorm_twistedConj, hx] at hg
  exact commute_of_inv_mul_mul_eq _ _ hg

omit [Algebra.IsCentral F A] hreg in
/-- The common twisted centralizer of the norm-one points in the regular twisted norm
fibre of `δ`: the norm-one points whose real-base tensor coordinates lie in the twisted
centralizer of `δ` extended to the adeles of the real base field. -/
def divisionNormOneFibreCentralizer : Subgroup Nd :=
  (twistedCentralizer (s).inverseUnits (baseChangeUnit (Adeles E) δ)).comap
    ((coord).toMonoidHom.comp (Nd).subtype)

/-- Each norm-one point of the regular twisted norm fibre of `δ` has twisted centralizer
`divisionNormOneFibreCentralizer D δ`. -/
theorem divisionNormOne_twistedCentralizer_eq_fibreCentralizer (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = N₀) :
    twistedCentralizer θN x = divisionNormOneFibreCentralizer D δ := by
  ext z
  rw [mem_normOneTwistedCentralizer_iff,
    twistedCentralizer_eq_of_sameRegularNorm_baseChange σ δ (Adeles E) _ hx]
  rfl

/-- Points of the norm-one group in one regular twisted norm fibre have the same
embedded twisted centralizer. -/
theorem divisionNormOne_twistedCentralizer_eq_of_twistedNorm_eq (x y : Nd)
    (hx : (s).twistedNorm (coord x.val) = N₀) (hy : (s).twistedNorm (coord y.val) = N₀) :
    twistedCentralizer θN y = twistedCentralizer θN x := by
  rw [divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx,
    divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ y hy]

/-- A norm-one conjugator between two points of a regular twisted norm fibre commutes
with the twisted centralizer of the first point. -/
theorem divisionNormOne_conj_eq_of_mem_twistedCentralizer (x g : Nd)
    (hx : (s).twistedNorm (coord x.val) = N₀)
    (hg : (s).twistedNorm (coord (twistedConj θN g x).val) = N₀)
    (c : Nd) (hc : c ∈ twistedCentralizer θN x) : g⁻¹ * c * g = c := by
  have hcx : twistedConj θN c x = x := by rw [twistedConj_apply]; exact hc
  have hc' : (s).twistedNorm (coord (twistedConj θN c x).val) = N₀ := by rw [hcx, hx]
  have h := commute_of_commute_baseChangeRegularNorm D δ _ _
    (commute_twistedNorm_of_twistedConj D δ x g hx hg)
    (commute_twistedNorm_of_twistedConj D δ x c hx hc')
  apply Subtype.ext
  apply (coord).injective
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, _root_.map_mul, _root_.map_mul,
    _root_.map_inv, mul_assoc, ← h.eq, inv_mul_cancel_left]

omit [Algebra.IsCentral F A] hreg in
theorem isClosed_divisionNormOneTwistedCentralizer (x : Nd) :
    IsClosed (twistedCentralizer θN x : Set Nd) :=
  isClosed_eq ((continuous_inv.mul continuous_const).mul
    (divisionNormOneInvolution D).continuous) continuous_const

/-- Twisted conjugation inside a regular twisted norm fibre of the norm-one division
group preserves twisted orbital integrals, for the quotient measure carried along the
common embedded centralizer. -/
theorem divisionNormOne_twistedOrbitalIntegral_twistedConj_eq (x g : Nd)
    (hx : (s).twistedNorm (coord x.val) = N₀)
    (hg : (s).twistedNorm (coord (twistedConj θN g x).val) = N₀)
    (μG : Measure Nd) [μG.IsMulLeftInvariant]
    (μC : Measure (twistedCentralizer θN x)) [μC.IsHaarMeasure] [μC.Regular]
    [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (twistedCentralizer θN x)))
    (hν : IsCompatible (twistedCentralizer θN x) μG μC ν) (f : Nd → ℂ) :
    twistedOrbitalIntegral θN (twistedConj θN g x)
        (transportOrbitQuotientMeasure
          (divisionNormOne_twistedCentralizer_eq_of_twistedNorm_eq D δ x _ hx hg) ν) f =
      twistedOrbitalIntegral θN x ν f :=
  twistedOrbitalIntegral_twistedConj_eq_of_commute θN x g _
    (divisionNormOne_conj_eq_of_mem_twistedCentralizer D δ x g hx hg)
    (isClosed_divisionNormOneTwistedCentralizer D x) μG μC ν hν f

end Division

end Langlands.Shimura.HarrisClozel
