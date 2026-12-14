import Langlands.Shimura.Unitary.HarrisClozelRegularFibreExpansion
import Langlands.TraceFormula.TwistedRepresentativeChange
import Langlands.JacquetLanglands.TransportedEllipticCharacter

/-! # Fibre representatives with unitary twisted norm

The geometric side of the simple twisted trace formula of a canonical norm-one test on the Harris
division group is indexed by representatives `r k` of the contributing twisted classes, together
with units `δ k` of the division algebra whose twisted norms are the coordinate twisted norms of
the representatives (`exists_regular_fibres_of_hasRegularTwistedNormSupport`). Given a set `T` of
units of the division algebra, this module replaces each representative by a principal twisted
conjugate, and each unit by the matching twisted conjugate, so that the twisted norm of the new
unit lies in `T` whenever the old twisted norm is conjugate into `T` by a unit of the division
algebra. The main case is the unitary group of the involution. The geometric expansion keeps its
value under this change. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

section Principal

variable (F A) in
/-- The principal norm-one point of the Harris division group given by a unit of the division
algebra `A`. -/
def divisionRationalNormOne : Aˣ →* Nd :=
  (rationalNormOne F Gd).comp (divisionRationalUnitsEquiv A).symm.toMonoidHom

omit [IsTotallyComplex F] [Algebra.IsCentral F A] in
/-- Principal points given by units of `A` lie in the principal norm-one subgroup. -/
theorem divisionRationalNormOne_mem (y : Aˣ) : divisionRationalNormOne F A y ∈ Γ :=
  ⟨_, rfl⟩

omit [IsTotallyReal E] [IsTotallyComplex F] [Algebra.IsQuadraticExtension E F]
  [Algebra.IsCentral F A] in
/-- In the tensor coordinates, the principal point given by `y` is `1 ⊗ y`. -/
theorem coord_divisionRationalNormOne (y : Aˣ) :
    coord (divisionRationalNormOne F A y).val = baseChangeUnit (Adeles E) y := by
  change coord (rationalNormOne F Gd ((divisionRationalUnitsEquiv A).symm y)).val = _
  rw [rationalNormOne_val, divisionAdelicTensorUnitsEquiv_rational, MulEquiv.apply_symm_apply]

omit [Algebra.IsCentral F A] in
/-- In the tensor coordinates, Clozel's twisted conjugation on the norm-one points is twisted
conjugation for the extended involution. -/
theorem coord_twistedConj_normOne (g x : Nd) :
    coord (twistedConj θN g x).val =
      twistedConj (s).inverseUnits (coord g.val) (coord x.val) := by
  have ht : coord (θN g).val = (s).inverseUnits (coord g.val) :=
    divisionAdelicTensorUnitsEquiv_involution D g.val
  rw [twistedConj_apply, twistedConj_apply, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, _root_.map_mul, _root_.map_mul, _root_.map_inv, ht]

omit [Algebra.IsCentral F A] in
/-- Twisted conjugation by the principal point given by `y` conjugates the coordinate twisted
norm by `1 ⊗ y`. -/
theorem twistedNorm_coord_twistedConj_divisionRationalNormOne (y : Aˣ) (x : Nd) :
    (s).twistedNorm (coord (twistedConj θN (divisionRationalNormOne F A y) x).val) =
      (baseChangeUnit (Adeles E) y)⁻¹ * (s).twistedNorm (coord x.val) *
        baseChangeUnit (Adeles E) y := by
  rw [coord_twistedConj_normOne, coord_divisionRationalNormOne, twistedNorm_twistedConj]

end Principal

section Reselection

/-- **Representatives with twisted norm in a given set.** Let `r` be a family of contributing
twisted classes and `δ k` units of `A` with regular twisted norms equal to the coordinate twisted
norms of the representatives, and let `T` be a set of units of `A`. Then there are principal
twisted conjugates `r' k` of the representatives and units `δ' k` with regular twisted norms equal
to the coordinate twisted norms of the `r' k`, such that for each `k` either the twisted norm of
`δ' k` lies in `T`, or no conjugate of it by a unit of `A` does. -/
theorem exists_twistedConjugate_norm_mem (T : Set Aˣ) {φ : Nd → ℂ}
    (r : ContributingTwistedClasses Γ θN φ) (δ : Fin r.count → Aˣ)
    (hreg : ∀ k, IsRegular F A (D.involution.twistedNorm (δ k)))
    (hδ : ∀ k, (s).twistedNorm (coord (r.representative k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δ k))) :
    ∃ (r' : Fin r.count → Γ) (δ' : Fin r.count → Aˣ),
      (∀ k, IsTwistedConjugate Γ θN (r.representative k : Nd) (r' k : Nd)) ∧
      (∀ k, IsRegular F A (D.involution.twistedNorm (δ' k))) ∧
      (∀ k, (s).twistedNorm (coord (r' k : Nd).val) =
        (s).twistedNorm (baseChangeUnit (Adeles E) (δ' k))) ∧
      ∀ k, D.involution.twistedNorm (δ' k) ∈ T ∨
        ∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm (δ' k) * y ∉ T := by
  have key (k : Fin r.count) : ∃ y : Aˣ,
      y⁻¹ * D.involution.twistedNorm (δ k) * y ∈ T ∨
        ∀ z : Aˣ, z⁻¹ * D.involution.twistedNorm (δ k) * z ∉ T := by
    by_cases h : ∃ y : Aˣ, y⁻¹ * D.involution.twistedNorm (δ k) * y ∈ T
    · obtain ⟨y, hy⟩ := h
      exact ⟨y, Or.inl hy⟩
    · push Not at h
      exact ⟨1, Or.inr h⟩
  choose y hy using key
  have hmem (k : Fin r.count) :
      twistedConj θN (divisionRationalNormOne F A (y k)) (r.representative k : Nd) ∈ Γ := by
    have hg := divisionRationalNormOne_mem (F := F) (y k)
    have hθ : θN (divisionRationalNormOne F A (y k)) ∈ Γ :=
      (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D _).mpr hg
    rw [twistedConj_apply]
    exact Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.inv_mem _ hg) (r.representative k).prop) hθ
  have hnorm (k : Fin r.count) : D.involution.twistedNorm
      (twistedConj D.involution.inverseUnits (y k) (δ k)) =
        (y k)⁻¹ * D.involution.twistedNorm (δ k) * y k :=
    twistedNorm_twistedConj _ _ _
  refine ⟨fun k => ⟨_, hmem k⟩, fun k => twistedConj D.involution.inverseUnits (y k) (δ k),
    fun k => ⟨_, divisionRationalNormOne_mem (F := F) (y k), rfl⟩, fun k => ?_, fun k => ?_,
    fun k => ?_⟩
  · rw [hnorm k]
    exact (hreg k).conjugate (y k)
  · change (s).twistedNorm (coord (twistedConj θN (divisionRationalNormOne F A (y k))
      (r.representative k : Nd)).val) = _
    rw [twistedNorm_coord_twistedConj_divisionRationalNormOne, hδ k, twistedNorm_baseChange,
      twistedNorm_baseChange, hnorm k, _root_.map_mul, _root_.map_mul, _root_.map_inv]
  · rw [hnorm k]
    rcases hy k with h | h
    · exact Or.inl h
    · refine Or.inr fun z hz => h (y k * z) ?_
      have he : (y k * z)⁻¹ * D.involution.twistedNorm (δ k) * (y k * z) =
          z⁻¹ * ((y k)⁻¹ * D.involution.twistedNorm (δ k) * y k) * z := by
        group
      rw [he]
      exact hz

/-- **Representatives with unitary twisted norm.** The case of
`exists_twistedConjugate_norm_mem` where `T` is the unitary group of the involution of `A`: for
each `k` either the twisted norm of `δ' k` is unitary, or no conjugate of it by a unit of `A`
is. -/
theorem exists_twistedConjugate_unitaryNorm {φ : Nd → ℂ}
    (r : ContributingTwistedClasses Γ θN φ) (δ : Fin r.count → Aˣ)
    (hreg : ∀ k, IsRegular F A (D.involution.twistedNorm (δ k)))
    (hδ : ∀ k, (s).twistedNorm (coord (r.representative k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δ k))) :
    ∃ (r' : Fin r.count → Γ) (δ' : Fin r.count → Aˣ),
      (∀ k, IsTwistedConjugate Γ θN (r.representative k : Nd) (r' k : Nd)) ∧
      (∀ k, IsRegular F A (D.involution.twistedNorm (δ' k))) ∧
      (∀ k, (s).twistedNorm (coord (r' k : Nd).val) =
        (s).twistedNorm (baseChangeUnit (Adeles E) (δ' k))) ∧
      ∀ k, D.involution.twistedNorm (δ' k) ∈ D.involution.unitary ∨
        ∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm (δ' k) * y ∉ D.involution.unitary :=
  exists_twistedConjugate_norm_mem D (D.involution.unitary : Set Aˣ) r δ hreg hδ

end Reselection

section Expansion

variable (p : Langlands.Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
  [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
  [Algebra.IsCentral (FiniteCompletion F p) Δ]
  (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)

/-- **The geometric expansion at representatives with twisted norm in a given set.** Let `f`
have regular local twisted norm support at a finite place `p`, let the geometric side of the simple
twisted trace formula of its canonical norm-one average be `t` with the representatives of a
family of contributing twisted classes, and let `T` be a set of units of `A`. Then there are a
family `r'` of contributing twisted classes and units `δ k` of `A` with regular twisted norms equal
to the coordinate twisted norms of the representatives `r' k`, such that for each `k` either the
twisted norm of `δ k` lies in `T` or no conjugate of it by a unit of `A` does, and the geometric
side is `t` with the representatives of `r'`. -/
theorem exists_simpleTraceGeometricExpansion_norm_mem (hG : IsConnectedReductive Gd)
    (f : C_c(AG, ℂ)) (hsupp : HasRegularTwistedNormSupport D p tp f) (T : Set Aˣ)
    [(Measure.haar : Measure Nd).IsMulLeftInvariant] (t : ℂ)
    (r : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f))
    (hexp : SimpleTraceGeometricExpansion Γ θN (Measure.haar : Measure Nd)
      (canonicalNormOneTest F Gd hG f) t r.representative) :
    ∃ (r' : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f))
      (δ : Fin r'.count → Aˣ),
      (∀ k, IsRegular F A (D.involution.twistedNorm (δ k))) ∧
      (∀ k, (s).twistedNorm (coord (r'.representative k : Nd).val) =
        (s).twistedNorm (baseChangeUnit (Adeles E) (δ k))) ∧
      (∀ k, D.involution.twistedNorm (δ k) ∈ T ∨
        ∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm (δ k) * y ∉ T) ∧
      SimpleTraceGeometricExpansion Γ θN (Measure.haar : Measure Nd)
        (canonicalNormOneTest F Gd hG f) t r'.representative := by
  obtain ⟨δ, hreg, hδ⟩ := exists_regular_fibres_of_hasRegularTwistedNormSupport D p tp hG f hsupp r
  obtain ⟨r', δ', hconj, hreg', hδ', hT⟩ :=
    exists_twistedConjugate_norm_mem D T r δ hreg hδ
  exact ⟨r.reselect r' hconj, δ', hreg', hδ', hT,
    SimpleTraceGeometricExpansion.reselect Γ θN (Measure.haar : Measure Nd) t r r' hconj hexp⟩

/-- **The geometric expansion at representatives with unitary twisted norm.** The case of
`exists_simpleTraceGeometricExpansion_norm_mem` where `T` is the unitary group of the involution
of `A`. -/
theorem exists_unitaryNorm_simpleTraceGeometricExpansion (hG : IsConnectedReductive Gd)
    (f : C_c(AG, ℂ)) (hsupp : HasRegularTwistedNormSupport D p tp f)
    [(Measure.haar : Measure Nd).IsMulLeftInvariant] (t : ℂ)
    (r : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f))
    (hexp : SimpleTraceGeometricExpansion Γ θN (Measure.haar : Measure Nd)
      (canonicalNormOneTest F Gd hG f) t r.representative) :
    ∃ (r' : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f))
      (δ : Fin r'.count → Aˣ),
      (∀ k, IsRegular F A (D.involution.twistedNorm (δ k))) ∧
      (∀ k, (s).twistedNorm (coord (r'.representative k : Nd).val) =
        (s).twistedNorm (baseChangeUnit (Adeles E) (δ k))) ∧
      (∀ k, D.involution.twistedNorm (δ k) ∈ D.involution.unitary ∨
        ∀ y : Aˣ, y⁻¹ * D.involution.twistedNorm (δ k) * y ∉ D.involution.unitary) ∧
      SimpleTraceGeometricExpansion Γ θN (Measure.haar : Measure Nd)
        (canonicalNormOneTest F Gd hG f) t r'.representative :=
  exists_simpleTraceGeometricExpansion_norm_mem D p tp hG f hsupp
    (D.involution.unitary : Set Aˣ) t r hexp

end Expansion

end Langlands.Shimura.HarrisClozel
