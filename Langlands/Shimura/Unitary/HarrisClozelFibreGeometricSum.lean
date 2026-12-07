import Langlands.Shimura.Unitary.HarrisClozelRationalFibreClasses
import Langlands.TraceFormula.TwistedOrbitalTermInvariance
import Langlands.TraceFormula.SimpleTraceGeometricExpansionSum

/-! # The geometric terms of one regular twisted norm fibre of the norm-one division group

The orbital terms of the rational twisted classes meeting one regular twisted norm fibre of the
norm-one Harris division group add up to half the total weight of the quadratic idèle norm
classes of that fibre, times the volume of the quotient of the fibre centralizer by its
rational points. -/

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

section FibreTerm

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- If `γ` is twisted conjugate under a discrete subgroup `Γ` to a point `x` whose twisted
centralizer is a given subgroup `C₀`, the orbital term at `γ` for any admissible measures is the
volume of `(Γ ∩ C₀) \ C₀` times the orbital integral at `x` for a quotient measure on `C₀ \ G`
carried along the equality of subgroups. -/
theorem twistedOrbitalTerm_eq_of_twistedCentralizer_eq (Γ : Subgroup G) [DiscreteTopology Γ]
    (θ : G →* G) (hθ : Continuous θ) {γ x : G} (hγ : IsTwistedConjugate Γ θ γ x)
    {C₀ : Subgroup G} (h : twistedCentralizer θ x = C₀)
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ γ))]
    [BorelSpace (LeftQuotient (twistedCentralizer θ γ))]
    [MeasurableSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer θ γ)))]
    [BorelSpace (LeftQuotient (Γ.subgroupOf (twistedCentralizer θ γ)))]
    (μG : Measure G) [μG.IsMulLeftInvariant]
    (μC : Measure (twistedCentralizer θ γ)) [μC.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts μC] [μC.IsOpenPosMeasure]
    {νC : Measure (LeftQuotient (twistedCentralizer θ γ))}
    {νΓC : Measure (LeftQuotient (Γ.subgroupOf (twistedCentralizer θ γ)))}
    (hνC : IsCompatible (twistedCentralizer θ γ) μG μC νC)
    (hνΓC : IsCompatible (Γ.subgroupOf (twistedCentralizer θ γ)) μC Measure.count νΓC)
    (μ₀ : Measure C₀) [μ₀.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μ₀]
    [μ₀.IsOpenPosMeasure] {ν₀ : Measure (LeftQuotient C₀)}
    {νΓ₀ : Measure (LeftQuotient (Γ.subgroupOf C₀))}
    (hν₀ : IsCompatible C₀ μG μ₀ ν₀)
    (hνΓ₀ : IsCompatible (Γ.subgroupOf C₀) μ₀ Measure.count νΓ₀) :
    (νΓC Set.univ ≠ ⊤ ↔ νΓ₀ Set.univ ≠ ⊤) ∧
      ∀ φ : G → ℂ, twistedOrbitalTerm Γ θ γ νC νΓC φ =
        ((νΓ₀ Set.univ).toReal : ℂ) *
          twistedOrbitalIntegral θ x (transportOrbitQuotientMeasure h ν₀) φ := by
  subst h
  obtain ⟨h1, -, h3⟩ :=
    twistedOrbitalTerm_eq_of_isTwistedConjugate Γ θ hθ hγ μG μC hνC hνΓC μ₀ hν₀ hνΓ₀
  exact ⟨h1, fun φ => h3 φ⟩

omit [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
/-- A twisted orbital integral vanishes unless the function is nonzero somewhere on the
twisted class. -/
theorem exists_ne_zero_of_twistedOrbitalIntegral_ne_zero (θ : G →* G) (γ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer θ γ))]
    (ν : Measure (LeftQuotient (twistedCentralizer θ γ))) (φ : G → ℂ)
    (h : twistedOrbitalIntegral θ γ ν φ ≠ 0) : ∃ y : G, φ (twistedConj θ y γ) ≠ 0 := by
  by_contra hne
  push Not at hne
  apply h
  rw [twistedOrbitalIntegral, twistedOrbitFunction_eq_zero θ γ hne]
  exact integral_zero _ _

end FibreTerm

section Fibre

open Langlands.ClassFieldTheory.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

local notation "σ" => D.toSecondKindInvolution
local notation "s" => D.involution.baseChange (Adeles E)
local notation "K" => regularNormFixedField D.toSecondKindInvolution δ
local notation "Lδ" => D.toSecondKindInvolution.involution.normCentralizer δ
local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "N₀" => (s).twistedNorm (baseChangeUnit (Adeles E) δ)
local notation "C₀" => divisionNormOneFibreCentralizer D δ

private local instance : Field Lδ := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E Lδ := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension K Lδ :=
  regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional K Lδ :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField Lδ := NumberField.of_module_finite E _
private local instance : NumberField K := NumberField.of_module_finite E _

open Classical in
/-- **The indices of a family of rational norm-one points that meet a twisted norm fibre.**
For a family `r` of rational norm-one points, the indices `j` for which the rational twisted
class of `r j` contains a rational norm-one point whose image in the adelic tensor units has the
same twisted norm as `δ`. -/
noncomputable def divisionFibreIndices {m : ℕ} (r : Fin m → Γ) : Finset (Fin m) :=
  Finset.univ.filter fun j => ∃ q : RationalGroupPoints F Gd,
    (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀ ∧
      IsTwistedConjugate Γ θN (r j : Nd) (rationalNormOne F Gd q)

omit [Algebra.IsCentral F A] hreg in
/-- Membership in `divisionFibreIndices`. -/
theorem mem_divisionFibreIndices {m : ℕ} (r : Fin m → Γ) (j : Fin m) :
    j ∈ divisionFibreIndices D δ r ↔ ∃ q : RationalGroupPoints F Gd,
      (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀ ∧
        IsTwistedConjugate Γ θN (r j : Nd) (rationalNormOne F Gd q) := by
  classical
  simp only [divisionFibreIndices, Finset.mem_filter, Finset.mem_univ, true_and]

variable (μG : Measure (normOneSubgroup F (divisionGroup (E := F) (A := A))))
  [μG.IsMulLeftInvariant]
  (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure] [μC.Regular]
  [μC.IsMulRightInvariant]
  (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
  (hν : IsCompatible (divisionNormOneFibreCentralizer D δ) μG μC ν)
  (f : normOneSubgroup F (divisionGroup (E := F) (A := A)) → ℂ)

include μC hν in
/-- **The geometric terms of one regular twisted norm fibre.** Let `r` be a family of rational
norm-one points, pairwise not twisted conjugate under the rational norm-one points, that
represents every rational twisted class on which `f` does not vanish identically. Assume that
the real sign translation at a real place `w` of the fixed field preserves the fibre orbital
integrals. Then the class weights have finite support `S`, and the orbital terms indexed by
`divisionFibreIndices D δ r`, the indices whose class meets the regular twisted norm fibre of
`δ`, add up to the volume of `(Γ ∩ C₀) \ C₀` times half the total weight. -/
theorem exists_sum_fibre_twistedOrbitalTerm_eq_half (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (w : NumberField.InfinitePlace K) (hw : w.IsReal)
    (hsign : ∀ (x : Nd) (hx : (s).twistedNorm (coord x.val) = N₀),
      divisionNormOneFibreOrbitalIntegral D δ ν f (divisionRegularNormSignUnit D δ w * x)
          (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
        divisionNormOneFibreOrbitalIntegral D δ ν f x hx)
    {m : ℕ} (r : Fin m → Γ)
    (hdist : ∀ i j, IsTwistedConjugate Γ θN (r i : Nd) (r j : Nd) → i = j)
    (hcov : ∀ g : Γ, (∃ y : Nd, f (twistedConj θN y g) ≠ 0) →
      ∃ i, IsTwistedConjugate Γ θN (r i : Nd) g)
    [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer θN (r j : Nd)))]
    [∀ j, BorelSpace (LeftQuotient (twistedCentralizer θN (r j : Nd)))]
    [∀ j, MeasurableSpace (LeftQuotient
      ((rationalNormOneSubgroup F Gd).subgroupOf (twistedCentralizer θN (r j : Nd))))]
    [∀ j, BorelSpace (LeftQuotient
      ((rationalNormOneSubgroup F Gd).subgroupOf (twistedCentralizer θN (r j : Nd))))]
    (μCj : ∀ j, Measure (twistedCentralizer θN (r j : Nd)))
    [∀ j, (μCj j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μCj j)]
    [∀ j, (μCj j).IsOpenPosMeasure]
    (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer θN (r j : Nd))))
    (νD : ∀ j, Measure (LeftQuotient
      ((rationalNormOneSubgroup F Gd).subgroupOf (twistedCentralizer θN (r j : Nd)))))
    (hνC : ∀ j, IsCompatible (twistedCentralizer θN (r j : Nd)) μG (μCj j) (νC j))
    (hνD : ∀ j, IsCompatible
      ((rationalNormOneSubgroup F Gd).subgroupOf (twistedCentralizer θN (r j : Nd))) (μCj j)
      Measure.count (νD j))
    (νΓ : Measure (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf C₀)))
    (hνΓ : IsCompatible ((rationalNormOneSubgroup F Gd).subgroupOf C₀) μC Measure.count νΓ) :
    ∃ S : Finset (QuadraticIdeleNormClass K Lδ),
      (∀ q, q ∈ S ↔ divisionNormOneFibreClassWeight D δ ν f q ≠ 0) ∧
      ∑ j ∈ divisionFibreIndices D δ r, twistedOrbitalTerm Γ θN (r j : Nd) (νC j) (νD j) f =
        ((νΓ Set.univ).toReal : ℂ) *
          ((∑ q ∈ S, divisionNormOneFibreClassWeight D δ ν f q) / 2) := by
  classical
  have hJ := mem_divisionFibreIndices D δ r
  generalize divisionFibreIndices D δ r = J at hJ ⊢
  have hθ : Continuous θN := (divisionNormOneInvolution D).continuous
  -- fibre representatives of the classes indexed by `J`
  have hJ' : ∀ j ∈ J, ∃ q : RationalGroupPoints F Gd,
      (s).twistedNorm (coord (rationalNormOne F Gd q).val) = N₀ ∧
        IsTwistedConjugate Γ θN (r j : Nd) (rationalNormOne F Gd q) :=
    fun j hj => (hJ j).mp hj
  choose! qf hqf hconj using hJ'
  -- the class of a norm-one point of the fibre, extended by `1` off the fibre
  let cls : Nd → QuadraticIdeleNormClass K Lδ := fun x =>
    if hx : (s).twistedNorm (coord x.val) = N₀ then divisionNormOneFibreClass D δ x hx else 1
  have hcls (x : Nd) (hx : (s).twistedNorm (coord x.val) = N₀) :
      cls x = divisionNormOneFibreClass D δ x hx := dite_eq_left hx
  let c : Fin m → QuadraticIdeleNormClass K Lδ := fun j => cls (rationalNormOne F Gd (qf j))
  let wt := divisionNormOneFibreClassWeight D δ ν f
  -- each term is the volume times the weight of the class
  have hterm : ∀ j ∈ J, twistedOrbitalTerm Γ θN (r j : Nd) (νC j) (νD j) f =
      ((νΓ Set.univ).toReal : ℂ) * wt (c j) := by
    intro j hj
    have hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ _ (hqf j hj)
    obtain ⟨-, h⟩ := twistedOrbitalTerm_eq_of_twistedCentralizer_eq Γ θN hθ (hconj j hj) hC μG
      (μCj j) (hνC j) (hνD j) μC hν hνΓ
    rw [h f]
    congr 1
    change _ = divisionNormOneFibreClassWeight D δ ν f (cls _)
    rw [hcls _ (hqf j hj), divisionNormOneFibreClassWeight_class D δ μG μC ν hν f hdiv hG]
    rfl
  -- the classes indexed by `J` are distinct
  have hinj : Set.InjOn c J := by
    intro i hi j hj hij
    change cls _ = cls _ at hij
    rw [hcls _ (hqf i hi), hcls _ (hqf j hj),
      ← isTwistedConjugate_rationalNormOne_iff_fibreClass_eq D δ hdiv hG] at hij
    exact hdist i j (((hconj i hi).trans hij).trans (hconj j hj).symm)
  -- they are principal
  have hprin : ∀ j ∈ J, HasPrincipalNormClassRepresentative K Lδ (c j) := by
    intro j hj
    obtain ⟨k, hk⟩ :=
      exists_divisionNormOneFibreClass_rationalNormOne_eq_principal D δ (qf j) (hqf j hj)
    refine ⟨k, ?_⟩
    change _ = cls _
    rw [hcls _ (hqf j hj), hk]
  -- every principal class of nonzero weight is indexed by `J`
  have hcover : ∀ q, HasPrincipalNormClassRepresentative K Lδ q → wt q ≠ 0 →
      q ∈ J.image c := by
    rintro q ⟨k, rfl⟩ hq
    obtain ⟨q₀, hq₀, hcl⟩ := exists_rationalNormOne_fibreClass_eq_principal D δ k
    rw [← hcl] at hq ⊢
    have hO : divisionNormOneFibreOrbitalIntegral D δ ν f (rationalNormOne F Gd q₀) hq₀ ≠ 0 := by
      rwa [← divisionNormOneFibreClassWeight_class D δ μG μC ν hν f hdiv hG]
    obtain ⟨y, hy⟩ := exists_ne_zero_of_twistedOrbitalIntegral_ne_zero θN _ _ f hO
    obtain ⟨i, hi⟩ := hcov ⟨rationalNormOne F Gd q₀, q₀, rfl⟩ ⟨y, hy⟩
    have hiJ : i ∈ J := (hJ i).mpr ⟨q₀, hq₀, hi⟩
    refine Finset.mem_image.mpr ⟨i, hiJ, ?_⟩
    change cls _ = _
    rw [hcls _ (hqf i hiJ)]
    exact (isTwistedConjugate_rationalNormOne_iff_fibreClass_eq D δ hdiv hG _ _ _ _).mp
      ((hconj i hiJ).symm.trans hi)
  have hfinite : {q | HasPrincipalNormClassRepresentative K Lδ q ∧ wt q ≠ 0}.Finite :=
    (J.image c).finite_toSet.subset fun q hq => hcover q hq.1 hq.2
  obtain ⟨S, hS, hhalf⟩ := exists_sum_principal_divisionNormOneFibreClassWeight_eq_half D δ μG μC
    ν hν f hdiv hG w hw hsign hfinite
  refine ⟨S, hS, ?_⟩
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_image hinj]
  congr 1
  refine Eq.trans ?_ hhalf
  symm
  apply Finset.sum_subset
  · intro q hq
    rw [Finset.mem_filter] at hq
    exact hcover q hq.2 ((hS q).mp hq.1)
  · intro q hqT hqP
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hqT
    by_contra hne
    exact hqP (Finset.mem_filter.mpr ⟨(hS _).mpr hne, hprin j hj⟩)

end Fibre

end Langlands.Shimura.HarrisClozel
