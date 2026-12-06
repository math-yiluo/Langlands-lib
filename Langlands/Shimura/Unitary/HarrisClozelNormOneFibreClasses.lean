import Langlands.Shimura.Unitary.HarrisClozelFibreConjugation

/-! # Quadratic idèle norm classes of the norm-one regular norm fibre -/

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

section CentralProduct

variable {G N Z : Type*} [Group G] [Group N] [CommGroup Z]
  (d : Z × N ≃* G) (θ : G →* G) (θN : N →* N)
  (hθ : ∀ (a : Z) (n : N), θ (d (a, n)) = d (a⁻¹, θN n))

include hθ in
/-- In a central product whose twist inverts a central factor without elements of order
two, a twisted conjugator between two points of the other factor lies in that factor. -/
theorem exists_twistedConj_eq_of_centralProduct (hZ : ∀ a : Z, a⁻¹ * a⁻¹ = 1 → a = 1)
    (x y : N) (g : G) (h : twistedConj θ g (d (1, x)) = d (1, y)) :
    ∃ m : N, d (1, m) = g ∧ twistedConj θN m x = y := by
  obtain ⟨⟨a, m⟩, rfl⟩ := d.surjective g
  have hc : twistedConj θ (d (a, m)) (d (1, x)) = d (a⁻¹ * a⁻¹, twistedConj θN m x) := by
    calc
      _ = d ((a, m)⁻¹ * (1, x) * (a⁻¹, θN m)) := by
        simp only [twistedConj_apply, _root_.map_mul, _root_.map_inv, hθ]
      _ = _ := by
        change d (a⁻¹ * 1 * a⁻¹, m⁻¹ * x * θN m) = _
        simp only [mul_one, twistedConj_apply]
  rw [hc] at h
  have hp := Prod.mk.inj (d.injective h)
  obtain rfl := hZ a hp.1
  exact ⟨m, rfl, hp.2⟩

end CentralProduct

section Division

open Langlands.ClassFieldTheory.Global Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "A₀" => intrinsicSubgroup F (canonicalTorus F Gd)
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

private theorem eq_one_of_logCoordinates {Z : Type*} [CommGroup Z] {I : Type*}
    (l : Z ≃* Multiplicative (I → ℝ)) (a : Z) (ha : a⁻¹ * a⁻¹ = 1) : a = 1 := by
  have h2 : a * a = 1 := by
    simpa only [mul_inv_rev, inv_inv, inv_one] using congrArg Inv.inv ha
  have hlog : l a * l a = 1 := by rw [← _root_.map_mul, h2, _root_.map_one]
  have hzero : (2 : ℝ) • Multiplicative.toAdd (l a) = 0 := by
    rw [two_smul]
    exact congrArg Multiplicative.toAdd hlog
  apply l.injective
  rw [_root_.map_one]
  exact (smul_eq_zero.mp hzero).resolve_left (by norm_num)

omit [IsTotallyComplex F] in
private theorem positiveCentre_eq_one' (a : A₀) (ha : a⁻¹ * a⁻¹ = 1) : a = 1 := by
  have hT : IsSplitTorus (canonicalTorus F Gd).toGrp :=
    (isSplitComponent_canonicalComponent F Gd).1.1.1
  let : Fintype hT.choose := @Fintype.ofFinite _ hT.choose_spec.1
  exact eq_one_of_logCoordinates
    (positiveLogCoordinateEquiv F _ hT.choose (Classical.choice hT.choose_spec.2)).toMulEquiv a ha

omit [IsTotallyComplex F] in
private theorem normOne_eq_decomposition' (hG : IsConnectedReductive Gd) (m : Nd) :
    m.val = intrinsicNormOneDecomposition F Gd hG (1, m) := by
  rw [intrinsicNormOneDecomposition_apply, _root_.map_one, one_mul]

/-- A twisted conjugator in the adelic division group between two norm-one points may be
replaced by a norm-one one: it lies in the norm-one subgroup, because the involution
inverts the positive centre, which has no elements of order two. -/
theorem exists_normOne_twistedConj_eq (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (x y : Nd) (g : AG) (h : twistedConj θ g x.val = y.val) :
    ∃ m : Nd, m.val = g ∧ twistedConj θN m x = y := by
  rw [normOne_eq_decomposition' hG x, normOne_eq_decomposition' hG y] at h
  obtain ⟨m, hm, hmx⟩ := exists_twistedConj_eq_of_centralProduct
    (intrinsicNormOneDecomposition F Gd hG).toMulEquiv θ θN
    (fun a m => divisionAdelicInvolution_intrinsicNormOneDecomposition D hdiv hG (a, m))
    positiveCentre_eq_one' x y g h
  exact ⟨m, (normOne_eq_decomposition' hG m).trans hm, hmx⟩

end Division

section Classes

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
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "N₀" => (s).twistedNorm (baseChangeUnit (Adeles E) δ)
local notation "fib" => regularNormBaseChangeFibreEquiv D.toSecondKindInvolution δ (Adeles E)

private local instance : Field Lδ := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E Lδ := regularNormCentralizer_finite σ δ
private local instance : Algebra.IsQuadraticExtension K Lδ :=
  regularNorm_isQuadraticExtension σ δ
private local instance : FiniteDimensional K Lδ :=
  .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
private local instance : NumberField Lδ := NumberField.of_module_finite E _
private local instance : NumberField K := NumberField.of_module_finite E _

omit [Algebra.IsCentral F A] in
private theorem coord_adelicTwistedConj (g x : AG) :
    coord (twistedConj θ g x) = twistedConj (s).inverseUnits (coord g) (coord x) := by
  have ht : coord (θ g) = (s).inverseUnits (coord g) :=
    divisionAdelicTensorUnitsEquiv_involution D g
  rw [twistedConj_apply, twistedConj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv, ht]

omit [Algebra.IsCentral F A] in
private theorem coord_normOneTwistedConj (g x : Nd) :
    coord (twistedConj θN g x).val =
      twistedConj (s).inverseUnits (coord g.val) (coord x.val) := by
  have ht : coord (θN g).val = (s).inverseUnits (coord g.val) :=
    divisionAdelicTensorUnitsEquiv_involution D g.val
  rw [twistedConj_apply, twistedConj_apply, Subgroup.coe_mul, Subgroup.coe_mul,
    Subgroup.coe_inv, _root_.map_mul, _root_.map_mul, _root_.map_inv, ht]

omit [Algebra.IsCentral F A] in
/-- Two norm-one points are twisted conjugate in the norm-one group exactly when their
real-base tensor coordinates are twisted conjugate in the full adelic unit group. -/
theorem exists_normOne_twistedConj_iff (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (x y : Nd) :
    (∃ g : Nd, twistedConj θN g x = y) ↔
      IsTwistedConjugate ⊤ (s).inverseUnits (coord x.val) (coord y.val) := by
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨coord g.val, Subgroup.mem_top _, (coord_normOneTwistedConj D g x).symm⟩
  · rintro ⟨h, -, hh⟩
    obtain ⟨m, -, hm⟩ := exists_normOne_twistedConj_eq D hdiv hG x y ((coord).symm h) (by
      apply (coord).injective
      rw [coord_adelicTwistedConj, MulEquiv.apply_symm_apply, twistedConj_apply]
      exact hh)
    exact ⟨m, hm⟩

/-- The fixed-field parameter of a norm-one point of the regular twisted norm fibre of
`δ`. -/
def divisionNormOneFibreParameter (x : Nd) (hx : (s).twistedNorm (coord x.val) = N₀) :
    (K ⊗[E] Adeles E)ˣ :=
  (fib).symm ⟨coord x.val, hx⟩

theorem divisionNormOneFibreParameter_spec (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = N₀) :
    regularNormBaseChangeFixedUnitsVal σ δ (Adeles E) (divisionNormOneFibreParameter D δ x hx) *
      baseChangeUnit (Adeles E) δ = coord x.val := by
  rw [← regularNormBaseChangeFibreEquiv_apply, divisionNormOneFibreParameter,
    Equiv.apply_symm_apply]

/-- The quadratic idèle norm class of a norm-one point of the regular twisted norm fibre
of `δ`. -/
def divisionNormOneFibreClass (x : Nd) (hx : (s).twistedNorm (coord x.val) = N₀) :
    QuadraticIdeleNormClass K Lδ :=
  QuotientGroup.mk (regularNormFixedIdeles σ δ (divisionNormOneFibreParameter D δ x hx))

/-- Two norm-one points of the regular twisted norm fibre have the same quadratic idèle
norm class exactly when they are twisted conjugate in the norm-one group. -/
theorem divisionNormOneFibreClass_eq_iff (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (x y : Nd) (hx : (s).twistedNorm (coord x.val) = N₀)
    (hy : (s).twistedNorm (coord y.val) = N₀) :
    divisionNormOneFibreClass D δ x hx = divisionNormOneFibreClass D δ y hy ↔
      ∃ g : Nd, twistedConj θN g x = y := by
  have h := isTwistedConjugate_regularNormAdelicFibre_iff σ δ
    (divisionNormOneFibreParameter D δ x hx) (divisionNormOneFibreParameter D δ y hy)
  rw [divisionNormOneFibreParameter_spec, divisionNormOneFibreParameter_spec] at h
  rw [exists_normOne_twistedConj_iff D hdiv hG, divisionNormOneFibreClass,
    divisionNormOneFibreClass, QuotientGroup.eq_iff_div_mem]
  exact h.symm

/-- Real sign translation multiplies the quadratic idèle norm class by the class of the
idèle equal to `-1` at the chosen real place. -/
theorem divisionNormOneFibreClass_signUnit_mul (w : NumberField.InfinitePlace K) (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = N₀) :
    divisionNormOneFibreClass D δ (divisionRegularNormSignUnit D δ w * x)
        (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
      QuotientGroup.mk (IdeleGroup.infinitePlaceIdele w (-1)) *
        divisionNormOneFibreClass D δ x hx := by
  have hp : divisionNormOneFibreParameter D δ (divisionRegularNormSignUnit D δ w * x)
      (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
      regularNormSignParameter σ δ w * divisionNormOneFibreParameter D δ x hx := by
    rw [divisionNormOneFibreParameter, Equiv.symm_apply_eq]
    apply Subtype.ext
    change coord (divisionRegularNormSignUnit D δ w * x : Nd).val = (fib _).val
    rw [regularNormBaseChangeFibreEquiv_apply, _root_.map_mul, mul_assoc,
      divisionNormOneFibreParameter_spec, Subgroup.coe_mul, _root_.map_mul,
      divisionRegularNormSignUnit_tensor]
  rw [divisionNormOneFibreClass, divisionNormOneFibreClass, hp, _root_.map_mul,
    regularNormSignParameter, MulEquiv.apply_symm_apply]
  rfl

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
private theorem signClass_mul_self (w : NumberField.InfinitePlace K) :
    (QuotientGroup.mk (IdeleGroup.infinitePlaceIdele w (-1)) : QuadraticIdeleNormClass K Lδ) *
      QuotientGroup.mk (IdeleGroup.infinitePlaceIdele w (-1)) = 1 := by
  rw [← QuotientGroup.mk_mul, ← _root_.map_mul, neg_mul_neg, one_mul, _root_.map_one,
    QuotientGroup.mk_one]

omit [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)] in
private theorem signClass_flip (w : NumberField.InfinitePlace K)
    (q : QuadraticIdeleNormClass K Lδ) :
    (QuotientGroup.mk (IdeleGroup.infinitePlaceIdele w (-1)) : QuadraticIdeleNormClass K Lδ) *
      ((QuotientGroup.mk (IdeleGroup.infinitePlaceIdele w (-1)) :
        QuadraticIdeleNormClass K Lδ) * q) = q :=
  ((mul_assoc _ _ q).symm.trans (congrArg (· * q) (signClass_mul_self D δ w))).trans (one_mul q)

/-- The twisted orbital integral at a norm-one point of the regular twisted norm fibre of
`δ`, for the quotient measure carried from the common fibre centralizer. -/
def divisionNormOneFibreOrbitalIntegral
    (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ))) (f : Nd → ℂ) (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = N₀) : ℂ :=
  twistedOrbitalIntegral θN x
    (transportOrbitQuotientMeasure (divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx)
      ν) f

variable (μG : Measure (normOneSubgroup F (divisionGroup (E := F) (A := A))))
  [μG.IsMulLeftInvariant]
  (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure] [μC.Regular]
  [μC.IsMulRightInvariant]
  (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
  (hν : IsCompatible (divisionNormOneFibreCentralizer D δ) μG μC ν)
  (f : normOneSubgroup F (divisionGroup (E := F) (A := A)) → ℂ)

include μC hν in
/-- Twisted conjugation inside the regular twisted norm fibre preserves the fibre orbital
integrals. -/
theorem divisionNormOneFibreOrbitalIntegral_twistedConj (y g : Nd)
    (hy : (s).twistedNorm (coord y.val) = N₀)
    (hg : (s).twistedNorm (coord (twistedConj θN g y).val) = N₀) :
    divisionNormOneFibreOrbitalIntegral D δ ν f (twistedConj θN g y) hg =
      divisionNormOneFibreOrbitalIntegral D δ ν f y hy := by
  have hC := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ y hy
  have := transportOrbitSubgroupMeasure_isHaarMeasure hC μC
  have := transportOrbitSubgroupMeasure_regular hC μC
  have := transportOrbitSubgroupMeasure_isMulRightInvariant hC μC
  have h := divisionNormOne_twistedOrbitalIntegral_twistedConj_eq D δ y g hy hg μG
    (transportOrbitSubgroupMeasure hC μC) (transportOrbitQuotientMeasure hC ν)
    (isCompatible_transportOrbitMeasures hC μG μC ν hν) f
  rw [transportOrbitQuotientMeasure_trans] at h
  exact h

include μC hν in
/-- Points of the regular twisted norm fibre with the same quadratic idèle norm class have
the same fibre orbital integrals. -/
theorem divisionNormOneFibreOrbitalIntegral_eq_of_class_eq (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (x y : Nd) (hx : (s).twistedNorm (coord x.val) = N₀)
    (hy : (s).twistedNorm (coord y.val) = N₀)
    (h : divisionNormOneFibreClass D δ y hy = divisionNormOneFibreClass D δ x hx) :
    divisionNormOneFibreOrbitalIntegral D δ ν f y hy =
      divisionNormOneFibreOrbitalIntegral D δ ν f x hx := by
  obtain ⟨g, rfl⟩ := (divisionNormOneFibreClass_eq_iff D δ hdiv hG y x hy hx).mp h
  exact (divisionNormOneFibreOrbitalIntegral_twistedConj D δ μG μC ν hν f y g hy hx).symm

open Classical in
/-- The orbital weight of a quadratic idèle norm class: the fibre orbital integral at a
chosen norm-one point of that class, and zero if the class contains no such point. -/
def divisionNormOneFibreClassWeight (q : QuadraticIdeleNormClass K Lδ) : ℂ :=
  if h : ∃ x : Nd, ∃ hx : (s).twistedNorm (coord x.val) = N₀,
      divisionNormOneFibreClass D δ x hx = q then
    divisionNormOneFibreOrbitalIntegral D δ ν f h.choose h.choose_spec.choose
  else 0

/-- A class containing no norm-one point of the fibre has weight zero. -/
theorem divisionNormOneFibreClassWeight_eq_zero (q : QuadraticIdeleNormClass K Lδ)
    (hq : ¬ ∃ x : Nd, ∃ hx : (s).twistedNorm (coord x.val) = N₀,
      divisionNormOneFibreClass D δ x hx = q) :
    divisionNormOneFibreClassWeight D δ ν f q = 0 :=
  dite_eq_right hq

include μC hν in
/-- The weight of the class of a fibre point is the fibre orbital integral at that point. -/
theorem divisionNormOneFibreClassWeight_class (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (x : Nd) (hx : (s).twistedNorm (coord x.val) = N₀) :
    divisionNormOneFibreClassWeight D δ ν f (divisionNormOneFibreClass D δ x hx) =
      divisionNormOneFibreOrbitalIntegral D δ ν f x hx := by
  have hex : ∃ y : Nd, ∃ hy : (s).twistedNorm (coord y.val) = N₀,
      divisionNormOneFibreClass D δ y hy = divisionNormOneFibreClass D δ x hx := ⟨x, hx, rfl⟩
  rw [divisionNormOneFibreClassWeight, dite_eq_left hex]
  exact divisionNormOneFibreOrbitalIntegral_eq_of_class_eq D δ μG μC ν hν f hdiv hG x _ hx _
    hex.choose_spec.choose_spec

include μC hν in
/-- If real sign translation preserves the fibre orbital integrals, the class weights are
invariant under multiplication by the class of the idèle equal to `-1` at that place. -/
theorem divisionNormOneFibreClassWeight_sign_mul (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (w : NumberField.InfinitePlace K)
    (hsign : ∀ (x : Nd) (hx : (s).twistedNorm (coord x.val) = N₀),
      divisionNormOneFibreOrbitalIntegral D δ ν f (divisionRegularNormSignUnit D δ w * x)
          (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
        divisionNormOneFibreOrbitalIntegral D δ ν f x hx)
    (q : QuadraticIdeleNormClass K Lδ) :
    divisionNormOneFibreClassWeight D δ ν f
        (QuotientGroup.mk (IdeleGroup.infinitePlaceIdele w (-1)) * q) =
      divisionNormOneFibreClassWeight D δ ν f q := by
  by_cases hq : ∃ x : Nd, ∃ hx : (s).twistedNorm (coord x.val) = N₀,
      divisionNormOneFibreClass D δ x hx = q
  · obtain ⟨x, hx, rfl⟩ := hq
    rw [← divisionNormOneFibreClass_signUnit_mul D δ w x hx,
      divisionNormOneFibreClassWeight_class D δ μG μC ν hν f hdiv hG,
      divisionNormOneFibreClassWeight_class D δ μG μC ν hν f hdiv hG, hsign]
  · have hq' : ¬ ∃ x : Nd, ∃ hx : (s).twistedNorm (coord x.val) = N₀,
        divisionNormOneFibreClass D δ x hx =
          QuotientGroup.mk (IdeleGroup.infinitePlaceIdele w (-1)) * q := by
      rintro ⟨x, hx, hxq⟩
      apply hq
      refine ⟨_, divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx, ?_⟩
      rw [divisionNormOneFibreClass_signUnit_mul D δ w x hx, hxq]
      exact signClass_flip D δ w q
    rw [divisionNormOneFibreClassWeight_eq_zero D δ ν f _ hq,
      divisionNormOneFibreClassWeight_eq_zero D δ ν f _ hq']

include μC hν in
/-- At a real place of the fixed field, sign-invariant fibre orbital integrals with finitely
many nonzero principal class weights have finitely many nonzero class weights, and the
principal classes carry half their total weight. -/
theorem exists_sum_principal_divisionNormOneFibreClassWeight_eq_half (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (w : NumberField.InfinitePlace K) (hw : w.IsReal)
    (hsign : ∀ (x : Nd) (hx : (s).twistedNorm (coord x.val) = N₀),
      divisionNormOneFibreOrbitalIntegral D δ ν f (divisionRegularNormSignUnit D δ w * x)
          (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
        divisionNormOneFibreOrbitalIntegral D δ ν f x hx)
    (hfinite : {q | HasPrincipalNormClassRepresentative K Lδ q ∧
      divisionNormOneFibreClassWeight D δ ν f q ≠ 0}.Finite) :
    ∃ S : Finset (QuadraticIdeleNormClass K Lδ),
      (∀ q, q ∈ S ↔ divisionNormOneFibreClassWeight D δ ν f q ≠ 0) ∧
      letI : DecidablePred (HasPrincipalNormClassRepresentative K Lδ) := Classical.decPred _
      (∑ q ∈ S.filter (HasPrincipalNormClassRepresentative K Lδ),
          divisionNormOneFibreClassWeight D δ ν f q) =
        (∑ q ∈ S, divisionNormOneFibreClassWeight D δ ν f q) / 2 := by
  let : Algebra F Lδ := inferInstanceAs
    (Algebra F (Subalgebra.centralizer F {(D.involution.twistedNorm δ).val}))
  let : IsTotallyComplex Lδ := isTotallyComplex_of_algebra F Lδ
  have hv : (chosenInfinitePlaceAbove
      (L := Lδ) w).IsRamified K := by
    rw [NumberField.InfinitePlace.isRamified_iff, chosenInfinitePlaceAbove_comap]
    exact ⟨IsTotallyComplex.isComplex _, hw⟩
  exact exists_sum_principalNormClass_eq_half K Lδ w hv _ hfinite
    (divisionNormOneFibreClassWeight_sign_mul D δ μG μC ν hν f hdiv hG w hsign)

end Classes

end Langlands.Shimura.HarrisClozel
