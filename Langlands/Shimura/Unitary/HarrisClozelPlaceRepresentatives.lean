import Langlands.Shimura.Unitary.HarrisClozelRealPlaceCharts
import Langlands.Shimura.Unitary.HarrisClozelRegularFibreRepresentatives
import Langlands.Shimura.Unitary.HarrisClozelPlaceSquareClasses

/-! # Representatives of the classes on a regular twisted norm fibre at the places of `ℚ`

For the Harris division datum `D` and a unit `δ` of `A` with regular twisted norm `a`, the
twisted classes of the local fibre `placeTwistedFibre D a v` and (for unitary `a`) the conjugacy
classes of `placeUnitaryStableSet D a v` have finite systems of representatives at every place `v`
of `ℚ`. At a prime `q` the group `G_ℚ(ℚ_q)` is the product of the groups `(E_u ⊗_E A)ˣ` over the
places `u` of `E` above `q`; at the infinite place it is the product over the real places `τ` of
`E` of `GL_n(ℂ)`, each factor identified with `(ℝ ⊗_{E,τ} A)ˣ` by the archimedean chart at `τ`.
On each factor the classes are finite because the squares have finite index in the units of
`K ⊗_E E_u` and of `K ⊗_{E,τ} ℝ`, for the fixed field `K` of the centralizer of `a`. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.Shimura.KottwitzLocal
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel

section Generic

variable {G G₂ : Type*} [Group G] [Group G₂]

/-- An isomorphism of groups that carries a subgroup `K` exactly onto a subgroup `K₂`, restricted
to these subgroups. -/
def subgroupMulEquivOfMem (e : G ≃* G₂) {K : Subgroup G} {K₂ : Subgroup G₂}
    (h : ∀ x, x ∈ K ↔ e x ∈ K₂) : K ≃* K₂ where
  toFun u := ⟨e (u : G), (h u).1 u.2⟩
  invFun u := ⟨e.symm (u : G₂),
    (h (e.symm (u : G₂))).2 (by rw [MulEquiv.apply_symm_apply]; exact u.2)⟩
  left_inv u := Subtype.ext (e.symm_apply_apply (u : G))
  right_inv u := Subtype.ext (e.apply_symm_apply (u : G₂))
  map_mul' u v := Subtype.ext (map_mul e (u : G) (v : G))

theorem subgroupMulEquivOfMem_apply (e : G ≃* G₂) {K : Subgroup G} {K₂ : Subgroup G₂}
    (h : ∀ x, x ∈ K ↔ e x ∈ K₂) (u : K) :
    ((subgroupMulEquivOfMem e h u : K₂) : G₂) = e u :=
  rfl

variable {H : Type*} [Group H] {m : ℕ} {Gi : Fin m → Type*} [∀ i, Group (Gi i)]
  {Hi : Fin m → Type*} [∀ i, Group (Hi i)]

/-- **Representatives on a product fibre.** If an isomorphism `e : G ≃ Π_i G_i` carries the
twist `θ` to the product of twists `θ_i` and the point `p` to `(P_i)`, and the twisted classes of
every factor fibre `{y | y θ_i(y) = P_i}` have a system of representatives, so do the twisted
classes of the fibre `{y | y θ(y) = p}`. -/
theorem nonempty_fibreRepresentatives_of_pi (e : G ≃* ∀ i, Gi i) {θ : G →* G}
    {θi : ∀ i, Gi i →* Gi i} (he : ∀ x, e (θ x) = piTwist θi (e x)) {p : G} {P : ∀ i, Gi i}
    (hp : e p = P)
    (h : ∀ i, Nonempty (ConjugacyRepresentatives (θi i) (twistedNormFibre (θi i) (P i)))) :
    Nonempty (ConjugacyRepresentatives θ (twistedNormFibre θ p)) :=
  ⟨mapFibreRepresentatives e.symm
    (fun x => e.injective (by rw [he, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]))
    (by rw [← hp, MulEquiv.symm_apply_apply])
    (piFibreRepresentatives θi P fun i => (h i).some)⟩

/-- **Representatives on a product stable set.** If isomorphisms `eG : G ≃ Π_i G_i` and
`eH : H ≃ Π_i H_i` intertwine `j : H → G` with the product of the `j_i : H_i → G_i` and carry
`p` to `(P_i)`, and the conjugacy classes of the points of every `H_i` whose image is conjugate
to `P_i` have a system of representatives, so do the conjugacy classes of the points of `H`
whose image is conjugate to `p`. -/
theorem nonempty_stableRepresentatives_of_pi (eG : G ≃* ∀ i, Gi i) (eH : H ≃* ∀ i, Hi i)
    {j : H →* G} {ji : ∀ i, Hi i →* Gi i} (hje : ∀ u, eG (j u) = piMapHom ji (eH u))
    {p : G} {P : ∀ i, Gi i} (hp : eG p = P)
    (h : ∀ i, Nonempty (ConjugacyRepresentatives (MonoidHom.id (Hi i))
      (conjugateStableSet (ji i) (P i)))) :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id H) (conjugateStableSet j p)) :=
  ⟨mapStableRepresentatives eG.symm eH.symm
    (fun u => eG.injective (by rw [hje, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]))
    (by rw [← hp, MulEquiv.symm_apply_apply])
    (piStableRepresentatives ji P fun i => (h i).some)⟩

end Generic

section Places

open Langlands.Global.AdelicFunctoriality
open scoped PlaceFactor

variable {E F A : Type} [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A] [FiniteDimensional F A]
  [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "GQ" => divisionRationalGroup D
local notation "G₀" => D.rationalUnitaryGroupScheme

/-- **One place of `E` above a prime.** For `δ` with regular twisted norm `a` and a finite place
`u` of `E`, the twisted classes of the fibre `{y | y σ_u(y)⁻¹ = 1 ⊗ a}` in `(E_u ⊗_E A)ˣ` have a
system of representatives. -/
theorem nonempty_placeFactorFibreRepresentatives (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (u : FinitePlace E) :
    Nonempty (ConjugacyRepresentatives (placeFactorTwist D u)
      (twistedNormFibre (placeFactorTwist D u) (placeFactorPoint u (D.involution.twistedNorm δ)))) := by
  let _ : Field (D.involution.normCentralizer δ) :=
    regularNormCentralizerField D.toSecondKindInvolution δ hreg.out
  have _ : FiniteDimensional E (D.involution.normCentralizer δ) :=
    regularNormCentralizer_finite D.toSecondKindInvolution δ
  have _ : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
    NumberField.of_module_finite E _
  have _ := finite_quotient_sq_tensor_adicCompletion
    (K := regularNormFixedField D.toSecondKindInvolution δ) u
  have h := nonempty_fibreRepresentatives_baseChange D.toSecondKindInvolution δ (u.adicCompletion E)
  rw [AlgebraInvolution.twistedNorm_baseChange] at h
  exact h

/-- **One place of `E` above a prime, unitary side.** For `δ` with regular unitary twisted norm
`a` and a finite place `u` of `E`, the conjugacy classes of the points of the unitary group
`U_u` conjugate to `1 ⊗ a` in `(E_u ⊗_E A)ˣ` have a system of representatives. -/
theorem nonempty_placeFactorStableRepresentatives (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) (u : FinitePlace E) :
    Nonempty (ConjugacyRepresentatives
      (MonoidHom.id (D.involution.baseChange (u.adicCompletion E)).unitary)
      (conjugateStableSet (D.involution.baseChange (u.adicCompletion E)).unitary.subtype
        (placeFactorPoint u (D.involution.twistedNorm δ)))) := by
  let _ : Field (D.involution.normCentralizer δ) :=
    regularNormCentralizerField D.toSecondKindInvolution δ hreg.out
  have _ : FiniteDimensional E (D.involution.normCentralizer δ) :=
    regularNormCentralizer_finite D.toSecondKindInvolution δ
  have _ : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
    NumberField.of_module_finite E _
  have _ := finite_quotient_sq_tensor_adicCompletion
    (K := regularNormFixedField D.toSecondKindInvolution δ) u
  have h := nonempty_stableRepresentatives_baseChange D.toSecondKindInvolution δ
    (u.adicCompletion E) ha
  rw [AlgebraInvolution.twistedNorm_baseChange] at h
  exact h

variable [FiniteDimensional E A]

/-- **Twisted classes at a prime.** For `δ` with regular twisted norm `a` and a prime `q`, the
twisted classes of the local fibre `placeTwistedFibre D a q` have a system of
representatives. -/
theorem nonempty_placeFibreRepresentatives_finite (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (q : FinitePlace ℚ) :
    Nonempty (ConjugacyRepresentatives (divisionRationalLocalTwist D (.inr q))
      (placeTwistedFibre D (D.involution.twistedNorm δ) (.inr q))) := by
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin (FinitePlacesAbove E q)
  exact nonempty_fibreRepresentatives_of_pi (placeFactorsFinEquiv D q σ.symm).toMulEquiv
    (placeFactorsFinEquiv_twist D q σ.symm) (placeFactorsFinEquiv_point D q σ.symm _)
    fun i => nonempty_placeFactorFibreRepresentatives D δ (σ.symm i).1

/-- **Unitary classes at a prime.** For `δ` with regular unitary twisted norm `a` and a prime
`q`, the conjugacy classes of `placeUnitaryStableSet D a q` have a system of
representatives. -/
theorem nonempty_placeStableRepresentatives_finite (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) (q : FinitePlace ℚ) :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ (.inr q)))
      (placeUnitaryStableSet D (D.involution.twistedNorm δ) (.inr q))) := by
  obtain ⟨m, ⟨σ⟩⟩ := Finite.exists_equiv_fin (FinitePlacesAbove E q)
  exact nonempty_stableRepresentatives_of_pi (placeFactorsFinEquiv D q σ.symm).toMulEquiv
    (placeFactorsUnitaryEquiv D q σ.symm).toMulEquiv
    (j := (G₀).affinePointsTarget (unitaryDivisionInclusion D) (placeCompletion ℚ (.inr q)))
    (ji := fun i => (D.involution.baseChange ((σ.symm i).1.adicCompletion E)).unitary.subtype)
    (fun w => funext fun i => (placeFactorsUnitaryEquiv_apply D q σ.symm w i).symm)
    (placeFactorsFinEquiv_point D q σ.symm _)
    fun i => nonempty_placeFactorStableRepresentatives D δ ha (σ.symm i).1

section Real

variable {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The archimedean chart `C.equiv τ : ℝ ⊗_{E,τ} A ≃ M_n(ℂ)` on units, with values in the units
`GL_n(ℂ)` of the one-factor matrix algebra `Unit → M_n(ℂ)`. -/
def realChartUnits (τ : E →+* ℝ) :
    letI : Algebra E ℝ := τ.toAlgebra
    (ℝ ⊗[E] A)ˣ ≃* ClozelRealPlace.ComplexGroup n :=
  letI : Algebra E ℝ := τ.toAlgebra
  Units.mapEquiv ((C.equiv τ).trans
    (AlgEquiv.funUnique ℝ Unit (Matrix (Fin n) (Fin n) ℂ)).symm).toMulEquiv

theorem realChartUnits_val (τ : E →+* ℝ) :
    letI : Algebra E ℝ := τ.toAlgebra
    ∀ (x : (ℝ ⊗[E] A)ˣ) (u : Unit),
      ((realChartUnits D C τ x : ClozelRealPlace.ComplexGroup n) :
        ClozelRealPlace.MatrixAlgebra n) u = C.equiv τ (x : ℝ ⊗[E] A) :=
  fun _ _ => rfl

/-- The chart carries the twist `x ↦ σ_τ(x)⁻¹` of `(ℝ ⊗_{E,τ} A)ˣ`, for the scalar extension
`σ_τ` of the involution of `D`, to the twist of the factor at `τ`. -/
theorem realChartUnits_twist (τ : E →+* ℝ) :
    letI : Algebra E ℝ := τ.toAlgebra
    ∀ x : (ℝ ⊗[E] A)ˣ,
      realChartUnits D C τ ((D.involution.baseChange ℝ).inverseUnits.toMonoidHom x) =
        (realFactorInvolution D C τ).inverseUnits.toMonoidHom (realChartUnits D C τ x) := by
  let _ : Algebra E ℝ := τ.toAlgebra
  intro x
  apply Units.ext
  funext u
  change C.equiv τ (D.involution.baseChange ℝ ((x⁻¹ : (ℝ ⊗[E] A)ˣ) : ℝ ⊗[E] A)) = _
  rw [C.compatible τ]
  rfl

/-- The chart carries the point `1 ⊗ a` of `(ℝ ⊗_{E,τ} A)ˣ` to the point `1 ⊗ a` of the factor
at `τ`. -/
theorem realChartUnits_point (a : Aˣ) (τ : E →+* ℝ) :
    letI : Algebra E ℝ := τ.toAlgebra
    realChartUnits D C τ (AlgebraInvolution.baseChangeUnit ℝ a) = realFactorPoint D C a τ := by
  let _ : Algebra E ℝ := τ.toAlgebra
  apply Units.ext
  funext u
  change C.equiv τ ((1 : ℝ) ⊗ₜ[E] (a : A)) = _
  exact (realFactorsEquiv_point D C a τ).symm

/-- The chart on the unitary groups: `realChartUnits` restricted to the unitary group of the
scalar extension of the involution of `D` to `ℝ` through `τ`, onto the unitary group of the
factor involution at `τ`. -/
def realChartUnitary (τ : E →+* ℝ) :
    letI : Algebra E ℝ := τ.toAlgebra
    (D.involution.baseChange ℝ).unitary ≃* (realFactorInvolution D C τ).unitary :=
  letI : Algebra E ℝ := τ.toAlgebra
  subgroupMulEquivOfMem (realChartUnits D C τ) fun x => by
    change x = (D.involution.baseChange ℝ).inverseUnits.toMonoidHom x ↔
      realChartUnits D C τ x =
        (realFactorInvolution D C τ).inverseUnits.toMonoidHom (realChartUnits D C τ x)
    rw [← realChartUnits_twist D C τ x]
    exact (realChartUnits D C τ).injective.eq_iff.symm

/-- **One real place of `E`.** For `δ` with regular twisted norm `a` and a real place `τ` of `E`,
the twisted classes of the fibre of `1 ⊗ a` in the factor `GL_n(ℂ)` at `τ` have a system of
representatives. -/
theorem nonempty_realFactorFibreRepresentatives (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (τ : E →+* ℝ) :
    Nonempty (ConjugacyRepresentatives (realFactorInvolution D C τ).inverseUnits.toMonoidHom
      (twistedNormFibre (realFactorInvolution D C τ).inverseUnits.toMonoidHom
        (realFactorPoint D C (D.involution.twistedNorm δ) τ))) := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Field (D.involution.normCentralizer δ) :=
    regularNormCentralizerField D.toSecondKindInvolution δ hreg.out
  have _ : FiniteDimensional E (D.involution.normCentralizer δ) :=
    regularNormCentralizer_finite D.toSecondKindInvolution δ
  have _ : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
    NumberField.of_module_finite E _
  have _ : Finite ((regularNormFixedField D.toSecondKindInvolution δ ⊗[E] ℝ)ˣ ⧸
      (powMonoidHom (α := (regularNormFixedField D.toSecondKindInvolution δ ⊗[E] ℝ)ˣ) 2).range) :=
    finite_quotient_sq_tensor_real τ
  obtain ⟨r⟩ := nonempty_fibreRepresentatives_baseChange D.toSecondKindInvolution δ ℝ
  rw [AlgebraInvolution.twistedNorm_baseChange] at r
  exact ⟨mapFibreRepresentatives (realChartUnits D C τ) (realChartUnits_twist D C τ)
    (realChartUnits_point D C _ τ) r⟩

/-- **One real place of `E`, unitary side.** For `δ` with regular unitary twisted norm `a` and a
real place `τ` of `E`, the conjugacy classes of the points of the unitary group of the factor at
`τ` that are conjugate to `1 ⊗ a` in `GL_n(ℂ)` have a system of representatives. -/
theorem nonempty_realFactorStableRepresentatives (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) (τ : E →+* ℝ) :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id (realFactorInvolution D C τ).unitary)
      (conjugateStableSet (realFactorInvolution D C τ).unitary.subtype
        (realFactorPoint D C (D.involution.twistedNorm δ) τ))) := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Field (D.involution.normCentralizer δ) :=
    regularNormCentralizerField D.toSecondKindInvolution δ hreg.out
  have _ : FiniteDimensional E (D.involution.normCentralizer δ) :=
    regularNormCentralizer_finite D.toSecondKindInvolution δ
  have _ : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
    NumberField.of_module_finite E _
  have _ : Finite ((regularNormFixedField D.toSecondKindInvolution δ ⊗[E] ℝ)ˣ ⧸
      (powMonoidHom (α := (regularNormFixedField D.toSecondKindInvolution δ ⊗[E] ℝ)ˣ) 2).range) :=
    finite_quotient_sq_tensor_real τ
  obtain ⟨r⟩ := nonempty_stableRepresentatives_baseChange D.toSecondKindInvolution δ ℝ ha
  rw [AlgebraInvolution.twistedNorm_baseChange] at r
  exact ⟨mapStableRepresentatives (realChartUnits D C τ) (realChartUnitary D C τ) (fun _ => rfl)
    (realChartUnits_point D C _ τ) r⟩

include C in
/-- **Twisted classes at the infinite place.** For `δ` with regular twisted norm `a`, the twisted
classes of the local fibre `placeTwistedFibre D a ∞` have a system of representatives. -/
theorem nonempty_placeFibreRepresentatives_real (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))] :
    Nonempty (ConjugacyRepresentatives (divisionRationalLocalTwist D (.inl Rat.infinitePlace))
      (placeTwistedFibre D (D.involution.twistedNorm δ) (.inl Rat.infinitePlace))) := by
  obtain ⟨m, ⟨s⟩⟩ := Finite.exists_equiv_fin (E →+* ℝ)
  exact nonempty_fibreRepresentatives_of_pi (realFactorsFinEquiv D C s.symm).toMulEquiv
    (realFactorsFinEquiv_twist D C s.symm) (realFactorsFinEquiv_point D C s.symm _)
    fun i => nonempty_realFactorFibreRepresentatives D C δ (s.symm i)

include C in
/-- **Unitary classes at the infinite place.** For `δ` with regular unitary twisted norm `a`, the
conjugacy classes of `placeUnitaryStableSet D a ∞` have a system of representatives. -/
theorem nonempty_placeStableRepresentatives_real (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) :
    Nonempty (ConjugacyRepresentatives
      (MonoidHom.id (PlaceGroupPoints ℚ G₀ (.inl Rat.infinitePlace)))
      (placeUnitaryStableSet D (D.involution.twistedNorm δ) (.inl Rat.infinitePlace))) := by
  obtain ⟨m, ⟨s⟩⟩ := Finite.exists_equiv_fin (E →+* ℝ)
  exact nonempty_stableRepresentatives_of_pi (realFactorsFinEquiv D C s.symm).toMulEquiv
    (realFactorsUnitaryEquiv D C s.symm).toMulEquiv
    (j := (G₀).affinePointsTarget (unitaryDivisionInclusion D)
      (placeCompletion ℚ (.inl Rat.infinitePlace)))
    (ji := fun i => (realFactorInvolution D C (s.symm i)).unitary.subtype)
    (fun w => funext fun i => (realFactorsUnitaryEquiv_apply D C s.symm w i).symm)
    (realFactorsFinEquiv_point D C s.symm _)
    fun i => nonempty_realFactorStableRepresentatives D C δ ha (s.symm i)

include C in
/-- **Twisted classes at every place.** For `δ` with regular twisted norm `a` and every place `v`
of `ℚ`, the twisted classes of the local fibre `placeTwistedFibre D a v` have a system of
representatives. The archimedean charts `C` are used in the proof only. -/
theorem nonempty_placeFibreRepresentatives (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))] (v : Place ℚ) :
    Nonempty (ConjugacyRepresentatives (divisionRationalLocalTwist D v)
      (placeTwistedFibre D (D.involution.twistedNorm δ) v)) := by
  rcases v with w | q
  · obtain rfl : w = Rat.infinitePlace := Subsingleton.elim _ _
    exact nonempty_placeFibreRepresentatives_real D C δ
  · exact nonempty_placeFibreRepresentatives_finite D δ q

include C in
/-- **Unitary classes at every place.** For `δ` with regular unitary twisted norm `a` and every
place `v` of `ℚ`, the conjugacy classes of `placeUnitaryStableSet D a v` have a system of
representatives. The archimedean charts `C` are used in the proof only. -/
theorem nonempty_placeStableRepresentatives (δ : Aˣ)
    [hreg : Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
    (ha : D.involution.twistedNorm δ ∈ D.involution.unitary) (v : Place ℚ) :
    Nonempty (ConjugacyRepresentatives (MonoidHom.id (PlaceGroupPoints ℚ G₀ v))
      (placeUnitaryStableSet D (D.involution.twistedNorm δ) v)) := by
  rcases v with w | q
  · obtain rfl : w = Rat.infinitePlace := Subsingleton.elim _ _
    exact nonempty_placeStableRepresentatives_real D C δ ha
  · exact nonempty_placeStableRepresentatives_finite D δ ha q

end Real

end Places

end Langlands.Shimura.HarrisClozel
