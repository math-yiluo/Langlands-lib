import Langlands.Shimura.Unitary.PadicUnitaryUnramifiedCoset
import Langlands.Shimura.Unitary.UnitaryUnramifiedBaseChange

/-!
# The `p`-adic unitary coset condition in unramified charts

The involution `padicMatrixInvolution σ φ` of `M = ∏_{w | p} M_n(K_w)` agrees with
`transportedInvolution σ φ`, the same involution transported along `chartEquiv φ`. In an
unramified chart `c` the latter is `x ↦ (conj_w (x_{w̄})ᵗʳᵉᵛ)_w`, which preserves
`∏_w M_n(O_w)`. Hence the stability hypothesis of the unitary integral coset condition of
`PadicUnitaryUnramifiedCoset` holds in the charts of `c`: at a rational prime `p` unramified in
`K`, for `γ` in the unitary group that is integral regular at every place above `p`, every
unitary `x` with `x⁻¹ γ x` an integral unit is `c' k` with `c'` commuting with `γ` and `k` a
unitary integral unit (one inclusion, not an equality of sets). Transporting along the charts of
`c` gives the same statement on the local unitary group `G₀(ℚ_p)` of a central simple unitary
datum, with `unitaryLevel c` in place of the integral units
(`isTwistedCosetCondition_unitaryLevel`). See `PadicUnitaryChartCoset.md`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct

namespace Langlands.TraceFormula

/-- The coset condition transports along a group isomorphism: if `e : G ≃* H` carries the
subgroup `S` onto `T` and the coset condition holds in `H` for `e γ` and `T`, it holds in `G`
for `γ` and `S`. -/
theorem isTwistedCosetCondition_of_mulEquiv {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (γ : G) (S : Subgroup G) (T : Subgroup H) (hST : ∀ x, e x ∈ T ↔ x ∈ S)
    (h : IsTwistedCosetCondition (MonoidHom.id H) (e γ) (T : Set H)) :
    IsTwistedCosetCondition (MonoidHom.id G) γ (S : Set G) := by
  intro x hx
  change x⁻¹ * γ * x ∈ S at hx
  have hx' := (hST _).mpr hx
  rw [map_mul, map_mul, map_inv] at hx'
  obtain ⟨c, hc, k, hk, hck⟩ := h (e x) hx'
  refine ⟨e.symm c, ?_, e.symm k, (hST _).mp (by rwa [e.apply_symm_apply]), ?_⟩
  · rw [mem_twistedCentralizer, MonoidHom.id_apply] at hc ⊢
    apply e.injective
    simpa only [map_mul, map_inv, e.apply_symm_apply] using hc
  · apply e.injective
    simpa only [map_mul, e.apply_symm_apply] using hck

end Langlands.TraceFormula

namespace Langlands.Shimura.AlgebraInvolution

variable {k k' B N : Type*} [CommRing k] [CommRing k'] [Ring B] [Ring N] [Algebra k B]
  [Algebra k' N] (τ : AlgebraInvolution k B) (ρ : AlgebraInvolution k' N) (e : B ≃+* N)

/-- A ring isomorphism intertwining two involutions maps unitary units to unitary units. -/
theorem map_mem_unitary_of_intertwining (he : ∀ b, ρ (e b) = e (τ b)) {x : Bˣ}
    (hx : x ∈ τ.unitary) : Units.map e.toMonoidHom x ∈ ρ.unitary := by
  apply ρ.mem_unitary_of_units_eq_inv
  have h := congrArg (fun u : Bˣ => e (u : B)) (τ.units_eq_inv_of_mem_unitary hx)
  ext
  change ρ (e (x : B)) = e ((x⁻¹ : Bˣ) : B)
  rw [he]
  exact h

/-- A ring isomorphism intertwining two involutions identifies their unitary groups. -/
def unitaryEquivOfIntertwining (he : ∀ b, ρ (e b) = e (τ b)) : τ.unitary ≃* ρ.unitary where
  toFun x := ⟨Units.map e.toMonoidHom x, map_mem_unitary_of_intertwining τ ρ e he x.2⟩
  invFun y := ⟨Units.map e.symm.toMonoidHom y, map_mem_unitary_of_intertwining ρ τ e.symm
    (fun y => by
      apply e.injective
      rw [e.apply_symm_apply, ← he, e.apply_symm_apply]) y.2⟩
  left_inv x := Subtype.ext (Units.ext (e.symm_apply_apply _))
  right_inv y := Subtype.ext (Units.ext (e.apply_symm_apply _))
  map_mul' x y := Subtype.ext (Units.ext (_root_.map_mul e _ _))

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global.AdelicFunctoriality Langlands.TraceFormula

variable {p : ℕ} [Fact p.Prime] {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (σ : SecondKindInvolution E K A)

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n

omit [IsScalarTower E K A] in
/-- The involution transported through `ℚ_p ⊗[ℚ] A` agrees with the involution transported
along `chartEquiv φ`. -/
theorem padicMatrixInvolution_eq_transportedInvolution (φ : PlaceCharts K A v n) (X : M) :
    padicMatrixInvolution σ φ X = transportedInvolution σ φ X := by
  obtain ⟨y, rfl⟩ := (chartEquiv φ).surjective X
  funext w
  rw [padicMatrixInvolution_apply_place]
  have h1 : (φ (placeConj (E := E) v w)).symm (chartEquiv φ y (placeConj (E := E) v w)) =
      PlaceTensor.placeTensorEquiv v A y (placeConj (E := E) v w) :=
    (φ (placeConj (E := E) v w)).symm_apply_apply _
  rw [h1, ← placeTensorEquiv_involution σ w y]
  simp only [transportedInvolution, RingEquiv.symm_apply_apply]
  rfl

omit [IsScalarTower E K A] in
/-- In an unramified chart the transported involution maps `∏_w M_n(O_w)` into itself. -/
theorem padicMatrixInvolution_mem_integralMatrixOrder (c : UnramifiedChart σ v n) {X : M}
    (hX : X ∈ integralMatrixOrder p K n) :
    padicMatrixInvolution σ c.charts X ∈ integralMatrixOrder p K n := by
  rw [mem_integralMatrixOrder] at hX ⊢
  intro w k l
  rw [padicMatrixInvolution_eq_transportedInvolution, c.involution_eq]
  exact c.conj_integer w _ (hX _ _ _)

/-- The integral units `U ∩ ∏_w GL_n(O_w)` of the unitary group of `padicMatrixInvolution σ φ`. -/
def integralUnitaryUnits (φ : PlaceCharts K A v n) : Subgroup (padicMatrixInvolution σ φ).unitary :=
  (integralMatrixUnits p K n).comap (padicMatrixInvolution σ φ).unitary.subtype

omit [IsScalarTower E K A] in
/-- **The integral coset condition on the `p`-adic unitary group in an unramified chart.** If
`K` is unramified at `p` and `c` is an unramified chart, then for `γ ∈ U` integral regular at
every place above `p`, every `x ∈ U` with `x⁻¹ γ x` an integral unit is `c' k` with
`c' ∈ U_γ` and `k ∈ U` an integral unit. -/
theorem isTwistedCosetCondition_padicUnitary_integral_of_unramifiedChart
    (c : UnramifiedChart σ v n) (hunr : IsUnramifiedAt v K)
    {γ : (padicMatrixInvolution σ c.charts).unitary} (hγ : IsIntegralRegular (γ : Mˣ)) :
    IsTwistedCosetCondition (MonoidHom.id (padicMatrixInvolution σ c.charts).unitary) γ
      (integralUnitaryUnits σ c.charts : Set (padicMatrixInvolution σ c.charts).unitary) :=
  isTwistedCosetCondition_padicUnitary_integral_of_isUnramifiedAt σ c.charts hunr
    (fun _ hX => padicMatrixInvolution_mem_integralMatrixOrder σ c hX) hγ

section Points

open Langlands.Global Langlands.GroupScheme Langlands.Shimura.CentralSimpleUnitaryData
open scoped CategoryTheory.MonObj

variable {E' K' A' : Type} [Field E'] [NumberField E'] [IsTotallyReal E']
  [Field K'] [NumberField K'] [IsTotallyComplex K']
  [Algebra E' K'] [Algebra.IsQuadraticExtension E' K']
  [Ring A'] [Algebra K' A'] [Algebra E' A'] [IsScalarTower E' K' A']
  [Algebra ℚ A'] [IsScalarTower ℚ E' A'] [IsScalarTower ℚ K' A']
  (D : CentralSimpleUnitaryData E' K' A' n)
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- The local unitary group `G₀(ℚ_p)` in the matrix coordinates of an unramified chart: the
unitary elements of `ℚ_p ⊗[ℚ] A` carried by `chartEquiv` onto the unitary group of the
transported involution. -/
def unitaryChartEquiv :
    PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p)) ≃*
      (padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts).unitary :=
  (D.unitaryLocalPointsEquiv (rationalPrimePlace p)).trans
    (Langlands.Shimura.AlgebraInvolution.unitaryEquivOfIntertwining _ _ (chartEquiv c.charts)
      fun b => by
        rw [padicMatrixInvolution_eq_transportedInvolution, transportedInvolution,
          RingEquiv.symm_apply_apply])

omit [IsScalarTower E' K' A'] in
/-- The matrix coordinates of `unitaryChartEquiv D c x` are those of the point `x` of `G(ℚ_p)`
in the charts of `c`. -/
theorem unitaryChartEquiv_val
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))) :
    ((unitaryChartEquiv D c x :
        (padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts).unitary) :
      (MatrixProduct K' (rationalPrimePlace p) n)ˣ) =
        pointUnit c.charts (D.unitaryLocalInclusion (rationalPrimePlace p) x) :=
  rfl

/-- The level `unitaryLevel c` corresponds to the integral units of the unitary group in the
chart. -/
theorem mem_unitaryLevel_iff
    (x : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))) :
    x ∈ unitaryLevel c ↔
      unitaryChartEquiv D c x ∈
        integralUnitaryUnits (p := p) D.toSecondKindInvolution c.charts := by
  change D.unitaryLocalInclusion (rationalPrimePlace p) x ∈ c.level ↔ _
  rw [UnramifiedChart.mem_level, integralUnitaryUnits, Subgroup.mem_comap, Subgroup.coe_subtype,
    mem_integralMatrixUnits]
  exact Iff.rfl

/-- **The integral coset condition on `G₀(ℚ_p)` at an unramified prime.** Let `c` be an
unramified chart at a rational prime `p` unramified in `K`, and `y ∈ G₀(ℚ_p)` whose matrix
coordinates are integral regular at every place above `p`. Then every `x ∈ G₀(ℚ_p)` with
`x⁻¹ y x ∈ unitaryLevel c` is `c' k` with `c'` commuting with `y` and `k ∈ unitaryLevel c`. -/
theorem isTwistedCosetCondition_unitaryLevel (hunr : IsUnramifiedAt (rationalPrimePlace p) K')
    {y : PlaceGroupPoints ℚ D.rationalUnitaryGroupScheme (.inr (rationalPrimePlace p))}
    (hy : IsIntegralRegular
      (pointUnit c.charts (D.unitaryLocalInclusion (rationalPrimePlace p) y))) :
    IsTwistedCosetCondition (MonoidHom.id _) y (unitaryLevel c : Set _) :=
  isTwistedCosetCondition_of_mulEquiv (unitaryChartEquiv D c) y (unitaryLevel c)
    (integralUnitaryUnits (p := p) D.toSecondKindInvolution c.charts)
    (fun x => (mem_unitaryLevel_iff D c x).symm)
    (isTwistedCosetCondition_padicUnitary_integral_of_unramifiedChart _ c hunr hy)

end Points

end Langlands.Shimura.KottwitzUnramified.PadicCharts
