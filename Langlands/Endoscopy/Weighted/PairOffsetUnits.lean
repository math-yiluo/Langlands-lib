import Langlands.Endoscopy.Weighted.ConjugatedCosetDescent
import Langlands.Endoscopy.Weighted.PairNormalTransport
import Langlands.Endoscopy.Weighted.ToralUnramifiedTransport

/-! # Comparing rational class offsets modulo torus units -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Nonstandard SimultaneousTransfer StableOrbit RationalLie GeometricLie
open GroupScheme.GaloisPointComparison LocalGalois LocalGalois.Separable Ngo
open Geometry.Building.SplitIntegralPinning GroupScheme.SplitExistence
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 600000
set_option maxRecDepth 14000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)} {i : D.I}
local notation "L" => inertiaFixedField F
local notation "M₀" => baseChanged F (inertiaFixedField F) C.M
attribute [local instance] Facet.affineBaseChange Facet.splitNormedField Facet.splitUltrametric
  Facet.splitComplete Facet.splitHasExtension Facet.splitIntegerAlgebra Facet.splitScalarTower
private local instance affine : IsAffineHom (M₀).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd C.M.X.hom (baseMap F (L))))
local notation "j₀" => _root_.CategoryTheory.Functor.map
  (GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))) C.P.inclusion
local notation "T₀" => MonoidHom.range (rationalPoints.map (j₀))
local notation "G₀" => rationalPoints (M₀)
local notation "Δ" => (inertiaFixedField F) ≃ₐ[F] (inertiaFixedField F)
local notation "α" => rationalConjugate F (inertiaFixedField F) C.M
local notation "ι" => rationalExtend F (inertiaFixedField F) C.M

namespace LocalLieFamily.PairPositions
variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {A : C.ToralModel} (P : U.PairPositions A b Z i)
variable {U}
local notation "K₀" => A.levi.baseChangeUnramified.integralPoints
variable (h : C.Integral) (hu : ∀ x, Z x ∈ inertiaFixedField F)

include h hu in
theorem act_integral (σ : Δ) {t : G₀} (ht : t ∈ T₀) : P.act σ t ∈ K₀ ↔ t ∈ K₀ := by
  obtain ⟨r⟩ : Nonempty (KostantRootMaps C.P.toSplitPinning (fun _ => 1)) :=
    PinnedOrbit.rootMaps C.weylM (by simp)
  obtain ⟨N⟩ := A.exists_fixedLift h P.a
  rw [← P.normalAct_torus r N hu σ ht, P.normalAct_integral]

private theorem action_identity {G : Type*} [Group G] (s : MulAut G) (d g x : G) :
    d * s x * d⁻¹ =
      (d * (s d)⁻¹ * (g * (s g)⁻¹)⁻¹) *
      (g * (s g)⁻¹ * s (d * x * d⁻¹) * (g * (s g)⁻¹)⁻¹) *
      (d * (s d)⁻¹ * (g * (s g)⁻¹)⁻¹)⁻¹ := by
  simp only [map_mul, map_inv]
  group

theorem act_change (c : LeviClasses (U.y b)) (σ : Δ) (x : G₀)
    (hx : P.change c * x * (P.change c)⁻¹ ∈ T₀) :
    P.change c * α σ x * (P.change c)⁻¹ = P.act σ (P.change c * x * (P.change c)⁻¹) := by
  have hc := LocalLevi.unramified_torus_commute (P.offset_mem c σ) (P.act_mem σ hx)
  calc
    _ = P.offset c σ * P.act σ (P.change c * x * (P.change c)⁻¹) * (P.offset c σ)⁻¹ :=
      action_identity (α σ) (P.change c) P.g x
    _ = _ := by rw [hc.eq, mul_inv_cancel_right]

local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

include h hu in
theorem unit_cosets (c : LeviClasses (U.y b)) : HasRationalCosetRepresentatives F (L) C.M
    (((K₀) ⊓ (T₀)).comap (MulAut.conj (P.change c)).toMonoidHom) := by
  have hr : IsReductive A.torus.baseChangeUnramified.group :=
    A.relative.isReductive.baseChange (Spec.algebraMap ↥𝒪[F] (fixedFieldIntegers F))
  have hc : A.torus.baseChangeUnramified.HasConnectedFibres :=
    fun s => (hr.isConnectedReductive_residueFiber s).connectedSpace
  have ht : A.torus.baseChangeUnramified.integralPoints = (K₀).comap (rationalPoints.map (j₀)) :=
    (A.map.baseChangeCoefficients (fixedFieldIntegers F) (L)).integralPoints_eq_comap
      (A.map.isClosedImmersion_baseChangeCoefficients (fixedFieldIntegers F) (L) A.closed_map)
  refine conjugated_coset_descent (U.baseEndpoint b c) (P.change c) (j₀) ?_
    A.torus.baseChangeUnramified hr.smooth hc (K₀) ht ?_
  · rw [P.same]
    exact P.diag.centralizer P.regular
  · intro σ v hv
    rw [P.act_change c σ v hv.2]
    exact (P.act_integral h hu σ hv.2).mpr hv.1

private theorem quotient_defect {G : Type*} [Group G] (s : MulAut G) (d e g a : G) :
    e * ((d⁻¹ * a * e)⁻¹ * s (d⁻¹ * a * e)) * e⁻¹ =
      a⁻¹ * (d * (s d)⁻¹ * (g * (s g)⁻¹)⁻¹ * (g * (s g)⁻¹ * s a * (g * (s g)⁻¹)⁻¹)) *
      (e * (s e)⁻¹ * (g * (s g)⁻¹)⁻¹)⁻¹ := by
  simp only [map_mul, map_inv]
  group

private theorem move_correction {G : Type*} [Group G] (d e a x : G) :
    d⁻¹ * a * e * x = d⁻¹ * (a * (e * x * e⁻¹)) * e := by group

private theorem displacement (c c' : LeviClasses (U.y b)) (a : G₀) (σ : Δ) :
    let m := (P.change c)⁻¹ * a * P.change c'
    P.change c' * (m⁻¹ * α σ m) * (P.change c')⁻¹ =
      a⁻¹ * (P.offset c σ * P.act σ a) * (P.offset c' σ)⁻¹ := by
  rw [P.act_apply]
  exact quotient_defect (α σ) (P.change c) (P.change c') P.g a

private theorem comap_mem {G : Type*} [Group G] (K T : Subgroup G) (e m a b u v : G)
    (h : e * m * e⁻¹ = a⁻¹ * (b * u) * v⁻¹)
    (hk : a⁻¹ * (b * u) * v⁻¹ ∈ K) (ha : a ∈ T) (hb : b ∈ T) (hu : u ∈ T) (hv : v ∈ T) :
    m ∈ (K ⊓ T).comap (MulAut.conj e).toMonoidHom := by
  change e * m * e⁻¹ ∈ K ⊓ T
  rw [h]
  exact ⟨hk, T.mul_mem (T.mul_mem (T.inv_mem ha) (T.mul_mem hb hu)) (T.inv_mem hv)⟩

private theorem displacement_mem (c c' : LeviClasses (U.y b)) {a : G₀} (ha : a ∈ T₀)
    (hk : ∀ σ : Δ, a⁻¹ * (P.offset c σ * P.act σ a) * (P.offset c' σ)⁻¹ ∈ K₀)
    (σ : Δ) :
    let m := (P.change c)⁻¹ * a * P.change c'
    m⁻¹ * α σ m ∈ ((K₀) ⊓ (T₀)).comap (MulAut.conj (P.change c')).toMonoidHom := by
  intro m
  exact comap_mem (K₀) (T₀) (P.change c') (m⁻¹ * α σ m) a (P.offset c σ) (P.act σ a)
    (P.offset c' σ) (P.displacement c c' a σ) (hk σ) ha (P.offset_mem c σ)
    (P.act_mem σ ha) (P.offset_mem c' σ)

include h hu in
/-- An intertwiner modulo units can be corrected inside its torus coset. -/
theorem lift_intertwiner (c c' : LeviClasses (U.y b)) {a : G₀} (ha : a ∈ T₀)
    (hk : ∀ σ : Δ, a⁻¹ * (P.offset c σ * P.act σ a) * (P.offset c' σ)⁻¹ ∈ K₀) :
    ∃ t ∈ T₀, a⁻¹ * t ∈ K₀ ∧ ∀ σ : Δ, P.offset c σ * P.act σ t = t * P.offset c' σ := by
  let m := (P.change c)⁻¹ * a * P.change c'
  obtain ⟨x, hx, y, hy⟩ := P.unit_cosets h hu c' m (P.displacement_mem c c' ha hk)
  change P.change c' * x * (P.change c')⁻¹ ∈ (K₀) ⊓ (T₀) at hx
  refine ⟨a * (P.change c' * x * (P.change c')⁻¹), (T₀).mul_mem ha hx.2,
    by rw [inv_mul_cancel_left]; exact hx.1, (P.intertwine_iff c c' _).mpr ⟨y, ?_⟩⟩
  exact hy.trans (move_correction (P.change c) (P.change c') a x)

/-- Torus elements intertwining two offsets after passing to the quotient by units. -/
def offsetIntertwiners (c c' : LeviClasses (U.y b)) : Set (G₀) :=
  {a | a ∈ T₀ ∧ ∀ σ : Δ, a⁻¹ * (P.offset c σ * P.act σ a) * (P.offset c' σ)⁻¹ ∈ K₀}

include h hu in
theorem eq_iff_integral (c c' : LeviClasses (U.y b)) : c = c' ↔
    ∃ a ∈ T₀, ∀ σ : Δ, a⁻¹ * (P.offset c σ * P.act σ a) * (P.offset c' σ)⁻¹ ∈ K₀ := by
  constructor
  · rintro rfl
    exact ⟨1, (T₀).one_mem, fun σ => by
      rw [map_one, mul_one, inv_one, one_mul, mul_inv_cancel]; exact (K₀).one_mem⟩
  · rintro ⟨a, ha, hk⟩
    obtain ⟨t, ht, -, he⟩ := P.lift_intertwiner h hu c c' ha hk
    exact (P.eq_iff c c').mpr ⟨t, ht, he⟩

include h hu in
theorem offsetIntertwiners_nonempty (c c' : LeviClasses (U.y b)) :
    (P.offsetIntertwiners c c').Nonempty ↔ c = c' :=
  (P.eq_iff_integral h hu c c').symm

include h hu in
theorem distinguished_iff_integral (c : LeviClasses (U.y b)) : c = U.distinguished b ↔
    ∃ a ∈ T₀, ∀ σ : Δ, a⁻¹ * (P.offset c σ * P.act σ a) ∈ K₀ := by
  simp only [P.eq_iff_integral h hu c (U.distinguished b), P.offset_origin, inv_one, mul_one]

end LocalLieFamily.PairPositions
end Langlands.Endoscopy.Weighted
