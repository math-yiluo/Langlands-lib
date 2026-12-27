import Langlands.Endoscopy.Weighted.RootPairCount
import Langlands.Endoscopy.Weighted.IntegralLeviOrbit
import Langlands.Endoscopy.Weighted.LocalTranslation

/-! # Integral representatives modulo stabilizer translations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction
open Langlands.AlgebraicGeometry.PointTopology Nonstandard SimultaneousTransfer
open RationalLie GeometricLie StableOrbit
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000
open scoped ENNReal
open ActionOrbital QuotientIntegration Plancherel TopologicalSpace MeasureTheory

variable {Λ I : Type*} [Group Λ]

/-- Exactly one representative of each class in `s` for translations on the left
and multiplication by `K` on the right. -/
structure CosetRepresentatives {G : Type*} [Group G] (t : Λ →* G) (K : Subgroup G)
    (s : Set G) (x : I → G) : Prop where
  mem : ∀ i, x i ∈ s
  cover : ∀ g ∈ s, ∃ i l, ∃ k ∈ K, g = t l * x i * k
  separate : ∀ i j l, ∀ k ∈ K, x j = t l * x i * k → i = j

theorem CosetRepresentatives.map {G G' : Type*} [Group G] [Group G']
    {t : Λ →* G} {K : Subgroup G} {s : Set G} {x : I → G}
    (h : CosetRepresentatives t K s x) (e : G ≃* G')
    {t' : Λ →* G'} {K' : Subgroup G'} {s' : Set G'} (ht : ∀ l, t' l = e (t l))
    (hk : ∀ g, e g ∈ K' ↔ g ∈ K) (hs : ∀ g, e g ∈ s' ↔ g ∈ s) :
    CosetRepresentatives t' K' s' (e ∘ x) := by
  refine ⟨fun i => (hs _).mpr (h.mem i), ?_, ?_⟩
  · intro g hg
    obtain ⟨g, rfl⟩ := e.surjective g
    obtain ⟨i, l, k, hm, he⟩ := h.cover g ((hs g).mp hg)
    exact ⟨i, l, e k, (hk k).mpr hm, by rw [he, map_mul, map_mul, ht, Function.comp_apply]⟩
  · intro i j l k hm he
    obtain ⟨k, rfl⟩ := e.surjective k
    refine h.separate i j l k ((hk k).mp hm) (e.injective ?_)
    rw [map_mul, map_mul, ← ht]
    exact he

namespace LieSumData
variable {F : Type u} [Field F] (D : LieSumData F) (c : D.C)
    (K : OpenSubgroup D.G) {T : Subgroup (stabilizer D.G (D.point c))}
    (L : TranslationLattice T Λ)

theorem cosetCount_eq_card (hK : IsCompact (K : Set D.G))
    (ht : IsCompact (T : Set (stabilizer D.G (D.point c))))
    (hmax : ∀ J : Subgroup (stabilizer D.G (D.point c)),
      IsCompact (J : Set (stabilizer D.G (D.point c))) → J ≤ T)
    (hw : ∀ g, arthurWeight D.μ (D.Y c (Quotient.mk _ g)) = 1)
    (hk : ∀ g k : D.G, k ∈ K → D.weightedUnit c (Quotient.mk _ (g * k)) =
      D.weightedUnit c (Quotient.mk _ g))
    {x : I → D.G} (hx : CosetRepresentatives L.trans K.toSubgroup
      {g | g⁻¹ • D.point c ∈ D.U} x) : D.cosetCount c K T = (ENat.card I : ℝ≥0∞) := by
  let v (g : D.G) := DoubleCoset.mk L.trans.range K.toSubgroup g
  let w (a : L.Points K.toSubgroup) := ENNReal.ofReal
    (L.weight K.toSubgroup (D.weightedUnit c) a)
  have hv (g : D.G) : w (v g) = ENNReal.ofReal (D.U.indicator (fun _ => (1 : ℝ))
      (g⁻¹ • D.point c)) := by
    unfold w v
    rw [← L.project_mk, L.weight_mk _ _ hk]
    exact congrArg ENNReal.ofReal (D.weightedUnit_eq_indicator c hw g)
  have hi : Function.Injective (v ∘ x) := by
    intro i j he
    obtain ⟨_, ⟨l, rfl⟩, k, hk', h⟩ := DoubleCoset.eq.mp he
    exact hx.separate i j l k hk' h
  have hs : Function.support w ⊆ Set.range (v ∘ x) := by
    intro a ha
    have he : v a.out = a := DoubleCoset.out_eq' a
    have hm : a.out⁻¹ • D.point c ∈ D.U := by
      by_contra hn
      apply ha
      exact (congrArg w he.symm).trans (by rw [hv, Set.indicator_of_notMem hn, ENNReal.ofReal_zero])
    obtain ⟨i, l, k, hk', h⟩ := hx.cover _ hm
    refine ⟨i, Eq.trans ?_ he⟩
    exact DoubleCoset.eq.mpr ⟨_, ⟨l, rfl⟩, k, hk', h⟩
  rw [← D.weightedCount_eq_cosetCount c K hw T, weightedCount,
    ← L.tsum_weight K (D.closed c) hK ht hmax, ← hi.tsum_eq hs, ← ENNReal.tsum_one]
  refine tsum_congr fun i => ?_
  change w (v (x i)) = 1
  rw [hv, Set.indicator_of_mem (show (x i)⁻¹ • D.point c ∈ D.U from hx.mem i), ENNReal.ofReal_one]

end LieSumData

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "K" => SeparableClosure F

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : U.Normalized) (b : RegularParameter π ρ S)
    (c : LeviClasses (U.y b))

/-- The valuation section of a rational centralizer, viewed in the Levi. -/
def StabilizerTorus.translations {U : LocalLieFamily C e} {b : RegularParameter π ρ S}
    {c : LeviClasses (U.y b)} (R : U.StabilizerTorus b c) : R.Parameters →* rationalPoints C.M :=
  (rationalPoints.map R.j).comp (TorusOrders.representative R.T R.maximal.1)

local notation "τ" => C.chartVector 0
local notation "ξ" => C.modelVector h.integral.pinning (τ)
local notation "ι₀" => C.B.cellLeviHom (ξ)
local notation "K₀" => CentralizerArrangement.unitOn C.B (ι₀) (C.B.cellLeviHom_closed (ξ))
local notation "R₀" => U.faceRow h.integral.pinning (τ) (Eq.ge (C.chart_zeros 0)) b

/-- Count integral Levi translates by representatives for the valuation translations
and right multiplication by the integral subgroup. -/
theorem baseCosetCount_eq_card (N : IntegralModel ↥𝒪[F] F C.M)
    (φ : N.Hom C.B C.i) (hc : IsClosedSubgroup φ.hom) (R : U.StabilizerTorus b c)
    {x : I → rationalPoints C.M} (hx : CosetRepresentatives R.translations N.integralPoints
      {g | g⁻¹ • GeometricLie.endpoint K C.M (U.y b) ((U.orbit b).A.repr c) ∈ lattice N} x) :
    U.baseCosetCount h b c = (ENat.card I : ℝ≥0∞) := by
  let y₀ := GeometricLie.endpoint K C.M (U.y b) ((U.orbit b).A.repr c)
  have hs := (C.centralizer_iff _).mpr (C.chart_zeros 0)
  have hr := C.B.isRepresentedBy_cellLeviHom (ξ)
  rw [C.generic_modelVector] at hr
  let f := hs.isoOfIsRepresentedBy hr
  have hf : f.hom ≫ (ι₀) = C.i := hs.isoOfIsRepresentedBy_hom_comp hr
  have hface : f.hom = C.faceMap h.integral.pinning (τ) (Eq.ge (C.chart_zeros 0)) := by
    apply hr.hom_ext
    rw [hf, C.faceMap_comp]
  let P := cellPointsEquiv f
  have ht := R.maximal.1
  have : IsAffineHom R.T.X.hom := ht.isConnectedReductive_of_fieldSplitting.isAffineHom
  have : IsAffine R.T.X.left := isAffine_of_isAffineHom R.T.X.hom
  have hj' := LocalOrbit.ambient_stabilizer f.hom (IsClosedSubgroup.of_iso f) y₀
    (fun g _ => P.surjective g) R.j R.maximal.2.1 R.centralizes (Iso.refl _)
  rw [hface] at hj'
  obtain ⟨j, hj⟩ := hj'
  have hm := U.faceMeasures_standard h.integral.pinning (τ) (Eq.ge (C.chart_zeros 0)) b h.standard
  obtain ⟨htc, htmax, _⟩ := (hm c).choose_spec
  let L := TorusOrders.baseLattice R.T ht j htc htmax
  let J : OpenSubgroup (R₀).row.G := ⟨(K₀).K, (K₀).isOpen⟩
  have hw (g) := (U.faceRow_weight h.integral.pinning (τ) (Eq.ge (C.chart_zeros 0)) b c g).trans
    (U.chartWeight_one 0 _)
  refine (R₀).row.cosetCount_eq_card c J L (K₀).isCompact htc htmax hw ?_
    (x := P ∘ x) ?_
  · intro g k h'
    rw [(R₀).row.weightedUnit_eq_indicator c hw, (R₀).row.weightedUnit_eq_indicator c hw]
    have hmk : rationalPoints.map (ι₀) k ∈ C.B.integralPoints := h'
    change rationalPoints (C.B.cellLevi (ξ)) at g k
    change (Lie.targetMapLieHom (ι₀) F ⁻¹' lattice C.B).indicator (fun _ => (1 : ℝ))
      ((g * k)⁻¹ • (R₀).point c) = (Lie.targetMapLieHom (ι₀) F ⁻¹' lattice C.B).indicator
        (fun _ => (1 : ℝ)) (g⁻¹ • (R₀).point c)
    classical
    rw [mul_inv_rev, mul_smul, Set.indicator_apply, Set.indicator_apply,
      Set.mem_preimage, Set.mem_preimage, ← LeviDescentActual.smul_targetMapLieHom, map_inv,
      smul_mem_lattice C.B (C.B.integralPoints.inv_mem hmk)]
  · refine hx.map P.toMulEquiv ?_ ?_ ?_
    · intro l
      change (j (TorusOrders.representative R.T ht l)).val = _
      rw [hj, Iso.refl_hom, Category.id_comp, ← hface]
      exact (Category.assoc _ R.j.hom.hom f.hom.hom.hom).symm
    · intro g
      rw [φ.integralPoints_eq_comap hc]
      change rationalPoints.map (ι₀) (rationalPoints.map f.hom g) ∈ C.B.integralPoints ↔
        rationalPoints.map C.i g ∈ C.B.integralPoints
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, hf]
    · intro g
      change Lie.targetMapLinear (ι₀) F ((rationalPoints.map f.hom g)⁻¹ •
        U.facePoint h.integral.pinning (τ) (Eq.ge (C.chart_zeros 0)) b c) ∈ lattice C.B ↔
        g⁻¹ • (y₀) ∈ lattice N
      unfold facePoint
      rw [← hface, ← map_inv, ← target_smul C.M f.hom, ← LinearMap.comp_apply,
        ← Lie.targetMapLinear_comp, hf]
      exact (φ.mem_lieLattice_iff hc ((GenericLie.equiv ↥𝒪[F] C.M).symm (g⁻¹ • (y₀)))).symm

end LocalLieFamily
end Langlands.Endoscopy.Weighted
