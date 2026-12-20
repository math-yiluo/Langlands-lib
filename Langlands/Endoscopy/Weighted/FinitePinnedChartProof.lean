import Langlands.Endoscopy.Weighted.FinitePinnedChart
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.GroupScheme.UnramifiedIntegralCosetDescent
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.Rational.ScalarExtensionNaturality
import Langlands.Geometry.Building.UnramifiedFixedPointRootDescent
import Langlands.Geometry.Building.RootBuildingGaloisFieldExtension
import Langlands.GroupScheme.IdentityComponentRationalGalois

/-! # Constructing the finite unramified pinned chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable CharZeroLocalField

universe u v

namespace FinitePinnedChart

variable {F : Type u} [Field F] {G M : GroupScheme (Spec (CommRingCat.of F))}

section Tower

variable (E L : Type u) [Field E] [Field L] [Algebra F E] [Algebra F L]
  [Algebra E L] [IsScalarTower F E L]

private theorem relative_map (f : G ⟶ G) (x : rationalPoints (baseChanged F E G)) :
    relativeRationalExtend F E L G (rationalPoints.map
        ((GroupScheme.baseChange (baseMap F E)).map f) x) =
      rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map f)
        (relativeRationalExtend F E L G x) := by
  apply (baseChangeCoeffEquiv F L G).injective
  rw [baseChangeCoeffEquiv_relativeRationalExtend, baseChangeCoeffEquiv_map,
    baseChangeCoeffEquiv_map, baseChangeCoeffEquiv_relativeRationalExtend]
  exact DFunLike.congr_fun (G.affinePointsTarget_naturality f
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom F E L))) _

private theorem relative_extend [IsAffine G.X.left] (x : rationalPoints G) :
    relativeRationalExtend F E L G (rationalExtend F E G x) = rationalExtend F L G x := by
  apply (baseChangeCoeffEquiv F L G).injective
  rw [baseChangeCoeffEquiv_relativeRationalExtend, baseChangeCoeffEquiv_rationalExtend,
    baseChangeCoeffEquiv_rationalExtend, GaloisPoint.relativeExtend_extend]

private theorem relative_conjugate [Normal F E] [Normal F L] [IsAffine G.X.left]
    (σ : E ≃ₐ[F] E) (x : rationalPoints (baseChanged F E G)) :
    relativeRationalExtend F E L G (rationalConjugate F E G σ x) =
      rationalConjugate F L G (σ.liftNormal L) (relativeRationalExtend F E L G x) := by
  apply (baseChangeCoeffEquiv F L G).injective
  rw [baseChangeCoeffEquiv_relativeRationalExtend, baseChangeCoeffEquiv_rationalConjugate,
    baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_relativeRationalExtend,
    GaloisPoint.relativeExtend_conjugate_lift]

end Tower

private theorem range_comap (L : Type u) [Field L] [Algebra F L] [IsGalois F L]
    [IsAffineHom M.X.hom] [IsAffine G.X.left] {m : M ⟶ G} (hm : IsClosedSubgroup m) :
    (rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map m)).range.comap
      (rationalExtend F L G) = (rationalPoints.map m).range := by
  ext x
  constructor
  · rintro ⟨y, hy⟩
    let m' := (GroupScheme.baseChange (baseMap F L)).map m
    change rationalPoints.map m' y = rationalExtend F L G x at hy
    have : Mono m'.hom.hom := (hm.baseChange (baseMap F L)).mono_overHom
    have hfix (σ : L ≃ₐ[F] L) : rationalConjugate F L M σ y = y := by
      apply (cancel_mono m'.hom.hom).mp
      change rationalPoints.map m' _ = rationalPoints.map m' y
      calc
        _ = rationalConjugate F L G σ (rationalPoints.map m' y) :=
          (rationalConjugate_naturality F L m σ y).symm
        _ = _ := by rw [hy, rationalConjugate_rationalExtend]
    obtain ⟨z, rfl⟩ := exists_rationalExtend_eq_of_fixed_of_isGalois F L hfix
    refine ⟨z, ?_⟩
    apply (rationalCoeffEquiv F G).injective
    apply GaloisPoint.extend_injective F L G
    rw [← baseChangeCoeffEquiv_rationalExtend, ← baseChangeCoeffEquiv_rationalExtend,
      rationalExtend_map, show rationalPoints.map _ (rationalExtend F L M z) = _ from hy]
  · rintro ⟨y, rfl⟩
    exact ⟨rationalExtend F L M y, (rationalExtend_map F L m y).symm⟩

theorem central {A : Type*} [Group A] (s f g : MulAut A) (t : A)
    (h : ∀ x, f x = t * g x * t⁻¹) (hsf : ∀ x, s (f x) = f (s x))
    (hsg : ∀ x, s (g x) = g (s x)) : s t * t⁻¹ ∈ Subgroup.center A := by
  apply Subgroup.mem_center_iff.mpr
  intro x
  obtain ⟨y, rfl⟩ := f.surjective x
  obtain ⟨z, rfl⟩ := s.surjective y
  have he : f (s z) = s t * g (s z) * (s t)⁻¹ := by
    rw [← hsf, h, map_mul, map_mul, map_inv, hsg]
  calc
    _ = s t * g (s z) * t⁻¹ := by rw [he]; group
    _ = _ := by rw [h]; group

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom]
attribute [local instance] twistedLeviTopology
variable {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
  (T : TwistedLeviModel B U m)

local notation "L₀" => (inertiaFixedField F)
local notation "t₀" => rationalPoints.map T.pinning.pin.inclusion T.pinning.t
local notation "BC" => GroupScheme.baseChange (baseMap F L₀)

private theorem exists_field : Nonempty (PinnedField T) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := T.isConnectedReductive_ambient.smooth
  obtain ⟨E, hfin, hgal, hE, y, hy⟩ := GaloisPoint.exists_finiteUnramified_definition G
    (baseChangeCoeffEquiv F L₀ G t₀)
  refine ⟨E, hfin, hgal, hE, (baseChangeCoeffEquiv F E G).symm y, ?_⟩
  rw [MulEquiv.apply_symm_apply]
  exact hy

theorem theta_action (y : rationalPoints (baseChanged F L₀ G)) :
    rationalPoints.map ((BC).map T.pinning.θ.asIso.hom) y =
      t₀ * rationalPoints.map ((BC).map T.δ.hom) y * t₀⁻¹ := by
  have he := T.pinning.lift.symm.trans T.pinning.correction
  change rationalPoints.map ((BC).mapIso T.pinning.θ.asIso).hom y = _
  rw [he, Iso.trans_hom]
  have hc (f g : baseChanged F L₀ G ⟶ baseChanged F L₀ G) :
      rationalPoints.map (f ≫ g) y = rationalPoints.map g (rationalPoints.map f y) := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  rw [hc, rationalPoints_map_innerIso]
  rfl

private theorem in_range : t₀ ∈ (rationalPoints.map ((BC).map m)).range := by
  refine ⟨rationalPoints.map T.pinning.inLevi T.pinning.t, ?_⟩
  rw [← T.pinning.inclusion]
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

private theorem preserves_range (y : rationalPoints (baseChanged F L₀ G))
    (hy : y ∈ (rationalPoints.map ((BC).map m)).range) :
    rationalPoints.map ((BC).map T.pinning.θ.asIso.hom) y ∈ (rationalPoints.map ((BC).map m)).range := by
  rw [theta_action]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (in_range T) ?_) (Subgroup.inv_mem _ (in_range T))
  obtain ⟨z, rfl⟩ := hy
  refine ⟨rationalPoints.map ((BC).map T.δM.hom) z, ?_⟩
  have h := congrArg (fun f => ((BC).map f).hom.hom) T.preserves
  simp only [Functor.map_comp, Grp.comp_hom_hom] at h
  simp only [rationalPoints.map_apply, Category.assoc, h]

set_option maxHeartbeats 600000 in
private theorem chart (P : PinnedField T) :
    let φ := chartAction P.E T.pinning.θ
    let s := chartGenerator T.pinning.θ
    HasChartSubgroup P.E G (φ s) P.t U.K ∧
    HasChartSubgroup P.E G (φ s) P.t (rationalPoints.map m).range ∧
    ∀ b, ChartOrderBound T b →
      IsPinnedChart P.E G φ B U.origin P.t s (residueChar F) (orderOf T.pinning.θ) b := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsAffineHom M.X.hom := T.isConnectedReductive_levi.isAffineHom
  have : IsGalois F P.E := P.galois
  let : Algebra P.E L₀ := (IntermediateField.inclusion P.unramified).toAlgebra
  have : IsScalarTower F P.E L₀ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let l := relativeRationalExtend F P.E L₀ G
  have hl : Function.Injective l := relativeRationalExtend_injective F P.E L₀ G
  have ht : l P.t = t₀ := by
    apply (baseChangeCoeffEquiv F L₀ G).injective
    unfold l
    rw [baseChangeCoeffEquiv_relativeRationalExtend]
    exact P.extendsPoint
  let α := chartAction P.E T.pinning.θ (chartGenerator T.pinning.θ)
  let β := rationalPoints.mapEquiv ((GroupScheme.baseChange (baseMap F P.E)).mapIso T.δ)
  have hα (y) : l (α y) = rationalPoints.map ((BC).map T.pinning.θ.asIso.hom) (l y) :=
    relative_map P.E L₀ T.pinning.θ.asIso.hom y
  have hS (K : Subgroup (rationalPoints (baseChanged F L₀ G))) (htK : t₀ ∈ K)
      (hK : ∀ y ∈ K, rationalPoints.map ((BC).map T.pinning.θ.asIso.hom) y ∈ K) :
      HasChartSubgroup P.E G α P.t (K.comap (rationalExtend F L₀ G)) := by
    refine ⟨K.comap l, Subgroup.mem_comap.mpr (ht.symm ▸ htK), ?_, ?_⟩
    · intro y hy
      rw [Subgroup.mem_comap, hα]
      exact hK _ hy
    · ext x
      simp only [Subgroup.mem_comap, l, relative_extend]
  refine ⟨?_, ?_, ?_⟩
  · rw [T.level.trans T.ambient.integralPoints_eq_comap_baseChangeUnramified]
    apply hS _ T.pinning.t_integral
    intro y hy
    let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
      Valuation.HasExtension.instAlgebraInteger
        (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
    have : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) L₀ :=
      Valuation.HasExtension.instIsScalarTowerInteger
        (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
    exact (T.pinning.integral.baseChangeCoefficients (fixedFieldIntegers F) L₀).toHom
      |>.map_mem_integralPoints hy
  · rw [← range_comap L₀ T.isClosedSubgroup_hom]
    exact hS _ (in_range T) (preserves_range T)
  intro b hb
  obtain ⟨ha, hb₀, hb₁, hz⟩ := hb
  have h (y) : α y = P.t * β y * P.t⁻¹ := by
    apply hl
    rw [hα, theta_action, map_mul, map_mul, map_inv, ht]
    have e : l (β y) = rationalPoints.map ((BC).map T.δ.hom) (l y) :=
      relative_map P.E L₀ T.δ.hom y
    rw [e]
  have he (σ : P.E ≃ₐ[F] P.E) (y) :
      rationalConjugate F P.E G σ (α y) = α (rationalConjugate F P.E G σ y) :=
    rationalConjugate_naturality F P.E T.pinning.θ.asIso.hom σ y
  refine ⟨⟨orderOf_pos_iff.mpr T.pinning.finite, ha, ?_⟩, ⟨hb₀, hb₁⟩, ?_, he, ?_⟩
  · apply Subtype.ext
    exact pow_orderOf_eq_one T.pinning.θ
  · intro x
    change α _ = _
    rw [h, ← T.origin]
    exact congrArg (fun z => P.t * z * P.t⁻¹) (rationalExtend_map F P.E T.δ.hom x).symm
  · intro σ
    refine ⟨central _ α β P.t h (he σ) (rationalConjugate_naturality F P.E T.δ.hom σ), ?_⟩
    apply hl
    have hc : l (rationalConjugate F P.E G σ P.t) =
        rationalConjugate F L₀ G (σ.liftNormal L₀) (l P.t) := relative_conjugate P.E L₀ σ P.t
    rw [map_pow, map_mul, map_inv, hc, ht, map_one]
    exact hz (σ.liftNormal L₀)

end FinitePinnedChart

/-- The twisted integral Levi data give the finite pinned chart and both subgroup tests. -/
theorem finitePinnedChart : FinitePinnedChartStatement.{u,v} := by
  intro F _ _ _ _ G M _ X B U m T
  exact ⟨FinitePinnedChart.exists_field T, FinitePinnedChart.chart T⟩

end Langlands.Endoscopy.Weighted
