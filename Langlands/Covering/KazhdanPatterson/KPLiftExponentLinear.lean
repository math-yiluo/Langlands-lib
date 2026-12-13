import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTwist
import Langlands.Covering.KazhdanPatterson.KPCuspidalLiftExponentReductionStatement
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityIndependence
import Langlands.Covering.KazhdanPatterson.KPSegmentInducingData
import Langlands.Representation.Classification.ConstituentCompatibilityAlgebraicProof
import Langlands.Group.GL.ReindexCongr

/-! # The linear head attached to a square-integrable covering representation -/

noncomputable section

namespace Langlands.KazhdanPatterson.LiftExponent

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection sectionMap sectionMap_mul)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)
open Classification (HasScalarCharacter)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ) {r : ℕ}
  (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0
local notation "G" => CentralTwoCocycle.pointwiseMul K (determinantTwist H c)

include hH hψ in
private theorem scalar_section (a b : Fˣ) :
    scalarPowerLift G n (a * b) = scalarPowerLift G n a * scalarPowerLift G n b := by
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply]
    rw [← mul_inv, kpHilbertPairing_mul_swap hζ H hH x y, inv_one]
  have he : G (scalar (a ^ n), scalar (b ^ n)) = 1 := by
    rw [← diagonalUnits_const_eq_scalar, ← diagonalUnits_const_eq_scalar,
      ← steinbergKPCocycle_eq_twist_zero hc ψ hn hA H c,
      steinbergKPCocycle_diagonal hc ψ n hn hA H c
        (fun i x y => hψ (TypeARoot.simple i) x y) hskew]
    change torusPairing H c ((fun _ : Fin r => a) ^ n) _ = 1
    rw [map_pow, MonoidHom.pow_apply, hA]
  unfold scalarPowerLift
  rw [mul_pow, map_mul, sectionMap_mul, he, map_one, one_mul]

include hH hψ in
private theorem exists_scalar (ωt : Subgroup.center (G).Extension →* ℂˣ) :
    ∃ ω : Fˣ →* ℂˣ, (∀ a, ωt ⟨scalarPowerLift G n a, scalarPowerLift_mem_center G n hA a⟩ = ω a) ∧
      ∀ ζ : rootsOfUnity n F, ω ζ = 1 := by
  let j : Fˣ →* Subgroup.center (G).Extension :=
    { toFun := fun a => ⟨scalarPowerLift G n a, scalarPowerLift_mem_center G n hA a⟩
      map_one' := by
        apply Subtype.ext
        change sectionMap G (scalar ((1 : Fˣ) ^ n)) = 1
        rw [one_pow, map_one]
        rfl
      map_mul' := fun a b => Subtype.ext (scalar_section hζ hn hA H hH c hc ψ hψ a b) }
  refine ⟨ωt.comp j, fun _ => rfl, fun ζ => ?_⟩
  have hj : j ζ = 1 := by
    apply Subtype.ext
    change sectionMap G (scalar ((ζ : Fˣ) ^ n)) = 1
    rw [ζ.property, map_one]
    rfl
  rw [MonoidHom.comp_apply, hj, map_one]

omit [IsNonarchimedeanLocalField F] [ValuativeRel F] [TopologicalSpace F] in
theorem comp_self {d : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear d F) W) :
    π.comp (GeneralLinear.reindex (finCongr (rfl : d = d))).toMonoidHom = π := by
  ext g v
  change π (GeneralLinear.reindex (finCongr (rfl : d = d)) g) v = π g v
  rw [RankinSelberg.reindex_finCongr_self]

omit [IsNonarchimedeanLocalField F] [ValuativeRel F] in
private theorem scalar_of_reindex {d s : ℕ} (h : d = s) {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear d F) W) (π' : SmoothRep.{0, 0, 0} ℂ (GeneralLinear s F))
    (e : π.Equiv (π'.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom))
    (ω : Fˣ →* ℂˣ) (hω : HasScalarCharacter π scalar ω) :
    HasScalarCharacter π'.representation scalar ω := by
  subst s
  rw [comp_self] at e
  exact hω.of_surjective e.toIntertwiningMap e.surjective

include hH hψ in
set_option maxHeartbeats 1400000 in
/-- Apply the covering correspondence at the scalar character determined by the
central action, and realize the resulting linear representation as a segment head. -/
theorem exists_linear [CharZero F] (hm : KPMetaplecticCorrespondenceStatement)
    (hs : AllFieldBZ.SegmentHeadSquareIntegrableStatement) (hr : 0 < r)
    (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (ωt : Subgroup.center (G).Extension →* ℂˣ) (L : KPGenuineSmoothRep.{0, 0} G D.topology ε) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := (G).Extension ⧸ Subgroup.center (G).Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    L.obj.IsIrreducible → L.obj.HasCentralCharacter ωt →
    (∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    ∃ (Δ : Segment.{0, 0} T) (h : r = Δ.degree)
      (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F)) (ω : Fˣ →* ℂˣ),
      IsSegmentHead T Δ π ∧ HasScalarCharacter π.representation scalar ω ∧
      (∀ ζ : rootsOfUnity n F, ω ζ = 1) ∧
      IsKPCharacterLift hn K H c D ε L.obj.representation
        (π.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom) := by
  intro Q hirr hcentral hint T
  let := D.topology
  let := D.isTopologicalGroup
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have he (a : rootsOfUnity n F) : ωt ⟨inl G a, (G).inl_mem_center a⟩ = ε.val a := by
    obtain ⟨v, hv⟩ := FiniteIndexRestriction.exists_ne_zero L.obj.representation hirr
    apply Units.ext
    apply smul_left_injective ℂ hv
    exact (hcentral ⟨inl G a, (G).inl_mem_center a⟩ v).symm.trans (L.property a v)
  obtain ⟨ω, hω, hζω⟩ := exists_scalar hζ hn hA H hH c hc ψ hψ ωt
  obtain ⟨W, aw, mw, π, ⟨hi, hsq, hsc⟩, hl, -⟩ :=
    (hm F n hζ hn hA H hH r hr c hc ψ hψ D ε ω ωt he hω).2 L ⟨hirr, hint, hcentral⟩
  obtain ⟨Δ, h, π', hπ', ⟨e⟩⟩ := (hs F).1 r hr W π hi hsq
  exact ⟨Δ, h, π', ω, hπ', scalar_of_reindex h π π' e ω hsc, hζω, hl.congr_right e⟩

end Langlands.KazhdanPatterson.LiftExponent
