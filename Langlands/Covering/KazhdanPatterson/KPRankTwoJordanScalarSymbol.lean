import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanLiftShear
import Langlands.Covering.KazhdanPatterson.KPLeviScalarPowerCommute

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3800000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported NNReal Classical
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
open GeneralLinear (scalar)
open scoped commutatorElement

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K 2
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "P" => kpNumberFieldAdelicProjection D
open NormalizedTwoCocycle.Extension (inl projection)
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "e" => kpNumberFieldAdelicLinearHomeomorph (K := K) n 2
local notation "i" => inl (D).cocycle
local notation "X" => AdelicGL K 2
local notation "T" => rootsOfUnity n K

private theorem jordanScalar_right (a : Kˣ) : (σ (scalar a)).right ∈ Subgroup.center _ := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply (e).injective
  rw [map_mul,map_mul,← kpNumberFieldAdelicProjection_apply D,hσ]
  exact (adelic_scalar_central a _).symm.eq

/-- The coefficient obtained by conjugating a lifted rational scalar. -/
def jordanScalarSymbol (a : Kˣ) : X →* T :=
  (CentralTwoCocycle.centralCommutatorCharacter (D).cocycle
    ⟨_,jordanScalar_right C a⟩).comp (e).symm.toMulEquiv.toMonoidHom
local notation "B" => jordanScalarSymbol C

theorem jordanScalarSymbol_commutator (a : Kˣ) (y : E) :
    ⁅σ (scalar a),y⁆ = i (B a (P y)) := by
  have h := (Subgroup.mem_center_iff.mp (jordanScalar_right C a) y.right).symm
  rw [CentralTwoCocycle.commutator_of_commute (D).cocycle _ _ h]
  unfold jordanScalarSymbol
  change _ = i (CentralTwoCocycle.centralCommutatorCharacter (D).cocycle
    ⟨_,jordanScalar_right C a⟩ ((e).symm (e y.right)))
  rw [(e).symm_apply_apply]
  rfl

theorem jordanScalarSymbol_eq_one_iff (a : Kˣ) (y : E) :
    B a (P y) = 1 ↔ Commute (σ (scalar a)) y := by
  rw [← commutatorElement_eq_one_iff_commute,jordanScalarSymbol_commutator,
    map_eq_one_iff _ (NormalizedTwoCocycle.Extension.inl_injective _)]

theorem jordanScalarSymbol_rational (a : Kˣ) (g : RationalGL K 2) :
    B a (AdelicGL.rational K 2 g) = 1 := by
  rw [← hσ,jordanScalarSymbol_eq_one_iff]
  exact Commute.map (show Commute (scalar a) g from Matrix.GeneralLinearGroup.scalar_commute a g) (σ)

theorem jordanScalarSymbol_trivial_iff (a : Kˣ) :
    (∀ g : X, B a g = 1) ↔ ∃ b : Kˣ, b ^ n = a := by
  rw [← scalarLift_central_iff C,Subgroup.mem_center_iff]
  constructor
  · intro h y
    exact ((jordanScalarSymbol_eq_one_iff C a y).mp (h _)).symm.eq
  · intro h g
    obtain ⟨y,rfl⟩ := kpNumberFieldAdelicProjection_surjective D g
    exact (jordanScalarSymbol_eq_one_iff C a y).mpr (h y).symm

theorem jordanScalarSymbol_det_power (a : Kˣ) {g : X} {t : Ideles K}
    (hg : GeneralLinear.determinant g = t ^ n) : B a g = 1 := by
  obtain ⟨y,rfl⟩ := kpNumberFieldAdelicProjection_surjective D g
  rw [jordanScalarSymbol_eq_one_iff]
  have h : σ (scalar a) ∈ blockScalarPreimage P :=
    blockRationalScalars_le (p := P) («σ» := σ) (MonoidHom.ext (hσ)) (show σ (scalar a) ∈
      blockRationalScalars σ from ⟨a,rfl⟩)
  exact C.scalar_commute_idelePower ⟨_,h⟩ ⟨y,t,hg.symm⟩

theorem continuous_jordanScalarSymbol {Y : Type*} [TopologicalSpace Y] (f : T → Y) (a : Kˣ) :
    Continuous (fun g => f (B a g)) := by
  have hp : IsLocalHomeomorph P := kpNumberFieldAdelicProjection_isLocalHomeomorph D C.levels C.proj
  have ho : IsOpenQuotientMap P :=
    ⟨kpNumberFieldAdelicProjection_surjective D,hp.continuous,hp.isOpenMap⟩
  have hd : DiscreteTopology (P).ker := by
    have hs : Subsingleton (P '' ((P).ker : Set E)) := by
      rw [Set.subsingleton_coe]
      rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩
      exact (MonoidHom.mem_ker.mp hy).trans (MonoidHom.mem_ker.mp hz).symm
    have : DiscreteTopology (P '' ((P).ker : Set E)) := Subsingleton.discreteTopology
    exact hp.isLocalHomeomorphOn.discreteTopology_of_image
  let z := fun y : E => ⁅σ (scalar a), y⁆
  have hz : Continuous z := by
    simp only [z,commutatorElement_def]
    fun_prop
  have hk (y) : z y ∈ (P).ker := by
    rw [MonoidHom.mem_ker,show z y = _ from jordanScalarSymbol_commutator C a y,
      kpNumberFieldAdelicProjection_inl]
  rw [ho.isQuotientMap.continuous_iff]
  refine ((continuous_of_discreteTopology (f := fun u : (P).ker => f u.val.left)).comp
    (hz.subtype_mk hk)).congr ?_
  intro y
  change f (z y).left = f (B a (P y))
  rw [show z y = _ from jordanScalarSymbol_commutator C a y]
  rfl

end Langlands.KazhdanPatterson.RankTwoMoments
