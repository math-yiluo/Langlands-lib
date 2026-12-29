import Langlands.Stabilization.Ordinary.Spectral.NormOneSlices
import Langlands.Stabilization.Ordinary.Spectral.ExtendedTypes
import Langlands.TraceFormula.Ordinary.CompactCentralLift
import Langlands.Global.FiniteAdelicGroupCompactOpenBasisProof

/-! A criterion on the local height domain for the mixed test kernels. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5200
set_option synthInstance.maxHeartbeats 160000

open AlgebraicGeometry CategoryTheory MeasureTheory Filter
open scoped CategoryTheory.MonObj CompactlySupported Topology Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary
open Langlands.Archimedean Langlands.RealReductive Langlands.FiniteVectors

namespace Langlands.Stabilization.Ordinary.Spectral

open CentralFibre CentralDatum.Level CompactReproduction
attribute [local instance] Measures.haarZ Measures.rightZ

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

local notation "B" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "I∞" => InfiniteAdelicGroupPoints F G
local notation "D" => FiniteAdelicGroupPoints F G

namespace LevelRegularity

variable (hV : ∀ v, Sum.inl v ∈ L.V)

include hV in
theorem at_infinite (a : I∞) :
    ofPlaces F G L.V (atPlaces F G L.V (ofInfinite F G a)) = ofInfinite F G a := by
  apply ext_atPlace F G
  intro v
  by_cases hv : v ∈ L.V
  · exact atPlace_ofPlaces F G L.V ⟨v,hv⟩ _
  rw [atPlace_ofPlaces_of_notMem F G L.V hv]
  cases v with
  | inl w => exact (hv (hV w)).elim
  | inr w => rw [atPlace_inr_ofInfinite]

/-- Insertion of height-zero infinite components at the level. -/
def insert (hV : ∀ v, Sum.inl v ∈ L.V) (a : I∞) (ha : ofInfinite F G a ∈ H) :
    L.Domain :=
  ⟨atPlaces F G L.V (ofInfinite F G a), by
    change ofPlaces F G L.V (atPlaces F G L.V (ofInfinite F G a)) ∈ domain A.Z
    rw [at_infinite L hV]
    exact (ofNormOne A.Z ⟨_, ha⟩).property⟩

/-- Local conditions before extension by the outside unit. -/
structure Regular (hV : ∀ v, Sum.inl v ∈ L.V) (p : L.Domain → ℂ) : Prop where
  finite : ∀ᶠ k : D in 𝓝 1, ∀ hk : atPlaces F G L.V (ofFinite F G k) ∈ localDomain L.V A.Z,
    ∀ x : L.Domain, p (x * ⟨_,hk⟩) = p x
  infinite : ∀ x : L.Domain, ∃ φ : InfinitePlotSmoothFunctions F G,
    ∀ (a : I∞) (ha : ofInfinite F G a ∈ H), φ.val a = p (insert L hV a ha * x)

variable [LocallyOfFiniteType G.X.hom]

private theorem finite_level {p : L.Domain → ℂ} (hp : Regular L hV p) :
    ∃ R : Subgroup D, IsOpen (R : Set D) ∧
      ∀ k ∈ R, ∃ hk : ofFinite F G k ∈ H, ∀ x : H,
        extend L.V A.Z L.K A.ζ p (ofNormOne A.Z (x * ⟨_,hk⟩)) =
          extend L.V A.Z L.K A.ζ p (ofNormOne A.Z x) := by
  let j := ((placesDecomposition F G L.V).symm.toMonoidHom.comp (ofFinite F G).toMonoidHom)
  have hj : Continuous j := (placesDecomposition F G L.V).symm.continuous.comp (ofFinite F G).continuous
  have hu : ∀ᶠ k : D in 𝓝 1, (j k).2 ∈ L.K :=
    (L.isOpen.preimage (continuous_snd.comp hj)).mem_nhds (by
      change (j 1).2 ∈ L.K
      rw [map_one]
      exact L.K.one_mem)
  obtain ⟨R,hR,hsub⟩ := ((finiteAdelicGroupCompactOpenBasis F G).2.mem_iff).mp (hu.and hp.finite)
  refine ⟨R.toSubgroup,R.isOpen,?_⟩
  intro k hk
  have hm : ofFinite F G k ∈ H := compactSubgroup_le_normOneSubgroup F G
    (R.toSubgroup.map (ofFinite F G).toMonoidHom) (hR.image (ofFinite F G).continuous) ⟨k,hk,rfl⟩
  have hi : atPlaces F G L.V (ofFinite F G k) ∈ localDomain L.V A.Z := by
    let u := (ofPlaces F G L.V).toMonoidHom.comp
      ((atPlaces F G L.V).toMonoidHom.comp (ofFinite F G).toMonoidHom)
    have hc : Continuous u := (ofPlaces F G L.V).continuous.comp
      ((atPlaces F G L.V).continuous.comp (ofFinite F G).continuous)
    have ht : u k ∈ H := compactSubgroup_le_normOneSubgroup F G
      (R.toSubgroup.map u) (hR.image hc) ⟨k,hk,rfl⟩
    exact (ofNormOne A.Z ⟨_,ht⟩).property
  obtain ⟨hw,hp'⟩ := hsub hk
  refine ⟨hm,?_⟩
  intro x
  have hmul : awayPart F G L.V (x.val * ofFinite F G k) =
      awayPart F G L.V x.val * (j k).2 :=
    congrArg Prod.snd ((placesDecomposition F G L.V).symm.map_mul _ _)
  have he := isBiInvariant_awayUnit (ζ := A.ζ.comp (awayInclusion L.V A.Z))
    (awayCenter_central L.V A.Z A.central) L.unramified 1 L.K.one_mem (j k).2 hw
      (awayPart F G L.V x.val)
  rw [one_mul] at he
  rw [extend_apply, extend_apply]
  simp only [ofNormOne, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, map_mul, hmul, he]
  by_cases hx : atPlaces F G L.V x.val ∈ localDomain L.V A.Z
  · rw [extendByZero_of_mem _ (Subgroup.mul_mem _ hx hi), extendByZero_of_mem _ hx]
    exact congrArg (· * _) (hp' hi ⟨_,hx⟩)
  · rw [extendByZero_of_notMem _ (mt ((localDomain L.V A.Z).mul_mem_cancel_right hi).mp hx),
      extendByZero_of_notMem _ hx]

theorem slices {p : L.Domain → ℂ} (hp : Regular L hV p)
    (hc : Continuous (extend L.V A.Z L.K A.ζ p)) :
    Slices ((extend L.V A.Z L.K A.ζ p) ∘ ofNormOne A.Z) := by
  refine ⟨hc.comp (continuous_subtype_val.subtype_mk _),finite_level L hV hp,?_⟩
  intro x
  let c := awayUnit L.K (awayCenter L.V A.Z) (A.ζ.comp (awayInclusion L.V A.Z))
    (awayPart F G L.V x.val)
  have e (a : I∞) (ha : ofInfinite F G a ∈ H) :
      ofNormOne A.Z (⟨_,ha⟩ * x) = levelInclusion L (insert L hV a ha) * ofNormOne A.Z x := by
    rw [map_mul]
    exact congrArg (· * ofNormOne A.Z x) (Subtype.ext (at_infinite L hV a).symm)
  have ex : (ofNormOne A.Z x).val = x.val := rfl
  by_cases hx : atPlaces F G L.V x.val ∈ localDomain L.V A.Z
  · obtain ⟨φ,hφ⟩ := hp.infinite ⟨_,hx⟩
    refine ⟨c • φ,?_⟩
    intro a ha
    rw [Function.comp_apply, e a ha, ← LevelTranslations.extend_translate, extend_apply, ex,
      extendByZero_of_mem _ hx]
    change c * φ.val a = p (insert L hV a ha * ⟨_,hx⟩) * c
    rw [hφ _ ha,mul_comm]
  · refine ⟨0,?_⟩
    intro a ha
    rw [Function.comp_apply, e a ha, ← LevelTranslations.extend_translate, extend_apply, ex,
      extendByZero_of_notMem _ hx, zero_mul]
    rfl

theorem lift (m : L.Measures) {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) [A.dz.IsHaarMeasure] (hD : IsClosed (domain A.Z : Set B))
    (b : C_c(L.Domain, ℂ)) (hb : Regular L hV (CentralLift.project m.dz L.character b)) :
    ∃ (f : B → ℂ) (hf : IsAdelicTestFunction F G f), CentralFibre.project A.Z A.dz A.ζ
      (raw hf) = extend L.V A.Z L.K A.ζ (CentralLift.project m.dz L.character b) := by
  have := m.lc
  have hp := CentralLift.project_mem L.closed_centre m.dz L.character L.continuous_character b
  have he := extend_mem L.V A.Z L.K A.ζ L.compact L.isOpen L.unramified A.central A.closed L.split hp
  exact Slices.lift A hd hG hD he (slices L hV hb he.1)

end LevelRegularity

namespace KernelRank.Factors

variable [LocallyOfFiniteType G.X.hom] {L}

/-- The mixed-kernel lifting hypothesis follows from two regularity checks at the level. -/
theorem of_regular (P : ∀ v : L.V, Factors (PlaceGroupPoints F G v.val))
    (hV : ∀ v, Sum.inl v ∈ L.V)
    (hK : ∀ (k : A.D.K) v, AdelicGroupPoints.atPlace F G (Sum.inl v) (ofInfinite F G k.val) ∈
      (P ⟨Sum.inl v, hV v⟩).H)
    (m : L.Measures) {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom)
    (hG : IsConnectedReductive G) [A.dz.IsHaarMeasure] (hD : IsClosed (domain A.Z : Set B))
    (hinv : m.dg.IsInvInvariant)
    (hadm : ∀ π : L.Unitary.{0}, IsAdmissibleGKModule
      (linearRepresentation ((UnitaryOrbit.action π.val.model).comp (subgroup P).subtype)))
    (h : ∀ (j : Index P) (b : C_c(L.Domain, ℂ)), LevelRegularity.Regular L hV
      (CentralLift.project m.dz L.character (outerProduct m (pure m (outer P j)) b))) :
    Realization m P :=
  realize P hV hK m hd hinv hadm fun j b => LevelRegularity.lift L hV m hd hG hD _ (h j b)

end KernelRank.Factors
end Langlands.Stabilization.Ordinary.Spectral
