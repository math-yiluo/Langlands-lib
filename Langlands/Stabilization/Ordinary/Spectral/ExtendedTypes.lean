import Langlands.Stabilization.Ordinary.Spectral.AveragedLift
import Langlands.Stabilization.Ordinary.Spectral.ProjectedTypes
import Langlands.Stabilization.Ordinary.Spectral.LevelTranslations
import Langlands.Global.AdelicSubgroupUnimodularityProof

/-! Transport the finite compact coefficient bounds through adelic extension. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 160000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions Langlands.TraceFormula.Ordinary
open Langlands.Archimedean Langlands.RealReductive Langlands.FiniteVectors

namespace Langlands.Stabilization.Ordinary.Spectral.KernelRank.Factors

open CentralFibre CentralDatum.Level CompactReproduction
attribute [local instance] CentralDatum.invariant CentralDatum.finite

variable {F : Type} [Field F] [NumberField F] {B : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine B.X.left] {A : CentralDatum F B} {L : A.Level}

private theorem extend_right (z : L.Domain) (f : L.Domain → ℂ) (x : domain A.Z) :
    extend L.V A.Z L.K A.ζ (fun y => f (y * z)) x =
      extend L.V A.Z L.K A.ζ f (x * levelInclusion L z) := by
  have ha : awayPart F B L.V (levelInclusion L z).val = 1 := by
    apply Subtype.ext
    change (ofPlaces F B L.V (atPlaces F B L.V (ofPlaces F B L.V z.val)))⁻¹ *
      ofPlaces F B L.V z.val = 1
    rw [atPlaces_ofPlaces, inv_mul_cancel]
  have he := congrArg Prod.snd ((placesDecomposition F B L.V).symm.map_mul
    x.val (levelInclusion L z).val)
  change awayPart F B L.V (x * levelInclusion L z).val =
    awayPart F B L.V x.val * awayPart F B L.V (levelInclusion L z).val at he
  rw [ha, mul_one] at he
  rw [extend_apply, extend_apply, he]
  congr 1
  change _ = extendByZero (localDomain L.V A.Z) f
    (atPlaces F B L.V (x.val * ofPlaces F B L.V z.val))
  rw [map_mul, atPlaces_ofPlaces]
  by_cases hx : atPlaces F B L.V x.val ∈ localDomain L.V A.Z
  · rw [extendByZero_of_mem _ hx, extendByZero_of_mem _ (Subgroup.mul_mem _ hx z.property)]
    rfl
  · rw [extendByZero_of_notMem _ hx, extendByZero_of_notMem _
      (mt ((localDomain L.V A.Z).mul_mem_cancel_right z.property).mp hx)]

private theorem extend_bound {I : Type*} (W : Submodule ℂ (I → ℂ)) (p : I → L.Domain → ℂ)
    (h : ∀ x, (fun k => p k x) ∈ W) (x : domain A.Z) :
    (fun k => extend L.V A.Z L.K A.ζ (p k) x) ∈ W := by
  simp_rw [extend_apply]
  by_cases hx : atPlaces F B L.V x.val ∈ localDomain L.V A.Z
  · simp_rw [extendByZero_of_mem _ hx, mul_comm (p _ _)]
    exact W.smul_mem (awayUnit L.K (awayCenter L.V A.Z) (A.ζ.comp (awayInclusion L.V A.Z))
      (awayPart F B L.V x.val)) (h ⟨_, hx⟩)
  · simp_rw [extendByZero_of_notMem _ hx, zero_mul]
    exact W.zero_mem

variable [LocallyOfFiniteType B.X.hom] (P : ∀ v : L.V, Factors (PlaceGroupPoints F B v.val))
    (hV : ∀ v, Sum.inl v ∈ L.V)
    (hK : ∀ (k : A.D.K) v, AdelicGroupPoints.atPlace F B (Sum.inl v) (ofInfinite F B k.val) ∈
      (P ⟨Sum.inl v, hV v⟩).H)

omit [LocallyOfFiniteType B.X.hom] in
include hV in
private theorem supported_rotation (k : A.D.K) :
    ofPlaces F B L.V (atPlaces F B L.V (ofInfinite F B k.val)) = ofInfinite F B k.val := by
  apply ext_atPlace F B
  intro v
  by_cases hv : v ∈ L.V
  · exact atPlace_ofPlaces F B L.V ⟨v,hv⟩ _
  rw [atPlace_ofPlaces_of_notMem F B L.V hv]
  cases v with
  | inl w => exact (hv (hV w)).elim
  | inr w => rw [atPlace_inr_ofInfinite]

/-- Restrict an archimedean compact rotation to the local height domain. -/
def rotationAtLevel (P : ∀ v : L.V, Factors (PlaceGroupPoints F B v.val))
    (hV : ∀ v, Sum.inl v ∈ L.V)
    (hK : ∀ (k : A.D.K) v, AdelicGroupPoints.atPlace F B (Sum.inl v) (ofInfinite F B k.val) ∈
      (P ⟨Sum.inl v, hV v⟩).H) : A.D.K →* subgroup P where
  toFun k := ⟨⟨atPlaces F B L.V (ofInfinite F B k.val), by
    change ofPlaces F B L.V (atPlaces F B L.V (ofInfinite F B k.val)) ∈ domain A.Z
    rw [supported_rotation (L := L) hV k]
    exact (ofNormOne A.Z (rotation A k)).property⟩, by
      rintro ⟨v,hv⟩
      cases v with
      | inl w => exact hK k w
      | inr w =>
        change AdelicGroupPoints.atPlace F B (Sum.inr w) (ofInfinite F B k.val) ∈ _
        rw [atPlace_inr_ofInfinite]
        exact Subgroup.one_mem _⟩
  map_one' := Subtype.ext (Subtype.ext (by
    change atPlaces F B L.V (ofInfinite F B 1) = 1
    rw [map_one, map_one]))
  map_mul' k l := Subtype.ext (Subtype.ext (by
    change atPlaces F B L.V (ofInfinite F B (k.val * l.val)) =
      atPlaces F B L.V (ofInfinite F B k.val) * atPlaces F B L.V (ofInfinite F B l.val)
    rw [map_mul, map_mul]))

include hK in
theorem extended_bound (m : L.Measures) (j : Index P) :
    ∃ W : Submodule ℂ (A.D.K → ℂ), W.FG ∧
      ∀ (b : C_c(L.Domain, ℂ)) (x : normOneSubgroup F B),
        let p := CentralLift.project m.dz L.character (outerProduct m (pure m (outer P j)) b)
        let q := extend L.V A.Z L.K A.ζ p
        (fun k => q (ofNormOne A.Z ((rotation A k)⁻¹ * x))) ∈ W ∧
        (fun k => q (ofNormOne A.Z (x * rotation A k))) ∈ W := by
  let i := rotationAtLevel P hV hK
  have hi (k : A.D.K) : ofNormOne A.Z (rotation A k) = levelInclusion L (i k).val :=
    Subtype.ext (supported_rotation (L := L) hV k).symm
  obtain ⟨V, hv, ht⟩ := projected_bound m P j
  refine ⟨V.map (LinearMap.funLeft ℂ ℂ i), hv.map _, ?_⟩
  intro b x p q
  constructor
  · dsimp only [q]
    simp_rw [map_mul, map_inv, hi, ← map_inv (levelInclusion L),
      ← LevelTranslations.extend_translate]
    exact extend_bound (L := L) (V.map (LinearMap.funLeft ℂ ℂ i))
      (fun k y => p ((i k).val⁻¹ * y)) (fun y => ⟨_, (ht b y).1, rfl⟩) (ofNormOne A.Z x)
  · dsimp only [q]
    simp_rw [map_mul, hi, ← extend_right]
    exact extend_bound (L := L) (V.map (LinearMap.funLeft ℂ ℂ i))
      (fun k y => p (y * (i k).val)) (fun y => ⟨_, (ht b y).2, rfl⟩) (ofNormOne A.Z x)

include hK in
/-- In the mixed-kernel realization one can supply smooth adelic lifts
without checking either compact finiteness condition on them. -/
theorem realize (m : L.Measures) {d : ℕ} (hd : SmoothOfRelativeDimension d B.X.hom)
    (hinv : m.dg.IsInvInvariant)
    (hadm : ∀ π : L.Unitary.{0}, IsAdmissibleGKModule
      (linearRepresentation ((UnitaryOrbit.action π.val.model).comp (subgroup P).subtype)))
    (hlift : ∀ (j : Index P) (b : C_c(L.Domain, ℂ)),
      ∃ (f : AdelicGroupPoints F B → ℂ) (hf : IsAdelicTestFunction F B f),
        CentralFibre.project A.Z A.dz A.ζ (raw hf) = extend L.V A.Z L.K A.ζ
          (CentralLift.project m.dz L.character (outerProduct m (pure m (outer P j)) b))) :
    Realization m P := by
  refine ⟨hinv, hadm, ?_⟩
  intro j b
  obtain ⟨f, hf, he⟩ := hlift j b
  obtain ⟨W, hw, hp⟩ := extended_bound P hV hK m j
  rw [← he]
  apply averaged_lift A hd hf W hw
  intro x
  have h (y : normOneSubgroup F B) := congrFun he (ofNormOne A.Z y)
  simp only [project_normOne] at h
  simp_rw [CentralDatum.onKernel, h]
  exact hp b x

end Langlands.Stabilization.Ordinary.Spectral.KernelRank.Factors
