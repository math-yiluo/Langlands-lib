import Langlands.Covering.KazhdanPatterson.KPCompactUnitTransfer
import Langlands.Covering.KazhdanPatterson.KPTraceTameUnitMatch
import Langlands.Covering.KazhdanPatterson.KPTraceUnitTests
import Langlands.Covering.KazhdanPatterson.KPJointAdelicTest

/-! # Finite factors for the joint adelic test -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Global GlobalClassFieldTheory.Reciprocity KTheory IsDedekindDomain Filter
open NumberField hiding FinitePlace InfinitePlace
open GeneralLinear.Iwasawa (diagonalUnits)
open HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection sectionMap inl_mul_sectionMap)
open private map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ 2 c)
local notation "Fv" => fun v => (HeightOneSpectrum.adicAbv K v).Completion
local notation "L" => fun v => GeneralLinear 2 ((Fv) v)
local notation "σ" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "τ" => fun v => C.datum.localCocycle (.inl v)
local notation "ε" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "j" => fun v => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "e" => fun v => kpFinitePlaceCoefficientEquiv hζ v
local notation "H" => fun v => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "κ" => fun v => WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v 0 C.hc C.ρ

section Local
variable (v : FinitePlace K)
local notation "w" => (Sum.inl v : KTheory.NumberFieldPlace K)
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin 2) (kpNumberFieldIntegralRings w)

private theorem coefficient_eq (a : rootsOfUnity n K) :
    ((ε) v).val ((e) v a) = C.ε.val a := by
  simp only [kpFinitePlaceCoefficientCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

private theorem compactCoordinate (hv : w ∈ kpNumberFieldTamePlaces (K := K) n)
    (z : ((τ) v).Extension) (hz : z.right ∈ I)
    (hp : projection ((σ) v) ((j) v z) ∈ (C.tameSplit v hv).base) :
    (j) v z * ((C.tameSplit v hv).lift ⟨_,hp⟩)⁻¹ = inl ((σ) v) ((e) v z.left) := by
  let D := C.tameSplit v hv
  let T := (j) v
  have hproj : projection ((σ) v) (T z) = z.right :=
    WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v z
  let k : D.base := ⟨_, hp⟩
  have hs : sectionMap ((τ) v) z.right ∈ C.datum.liftedLevel w := by
    rw [C.datum.mem_liftedLevel_iff, adelicTameLinearLevel, ite_eq_left hv]
    exact ⟨rfl,hz⟩
  have hlev : T (sectionMap ((τ) v) z.right) ∈ D.lift.range := by
    apply (C.traceLocalEquiv_level v hv _).mp
    change T.symm (T _) ∈ _
    rwa [T.symm_apply_apply]
  obtain ⟨b, hb'⟩ := hlev
  have hbk : b = k := Subtype.ext (by
    rw [← D.projects, hb']
    exact (WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v _).trans hproj.symm)
  subst b
  rw [hb', ← map_inv, ← map_mul]
  have hh : z * (sectionMap ((τ) v) z.right)⁻¹ = inl ((τ) v) z.left :=
    eq_mul_inv_iff_mul_eq.mpr (inl_mul_sectionMap _ z) |>.symm
  rw [hh]
  exact map_inl C v _

/-- Pulling the compact covered unit back to the adelic local factor gives the tail unit. -/
theorem kpJointCompactUnit_eq (hv : w ∈ kpNumberFieldTamePlaces (K := K) n) :
    kpTraceTailUnit C.datum C.ε.val w ∘ ((j) v).symm =
      kpCoveredIntegralUnitFunction ((σ) v) (C.tameSplit v hv) ((ε) v).val := by
  let D := C.tameSplit v hv
  let T := (j) v
  have hb : D.base.toSubgroup = I := by
    rw [kpNumberFieldIntegralRings_finite_eq v]
    exact (C.tameSplit_normalized v hv).1
  funext x
  obtain ⟨z, rfl⟩ := T.surjective x
  have hproj : projection ((σ) v) (T z) = z.right :=
    WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs v z
  change kpTraceTailUnit C.datum C.ε.val w (T.symm (T z)) =
    kpCoveredIntegralUnitFunction ((σ) v) D ((ε) v).val (T z)
  rw [T.symm_apply_apply, kpCoveredIntegralUnitFunction]
  by_cases hz : z.right ∈ I
  · have hp : projection ((σ) v) (T z) ∈ D.base := by
      change projection ((σ) v) (T z) ∈ D.base.toSubgroup
      rwa [hb, hproj]
    let k : D.base := ⟨_, hp⟩
    have he := compactCoordinate C v hv z hz hp
    rw [dite_eq_left hp, kpTraceTailUnit, ite_eq_left hz]
    change _ = (((((ε) v).val (T z * (D.lift k)⁻¹).left)⁻¹ : ℂˣ) : ℂ)
    rw [he, ← coefficient_eq C v z.left]
    rfl
  · have hp : projection ((σ) v) (T z) ∉ D.base := by
      change projection ((σ) v) (T z) ∉ D.base.toSubgroup
      rwa [hb, hproj]
    rw [dite_eq_right hp, kpTraceTailUnit, ite_eq_right hz]

theorem kpJointCompactUnit_match (hu : C.kpTraceTameUnitTransfer)
    (hv : w ∈ kpNumberFieldTamePlaces (K := K) n) :
    kpTraceFiniteMatch C v (kpTraceLinearTailUnit w) (kpTraceTailUnit C.datum C.ε.val w) := by
  have hσ (a b : Fin 2 → ((Fv) v)ˣ) : (σ) v (diagonalUnits a, diagonalUnits b) =
      torusPairing ((H) v) c a b := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b
  have hlin : kpTraceLinearTailUnit (r := 2) w = kpIntegralUnitFunction (F := (Fv) v) := by
    funext x
    change (if x ∈ I then (1 : ℂ) else 0) = _
    rw [kpNumberFieldIntegralRings_finite_eq v]
    rfl
  intro x hx
  rw [kpJointCompactUnit_eq C v hv, hlin]
  exact kpCompactUnitTransfer (r := 1) (kpFinitePlace_natCast_ne_zero v) (kpFinitePlace_rootsOfUnity_pow v)
    ((H) v) c (C.hc w) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    hσ (C.tameSplit v hv) (C.tameSplit_normalized v hv) ((ε) v) (hu v hv) x hx
end Local

variable (V : Finset (FinitePlace K))
  (f : ∀ v : V, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
  (u : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension → ℂ)

/-- Extend the ordinary finite tests by integral subgroup indicators. -/
def kpJointFiniteLinear (v : FinitePlace K) : (L) v → ℂ :=
  if hv : v ∈ V then f ⟨v,hv⟩ else kpTraceLinearTailUnit (.inl v)

/-- Transport the selected finite tests to local cover coordinates and insert the tail units. -/
def kpJointFiniteCover (v : FinitePlace K) : ((τ) v).Extension → ℂ :=
  if hv : v ∈ V then u ⟨v,hv⟩ ∘ (j) v else kpTraceTailUnit C.datum C.ε.val (.inl v)

theorem kpJointFiniteData_of_selected (hu : C.kpTraceTameUnitTransfer)
    (hv : ∀ v : {v // v ∉ V}, (Sum.inl v.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (hm : ∀ v : V, IsAntiGenuine (inl ((σ) v.val)) ((ε) v.val).val (u v) ∧
      KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v.val) ((κ) v.val) ((H) v.val) c (f v) (u v)) :
    kpJointFiniteData C (kpJointFiniteLinear V f) (kpJointFiniteCover C V u) := by
  refine ⟨?_,?_,?_⟩
  · intro v
    by_cases h : v ∈ V
    · rw [kpJointFiniteLinear, dite_eq_left h, kpJointFiniteCover, dite_eq_left h]
      intro x hx
      rw [Function.comp_assoc, MulEquiv.self_comp_symm, Function.comp_id]
      exact (hm ⟨v,h⟩).2 x hx
    · rw [kpJointFiniteLinear, dite_eq_right h, kpJointFiniteCover, dite_eq_right h]
      exact kpJointCompactUnit_match C v hu (hv ⟨v,h⟩)
  · intro v a x
    by_cases h : v ∈ V
    · have he : (j) v (inl ((τ) v) a) = inl ((σ) v) ((e) v a) := map_inl C v a
      rw [kpJointFiniteCover, dite_eq_left h, Function.comp_apply, map_mul, he, (hm ⟨v,h⟩).1,
        coefficient_eq C v, MonoidHom.inv_apply, Function.comp_apply]
    · rw [kpJointFiniteCover, dite_eq_right h]
      exact kpTraceTailUnit_genuine C.datum C.ε.val _ _ _
  · filter_upwards [V.finite_toSet.eventually_cofinite_notMem] with v h
    change v ∉ V at h
    rw [kpJointFiniteLinear, dite_eq_right h, kpJointFiniteCover, dite_eq_right h]
    exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

end Langlands.KazhdanPatterson
