import Langlands.BaseChange.Unitary.SimilitudeAdelicOrbitalInvariance
import Langlands.BaseChange.Unitary.SimilitudeAdelicCentralizerComparisonProof
import Langlands.BaseChange.Unitary.SimilitudeFibreOrbitLocalGlobalProof
import Langlands.BaseChange.Unitary.SimilitudeFibreLevelUniquenessProof
import Langlands.BaseChange.Unitary.SimilitudeLocalFibreSums
import Langlands.TraceFormula.FactorizationCuspidalTranslate

/-! # Transport under change of representative and stabilization at a single place -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2200
set_option quotPrecheck false

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open _root_.Algebra
open Langlands.ClassFieldTheory.Global
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical CompactlySupported ENNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency.types true
open Langlands.QuotientIntegration
namespace AdelicCentralizer
open private Separates from Langlands.BaseChange.Unitary.SimilitudeAdelicCentralizerComparisonProof

variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]
  [LocallyOfFiniteType H.X.hom]

local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H

private theorem conjugate_value (j : AdelicGroupPoints k G →* AdelicGroupPoints k H)
    (T : AdelicGroupPoints k H →* AdelicGroupPoints k H) (l : ℕ)
    (hT : ∀ a, (⇑T)^[l] a = a) (θ : Y →* Y) (hθ : Continuous θ)
    (ht : ∀ a : Y, (θ a).val = T a.val) (x : X)
    (muT : Measure (twistedCentralizer (MonoidHom.id _) x))
    (m : SimilitudeLocalOrbitalMeasures θ Measure.haar) (f : Y → ℂ) (u v : Y)
    (hs : Separates (H := H) (j x.val) (similitudeOrderedNorm T l u.val))
    (hu : SimilitudeMeasuredTransport (G := G) (H := H) j T l muT (m.centralizer u))
    (hv : SimilitudeMeasuredTransport (G := G) (H := H) j T l muT (m.centralizer v))
    (h : IsTwistedConjugate ⊤ θ u v) : m.value f u = m.value f v := by
  obtain ⟨q, _, hq⟩ := h
  change twistedConj θ q u = v at hq
  subst v
  obtain ⟨e, hm, _, he⟩ := hu
  obtain ⟨e', hm', _, he'⟩ := hv
  let E := Langlands.BaseChange.twistedCentralizerConj θ u q
  have heq : (e' : _ → _) = E ∘ e := by
    funext z
    apply Subtype.ext
    apply Subtype.ext
    change (e' z).val.val = (E (e z)).val.val
    rw [Langlands.BaseChange.twistedCentralizerConj_apply_coe, Subgroup.coe_mul,
      Subgroup.coe_mul, Subgroup.coe_inv]
    apply hs H
    intro S _ _ _ _ _ F _ c hc
    let b := H.affinePointMap (CommAlgCat.ofHom F)
    have aux (a d : AdelicGroupPoints k H) (ha : c⁻¹ * b a * c = b d) :
        (c * b q.val)⁻¹ * b a * (c * b q.val) = b (q.val⁻¹ * d * q.val) := by
      rw [map_mul, map_mul, map_inv, ← ha, mul_inv_rev]
      simp only [mul_assoc]
    have hn : (twistedConj θ q u).val = twistedConj T q.val u.val := by
      simp only [twistedConj_apply, Subgroup.coe_mul, Subgroup.coe_inv, ht]
    exact (he' F (c * b q.val) (by
      dsimp only
      rw [hn, similitudeOrderedNorm_twistedConj T l _ _ (hT _)]
      exact aux _ _ hc) z).symm.trans (aux _ _ (he F c hc z))
  have hmu : m.centralizer (twistedConj θ q u) = Measure.map E (m.centralizer u) := by
    have hE : Measurable (E : _ → _) := E.continuous.measurable
    have heM : Measurable (e : _ → _) := e.continuous.measurable
    rw [← hm', heq, ← Measure.map_map hE heM, hm]
  let := m.haar
  let := m.rightInvariant
  let := m.centralizerHaar (twistedConj θ q u)
  let := m.centralizerRightInvariant u
  let := m.centralizerRightInvariant (twistedConj θ q u)
  have hmap := Langlands.BaseChange.isCompatible_map_twistedConj θ u q
    (m.centralizer u) (m.centralizer (twistedConj θ q u)) Measure.haar hmu _ (m.compatible u)
  have heq := IsCompatible.unique (Langlands.TraceFormula.isClosed_twistedCentralizer θ hθ _)
    (m.compatible (twistedConj θ q u)) hmap
  unfold SimilitudeLocalOrbitalMeasures.value
  rw [heq]
  exact (Langlands.BaseChange.twistedOrbitalIntegral_map_conj θ u q (m.quotient u) f).2.symm

omit [LocallyOfFiniteType H.X.hom] in
private theorem replace_one (v : Langlands.Global.FinitePlace k)
    (y z : AdelicGroupPoints k H) :
    ∃ a : AdelicGroupPoints k H, infinite k H a = infinite k H y ∧
      atPlace k H (.inr v) a = atPlace k H (.inr v) z ∧
      ∀ w : Place k, w ≠ .inr v → atPlace k H w a = atPlace k H w y := by
  let r := atPlace k H (.inr v) z * (atPlace k H (.inr v) y)⁻¹
  refine ⟨ofPlace k H (.inr v) r * y, ?_, ?_, ?_⟩
  · rw [map_mul, infinite_ofPlace_finite, one_mul]
  · rw [map_mul, atPlace_ofPlace_same]; unfold r; rw [inv_mul_cancel_right]
  · intro w hw
    rw [map_mul, atPlace_ofPlace_of_ne k H _ _ hw, one_mul]

private theorem away_value (v : Langlands.Global.FinitePlace k)
    (p : AdelicGroupPoints k H → Prop) (θ : Y →* Y)
    (σ : ∀ w, PlaceGroupPoints k H w →* PlaceGroupPoints k H w)
    (V : Y → ℂ) (L : ∀ w : Langlands.Global.FinitePlace k, PlaceGroupPoints k H (.inr w) → ℂ)
    (y z : Y) (hy : p y)
    (haway : ∀ w : Place k, w ≠ .inr v → IsTwistedConjugate ⊤ (σ w)
      (atPlace k H w y) (atPlace k H w z))
    (hm : ∀ a : AdelicGroupPoints k H, atPlace k H (.inr v) a = atPlace k H (.inr v) z →
      (∀ w : Place k, w ≠ .inr v → atPlace k H w a = atPlace k H w y) → a ∈ Y ∧ p a)
    (hinv : ∀ a : Y, p a → IsTwistedConjugate ⊤ θ a z → V a = V z)
    (hdet : ∀ a : Y, p a → (∀ w, IsTwistedConjugate ⊤ (σ w)
      (atPlace k H w a) (atPlace k H w z)) → IsTwistedConjugate ⊤ θ a z)
    (hl : L v (atPlace k H (.inr v) y) = L v (atPlace k H (.inr v) z))
    (hp : ∃ (R : Finset (Langlands.Global.FinitePlace k)) (C : ℂ), v ∈ R ∧ SimilitudeOrbitalProduct (fun a : Y => p a) y V L R C) :
    V y = V z := by
  obtain ⟨a, hi, he, ha⟩ := replace_one v y.val z.val
  have hw := hm a he ha
  let w : Y := ⟨a, hw.1⟩
  have heq : V w = V z := by
    apply hinv w hw.2
    apply hdet w hw.2
    intro i
    change IsTwistedConjugate _ _ (atPlace k H i a) _
    by_cases h : i = .inr v
    · subst i
      rw [he]
      exact ⟨1, trivial, by simp⟩
    rw [ha i h]
    exact haway i h
  obtain ⟨R, C, hv, hC⟩ := hp
  rw [← heq, hC y hy rfl (fun _ _ => rfl), hC w hw.2 hi (fun i h => ha _ (by
    intro e
    exact h ((Sum.inr.inj e).symm ▸ hv)))]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  change L i _ = L i (atPlace k H (.inr i) a)
  by_cases h : i = v
  · subst i
    rw [he]
    exact hl
  rw [ha _ (fun e => h (Sum.inr.inj e))]

end AdelicCentralizer
open AdelicCentralizer
open private AdelicCentralizer.separates_of_local from Langlands.BaseChange.Unitary.SimilitudeAdelicCentralizerComparisonProof
open private separates_norm from Langlands.BaseChange.Unitary.SimilitudeAdelicCentralizerComparisonProof
set_option backward.isDefEq.respectTransparency true

variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X

private theorem replacement_mem {g : RationalGroupPoints k G} {y z : Y}
    (hy : upperFibre[g, y]) (hz : upperFibre[g, z]) (a : AdelicGroupPoints k H)
    (he : atPlace k H (.inr D.v₁) a = atPlace k H (.inr D.v₁) z)
    (ha : ∀ w : Place k, w ≠ .inr D.v₁ → atPlace k H w a = atPlace k H w y) :
    a ∈ Y ∧ IsSimilitudeAdelicNormClass j τ l g a := by
  have h : IsSimilitudeAdelicNormClass j τ l g a := by
    constructor
    · intro w
      rw [ha _ (by simp)]
      exact hy.1 w
    intro w
    by_cases hw : w = D.v₁
    · subst w
      rw [he]
      exact hz.2 _
    rw [ha _ (fun e => hw (Sum.inr.inj e))]
    exact hy.2 w
  exact ⟨IsSimilitudeAdelicNormClass.mem_normOne D h, h⟩

private theorem stabilizing_value {S : Finset (Langlands.Global.FinitePlace k)}
    {U : SimilitudeTensorLevel k G S} {W : SimilitudeTensorLevel k H S}
    {f : SimilitudeTensorTest k G U} {φ : SimilitudeTensorTest k H W} {b : Bool}
    (t : SimilitudeGlobalFiniteMatch D f φ b) (g : RationalGroupPoints k G)
    (hg : IsSimilitudeOrdinaryTraceRepresentative D (rationalNormOne k G g)) {y z : Y}
    (hy : upperFibre[g, y]) (hz : upperFibre[g, z]) :
    (t.twistedMeasures D.v₁).value (φ.atFinite D.v₁) (atPlace k H (.inr D.v₁) y) =
    (t.twistedMeasures D.v₁).value (φ.atFinite D.v₁) (atPlace k H (.inr D.v₁) z) := by
  have h := t.matching D.v₁ _ (isSimilitudeRegularAt_of_rational g iG D.v₁ D.v₁ hg)
  exact h.2.2.elim fun _ e => e.elim fun _ e' =>
      (e'.2 (decide_eq_true rfl)).2 _ _ (hy.2 _) (hz.2 _)

set_option maxHeartbeats 8500000 in
/-- Use transport for actual conjugates and the local stabilizing identity
for the extra comparison across distinct orbits. -/
theorem similitudeAdelicOrbitalInvariance : SimilitudeAdelicOrbitalInvariance D := by
  intro S U W f φ b t c g hg m m' x p q ho ht
  constructor
  · intro F u w hu hw h
    refine conjugate_value («G» := G) («H» := G) (MonoidHom.id _) (MonoidHom.id _) 1
      (fun _ => rfl) (MonoidHom.id _) continuous_id (fun _ => rfl) x (m.centralizer x)
      m F u w ?_ (ho u hu) (ho w hw) h
    have h1 : similitudeOrderedNorm (MonoidHom.id _) 1 u.val = u.val := by simp [similitudeOrderedNorm]
    rw [h1]
    apply AdelicCentralizer.separates_of_local _ _ _ hu.2
    obtain ⟨a, ha⟩ := isConj_iff.mp ((similitudeInfiniteConjugacy D g).1 u hu)
    exact ⟨a⁻¹, by rw [inv_inv]; exact ha⟩
  intro F
  have hτ : τ ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← map_pow, D.cyclic.pow_eq_one, map_one]
  have hinv (y z : Y) (hy : q y) (hz : q z) (h : IsTwistedConjugate ⊤ θ y z) :
      m'.value F y = m'.value F z := by
    refine conjugate_value («G» := G) («H» := H) (AdelicGroupPoints.map k G H j).toMonoidHom
      (adelicAut k τ).toMonoidHom l ?_ θ (normOneAut k τ).continuous (fun _ => rfl)
      x (m.centralizer x) m' F y z (separates_norm D c g y hy) (ht y hy) (ht z hz) h
    intro a
    change (adelicAut k τ)^[l] a = a
    rw [← adelicAut_pow_apply, hτ, adelicAut_one_apply]
  with_reducible refine ⟨hinv, ?_⟩
  intro y z hy hz haway L₂ hp
  refine away_value («H» := H) D.v₁ (IsSimilitudeAdelicNormClass j τ l g) θ
    (fun w => (H).affinePointsTarget (τ).asIso.hom (placeCompletion k w)) (m'.value F) L₂
    y z hy haway (replacement_mem D hy hz) (fun a ha => hinv a z ha hz) ?_
    (stabilizing_value D t g hg hy hz) hp
  · intro a ha
    exact (((similitudeFibreOrbitLocalGlobal D S U W f φ b t g hg).2 a ha).2 z).mpr


end Langlands.BaseChange.Unitary
