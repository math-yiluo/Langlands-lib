import Langlands.BaseChange.Unitary.SimilitudePointwiseOrbitalDisintegration
import Langlands.BaseChange.Unitary.SimilitudeFibreProductSummationProof
import Langlands.BaseChange.Unitary.SimilitudeFiniteFibreParametrizationProof
import Langlands.BaseChange.Unitary.SimilitudeLocalFibreSums
import Langlands.BaseChange.Unitary.SimilitudeAdelicClassInvariance

/-! From orbital products to adelic stable disintegration. -/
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

set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types true
set_option backward.isDefEq.respectTransparency true

open Filter

private theorem empty_sum {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z]
    [MeasurableSpace Z] [BorelSpace Z] {α : Z →* Z} {mu : Measure Z}
    (m : SimilitudeLocalOrbitalMeasures α mu) (f : Z → ℂ) {p : Z → Prop} (hp : ¬∃ z, p z) :
    ∃ b : SimilitudeStableOrbitalSum α mu f p, b.measures = m ∧ b.value = 0 := by
  let r : SimilitudeFibreRepresentatives α (fun z => p z ∧ m.value f z ≠ 0) :=
    ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
      fun z hz => (hp ⟨z, hz.1⟩).elim⟩
  refine ⟨⟨m, fun z hz => (hp ⟨z, hz⟩).elim, fun z _ hz => (hp ⟨z, hz⟩).elim, r⟩, rfl, ?_⟩
  exact Finset.sum_of_isEmpty _

private theorem product_split {V : Type} [DecidableEq V] (R : Finset V) (w : V) (hw : w ∈ R)
    (a b : V → ℂ) (he : ∀ v ≠ w, a v = b v) (l : ℕ) (C C' u z : ℂ)
    (hc : C' = C / l) (hu : u = C * ∏ v ∈ R, a v) (hz : z = C' * ∏ v ∈ R, b v) :
    let r := C * ∏ v ∈ R.erase w, a v
    u = r * a w ∧ z = (r / l) * b w ∧ (r ≠ 0 ↔ C ≠ 0 ∧ ∀ v ∈ R.erase w, a v ≠ 0) := by
  have hab : ∏ v ∈ R.erase w, a v = ∏ v ∈ R.erase w, b v :=
    Finset.prod_congr rfl fun v hv => he v (Finset.mem_erase.mp hv).1
  dsimp only
  rw [hu, hz, hc, ← Finset.prod_erase_mul _ a hw, ← Finset.prod_erase_mul _ b hw, ← hab,
    ← mul_assoc, ← mul_assoc, div_mul_eq_mul_div₀]
  simp only [true_and, ne_eq, mul_eq_zero, not_or, Finset.prod_ne_zero_iff]

section Orbit

variable {k : Type} [Field k] [NumberField k] {J : GroupScheme (Spec (CommRingCat.of k))}

private theorem closed_base (x : normOneSubgroup k J)
    (hc : IsClosed (TwistedOrbit (adelicAut k (1 : Aut J)) x.val))
    (hd : ∀ z : normOneSubgroup k J, IsTwistedConjugate ⊤ (MonoidHom.id _) x z ↔
      ∀ v, IsTwistedConjugate ⊤ (MonoidHom.id _) (atPlace k J v x) (atPlace k J v z)) :
    IsClosed (TwistedOrbit (ContinuousMulEquiv.refl _) x) := by
  convert hc.preimage (continuous_subtype_val (p := fun z => z ∈ normOneSubgroup k J)) using 1
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.val, ?_⟩
    dsimp only
    rw [twistedConj_apply, adelicAut_one_apply]
    rfl
  · rintro ⟨u, hu⟩
    obtain ⟨w, _, hw⟩ := (hd z).mpr (fun v => by
      refine ⟨atPlace k J v u, trivial, ?_⟩
      dsimp only at hu
      rw [twistedConj_apply, adelicAut_one_apply] at hu
      simpa only [map_mul, map_inv, twistedConj_apply, MonoidHom.id_apply] using
        congrArg (atPlace k J v) hu)
    exact ⟨w, hw⟩

private theorem project_twist (τ : Aut J) {x z : AdelicGroupPoints k J}
    (h : IsTwistedConjugate ⊤ (adelicAut k τ).toMonoidHom x z) (v : Place k) :
    IsTwistedConjugate ⊤ (J.affinePointsTarget τ.asIso.hom (placeCompletion k v))
      (atPlace k J v x) (atPlace k J v z) := by
  obtain ⟨u, _, hu⟩ := h
  refine ⟨atPlace k J v u, trivial, ?_⟩
  change u⁻¹ * x * adelicAut k τ u = z at hu
  simpa only [twistedConj_apply, map_mul, map_inv, adelicAut_apply, atPlace_map] using
    congrArg (atPlace k J v) hu

private theorem closed_upper (τ : Aut J) (x : normOneSubgroup k J)
    (hc : IsClosed (TwistedOrbit (adelicAut k τ) x.val))
    (hd : ∀ z : normOneSubgroup k J, IsTwistedConjugate ⊤ (normOneAut k τ).toMonoidHom x z ↔
      ∀ v, IsTwistedConjugate ⊤ (J.affinePointsTarget τ.asIso.hom (placeCompletion k v))
        (atPlace k J v x) (atPlace k J v z)) : IsClosed (TwistedOrbit (normOneAut k τ) x) := by
  convert hc.preimage (continuous_subtype_val (p := fun z => z ∈ normOneSubgroup k J)) using 1
  ext z
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u.val, rfl⟩
  · rintro ⟨u, hu⟩
    obtain ⟨w, _, hw⟩ := (hd z).mpr (project_twist τ ⟨u, trivial, hu⟩)
    exact ⟨w, hw⟩

end Orbit
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B] {n l : ℕ}
  (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "iG" => Langlands.Shimura.AlgebraInvolution.SchemeModel.scalarTorus D.basis s
local notation "iH" => restrictedScalarTorus D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "Γ₁" => rationalNormOneSubgroup k G
local notation "Γσ" => rationalNormOneSubgroup k H
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "baseFibre[" g ", " x "]" => IsSimilitudeAdelicStableClass (k := k) g (x : X)
local notation "upperFibre[" g ", " y "]" => IsSimilitudeAdelicNormClass (k := k) j τ l g (y : Y)

private local instance : IsAffine (H).X.left := by
  let := AffineWeil.unitBaseChange_isAffine k L G
  exact Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_isAffine k L
    (AffineWeil.unitBaseChange k L G).X
private local instance : LocallyOfFiniteType (H).X.hom :=
  let _ := AffineWeil.unitBaseChange_isAffine k L G
  let _ := AffineWeil.unitBaseChange_locallyOfFiniteType k L G
  Langlands.AlgebraicGeometry.PointTopology.affineWeilRestriction_locallyOfFiniteType k L
    (AffineWeil.unitBaseChange k L G).X

/-- The stable sums follow by summing the pointwise identities over finite lists.
An empty twisted fibre forces vanishing on the ordinary side under full matching. -/
theorem similitudeOrbitalDisintegrationOfPointwise : SimilitudeOrbitalDisintegrationOfPointwise D := by
  intro h d d' S U W f φ away t c hdiag hreal F Φ
  have hAA := h d d' S U W f φ away t c hdiag hreal
  refine hAA.elim fun A hA₀ => hA₀.elim fun A' ht => ?_
  refine Exists.intro A ?_
  with_reducible refine Exists.intro A' ?_
  intro g hg
  -- Project the hypotheses directly to avoid reducing the underlying Weil restriction.
  have hpoint := ht g hg
  have hA := hpoint.1
  have hA' := hpoint.2.1
  have hI := hpoint.2.2.1
  have hI' := hpoint.2.2.2.1
  have hP := hpoint.2.2.2.2.1
  have hP' := hpoint.2.2.2.2.2
  have hn := similitudeFiniteNormalization D d t g hg
  refine hn.elim fun a h₀ => h₀.elim fun b h₁ => h₁.elim fun R₀ hh => ?_
  have hS := hh.1
  have hnorm := hh.2
  have horbits := similitudeFibreOrbitLocalGlobal D S U W f φ away t g hg
  have hc := horbits.1
  have hc' := horbits.2
  have hproducts := similitudeFiniteFibreParametrization D S U W f φ away t c g hg
  have hp := hproducts.1
  have hp' := hproducts.2
  let gAt := fun v : Langlands.Global.FinitePlace k => atPlace k G (.inr v) (rational k G g)
  let L₁ := fun v => (t.baseMeasures v).value (f.atFinite v)
  let L₂ := fun v => (t.twistedMeasures v).value (φ.atFinite v)
  -- First sum the ordinary fibre independently of the existence of an adelic norm.
  have hbase := similitudeFibreProductSummation k G U f iG d
    (ContinuousMulEquiv.refl X) (fun _ => MonoidHom.id _) (fun x => baseFibre[g, x])
    (fun v => SimilitudeStablyConjugate (gAt v)) (rationalNormOne k G g) hp
    (fun _ _ => isSimilitudeAdelicStableClass_of_conjugate g)
    (fun x hx => closed_base x (hc x hx).1 (hc x hx).2) a A hI
  refine hbase.1.elim fun u hu => ?_
  have hsum := hbase.2
  have hτ : (τ) ^ l = 1 := by
    rw [← unitGaloisAutHom_apply, ← _root_.map_pow, D.cyclic.pow_eq_one, _root_.map_one]
  have hSum := similitudeFibreProductSummation
  unfold SimilitudeFibreProductSummation at hSum
  with_reducible
    have hupper (y : Y) (hy : upperFibre[g, y]) := hSum k H W φ iH d'
      (normOneAut k τ) (fun v => (H).affinePointsTarget (τ).asIso.hom (placeCompletion k (.inr v)))
      (fun z => upperFibre[g, z]) (fun v => IsSimilitudeStableNorm j τ l (gAt v)) y (hp' y hy)
      (fun _ _ => isSimilitudeAdelicNormClass_of_twistedConjugate j τ l hτ g)
      (fun z hz => closed_upper τ z (hc' z hz).1 (hc' z hz).2) b A'
      (fun z w hz hw hzw => hI' z w hz hw (by
        unfold SimilitudeSameAwayFromStabilizer
        exact fun v _ => ((hc' z hz).2 w).mp hzw v))
  refine Exists.intro u ?_
  by_cases hex : ∃ y : Y, upperFibre[g, y]
  · refine hex.elim fun y₀ hy₀ => ?_
    refine (hupper y₀ hy₀).1.elim fun z hz => ?_
    with_reducible refine ⟨z, ?_, hz, hA, hA', hI', ?_, ?_⟩
    · exact hu
    rotate_left
    · exact fun _ hn => (hn ⟨y₀, hy₀⟩).elim
    intro y hy
    -- A common enlargement works for both sums and for the individual products.
    have hboth := ((eventually_ge_atTop R₀).and (hsum.and ((hupper y hy).2.and (hP' y hy)))).exists
    refine hboth.elim fun R hR => ?_
    have h₁ := hR.2.1
    have h₂ := hR.2.2.1
    refine hR.2.2.2.elim fun m h3 => h3.elim fun m' h4 => h4.elim fun r h5 => h5.elim fun e h6 => ?_
    have hr := h6.1
    have he := h6.2.1
    have hm := h6.2.2.1
    have hC := h6.2.2.2.1
    have ho := h6.2.2.2.2.1
    have hw := h6.2.2.2.2.2
    refine (hnorm R hR.1).elim fun t' h7 => ?_
    have hsame := h7.1
    have heq := h7.2.1
    have hone := h7.2.2
    have hs : S ⊆ R := hS.trans hR.1
    unfold SimilitudePrescribedOrbitalFactorization
    with_reducible refine ⟨m, m', r, ?_⟩
    refine Exists.intro e ?_
    with_reducible refine ⟨R, t', a, b, ?_, ?_, ?_, ?_, hs, hsame, heq, hone, ?_⟩
    · exact hr
    · exact he
    · exact hm
    · exact hC
    unfold SimilitudeOrbitalProduct at ho hw
    refine product_split R D.v₀ (hs t.retained.1) _ _ heq l _ _ _ _ hC ?_ ?_
    · refine (h₁ u hu _ L₁ ho).trans (congrArg (_ * ·) (Finset.prod_congr rfl ?_))
      intro v hv
      rw [(hsame v hv).1]
    · with_reducible refine (h₂ z hz _ L₂ hw).trans (congrArg (_ * ·) (Finset.prod_congr rfl ?_))
      intro v hv
      rw [(hsame v hv).2]
  · with_reducible refine (empty_sum A' Φ hex).elim fun z hh₀ => ?_
    have hz := hh₀.1
    have hzero := hh₀.2
    with_reducible refine ⟨z, ?_, hz, hA, hA', hI', ?_, fun ha _ => ⟨?_, hzero⟩⟩
    · exact hu
    · exact fun y hy => (hex ⟨y, hy⟩).elim
    -- Under full matching a missing local norm forces one ordinary factor to vanish.
    have hno := mt ((similitudeNormFibreExistence D S U W f φ away t g hg).2 c).mpr hex
    obtain ⟨v, hv⟩ := not_forall.mp hno
    have hmatch := t.matching v
    simp only [ha, true_or, decide_true] at hmatch
    have hlocal := hmatch.sum_eq D.generator D.cyclic.pow_eq_one
      (isSimilitudeRegularAt_of_rational g iG D.v₁ v hg) (a v) (b v)
    have hv0 : (∑ i, L₁ v ((a v).point i)) = 0 := hlocal.trans
      (Finset.sum_eq_zero fun i _ => (hv ⟨_, (b v).mem_fibre i⟩).elim)
    obtain ⟨R, hR, h₁, C, hC⟩ :=
      ((eventually_ge_atTop ({v} : Finset _)).and (hsum.and hP)).exists
    refine (h₁ u hu C L₁ hC).trans ?_
    rw [Finset.prod_eq_zero (hR (Finset.mem_singleton_self v)) hv0, mul_zero]

end Langlands.BaseChange.Unitary
