import Langlands.BaseChange.Unitary.SimilitudeMeasuredCentralizers
import Langlands.BaseChange.Unitary.SimilitudeAdelicCentralizerComparisonProof
import Langlands.BaseChange.Unitary.SimilitudeNormParameter
import Langlands.BaseChange.Unitary.SimilitudeStableConjugacyDescent

/-! # Transport of centralizer Haar measures from common rational references -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 3500
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.TraceFormula Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj Classical TensorProduct

namespace Langlands.BaseChange.Unitary
namespace MeasuredCentralizers

private def centralizerInSubgroup {Z : Type} [Group Z] [TopologicalSpace Z]
    (N : Subgroup Z) (T : Z →* Z) (t : N →* N) (ht : ∀ a : N, (t a).val = T a.val) (x : N) :
    twistedCentralizer t x ≃ₜ* N.subgroupOf (twistedCentralizer T x.val) where
  toFun c := ⟨⟨c.val, by
    rw [mem_twistedCentralizer, ← ht]
    exact congrArg Subtype.val ((mem_twistedCentralizer _ _ _).mp c.property)⟩, c.val.property⟩
  invFun c := ⟨⟨c.val.val, c.property⟩, by
    rw [mem_twistedCentralizer]
    apply Subtype.ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, ht]
    exact c.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    |>.subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    |>.subtype_mk _

variable {k : Type} [Field k] [NumberField k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left] [IsAffine H.X.left]

local notation "P" => RationalGroupPoints k G
local notation "X" => normOneSubgroup k G
local notation "Y" => normOneSubgroup k H
local notation "Γ" => rationalNormOneSubgroup k G
local notation "Δ" => rationalNormOneSubgroup k H
local notation "r" => rationalNormOne k G
local notation "C[" z "]" => twistedCentralizer (MonoidHom.id _) z
local notation "m[" T ", " f "]" => GroupScheme.affinePointMap T (CommAlgCat.ofHom f)

omit [IsAffine G.X.left] in
private theorem rational_iff (x : X) : x ∈ Γ ↔ x.val ∈ rationalSubgroup k G := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨u, rfl⟩
  · rintro ⟨u, hu⟩
    exact ⟨u, Subtype.ext hu⟩

variable (j : AdelicGroupPoints k G →* AdelicGroupPoints k H)
  (θ : AdelicGroupPoints k H →* AdelicGroupPoints k H) (l : ℕ)

private theorem restrict (psi : Y →* Y) (hpsi : ∀ a : Y, (psi a).val = θ a.val) (g : P) (y : Y)
    (h : HasSimilitudeAdelicCentralizerComparison (G := G) (H := H) j θ l g y.val)
    (mu : Measure (C[r g])) [mu.IsHaarMeasure] :
    ∃ nu : Measure (twistedCentralizer psi y), nu.IsHaarMeasure ∧
      SimilitudeMeasuredTransport (G := G) (H := H) j θ l mu nu := by
  obtain ⟨e, he, hq, hc⟩ := h
  let a := centralizerInSubgroup X (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) (r g)
  let b := centralizerInSubgroup Y θ psi hpsi y
  let d := Langlands.QuotientIntegration.subgroupContinuousMulEquiv e ((X).subgroupOf (C[(r g).val]))
    ((Y).subgroupOf (twistedCentralizer θ y.val)) (fun p => (he p).symm)
  let E := (a.trans d).trans b.symm
  refine ⟨Measure.map E mu, E.isHaarMeasure_map mu, E, rfl, ?_, ?_⟩
  · intro hy p
    rw [rational_iff, rational_iff]
    exact hq ((rational_iff y).mp hy) (a p).val
  · intro S _ _ f _ c hfc p
    exact hc f c hfc (a p).val

omit [IsAffine G.X.left] in
private theorem exists_extended {g u : P} (hu : SimilitudeStablyConjugate g u)
    {S : Type} [CommRing S] [Algebra k S] (f : Adeles k →ₐ[k] S) :
    let R := AlgebraicClosure k ⊗[k] S
    let F := (Algebra.TensorProduct.includeRight : S →ₐ[k] R).comp f
    ∃ c : G.affinePoints (CommAlgCat.of k R), c⁻¹ * m[G, F] (r g).val * c = m[G, F] (r u).val := by
  intro R F
  let E : AlgebraicClosure k →ₐ[k] R := Algebra.TensorProduct.includeLeft
  have hm (x : P) : m[G, E] (geometricPointMap G x) = m[G, F] (r x).val := by
    change (m[G, E].comp m[G, (Algebra.ofId k (AlgebraicClosure k)).restrictScalars k]) x =
      (m[G, F].comp m[G, Algebra.ofId k (Adeles k)]) x
    rw [← affinePointMap_comp, ← affinePointMap_comp]
    congr 2
    ext
  obtain ⟨c, -, hc⟩ := hu
  refine ⟨m[G, E] c, ?_⟩
  rw [← hm, ← hm, ← map_inv, ← map_mul, ← map_mul]
  exact congrArg m[G, E] hc

private theorem action_trans (i : G ⟶ H)
    (hi : ∀ a, j a = AdelicGroupPoints.map k G H i a) {psi : Y →* Y} {g u : P} {y : Y}
    (hu : SimilitudeStablyConjugate g u)
    {d : C[r g] ≃ₜ* C[r u]} {e : C[r g] ≃ₜ* twistedCentralizer psi y}
    (hd : SimilitudeCentralizerAction (G := G) (H := G) (MonoidHom.id _) (MonoidHom.id _) 1 d)
    (he : SimilitudeCentralizerAction (G := G) (H := H) j θ l e) :
    SimilitudeCentralizerAction (G := G) (H := H) j θ l (d.symm.trans e) := by
  intro S _ _ f _ c hc p
  dsimp only at hc ⊢
  let R := AlgebraicClosure k ⊗[k] S
  let a : S →ₐ[k] R := Algebra.TensorProduct.includeRight
  let F := a.comp f
  let I := G.affinePointsTarget i (CommAlgCat.of k R)
  have hj (x : AdelicGroupPoints k G) : m[H, F] (j x) = I (m[G, F] x) := by
    rw [hi]
    exact DFunLike.congr_fun (G.affinePointsTarget_naturality i (CommAlgCat.ofHom F)) x
  have hcomp (x : AdelicGroupPoints k H) : m[H, a] (m[H, f] x) = m[H, F] x :=
    (DFunLike.congr_fun (H.affinePointMap_comp (CommAlgCat.ofHom f) (CommAlgCat.ofHom a)) x).symm
  have hinj : Function.Injective m[H, a] := by
    intro x z hx
    apply H.affinePointEvaluation_injective
    funext b
    have hz := congrArg (fun w => H.affinePointEvaluation (CommAlgCat.of k R) w b) hx
    rw [affinePointEvaluation_map, affinePointEvaluation_map] at hz
    exact Algebra.TensorProduct.includeRight_injective (B := S) (algebraMap k (AlgebraicClosure k)).injective hz
  obtain ⟨w, hw⟩ := exists_extended hu f
  change w⁻¹ * m[G, F] (r g).val * w = m[G, F] (r u).val at hw
  have hc' : (m[H, a] c)⁻¹ * m[H, F] (j (r u).val) * m[H, a] c =
      m[H, F] (similitudeOrderedNorm θ l y.val) := by
    rw [← hcomp, ← hcomp, ← map_inv, ← map_mul, ← map_mul]
    exact congrArg m[H, a] hc
  have aux (x z : AdelicGroupPoints k G) (h : w⁻¹ * m[G, F] x * w = m[G, F] z) :
      (I w * m[H, a] c)⁻¹ * m[H, F] (j x) * (I w * m[H, a] c) =
      (m[H, a] c)⁻¹ * m[H, F] (j z) * m[H, a] c := by
    rw [hj, hj, ← h, map_mul, map_mul, map_inv, mul_inv_rev]
    simp only [mul_assoc]
  have hp : w⁻¹ * m[G, F] (d.symm p).val.val * w = m[G, F] p.val.val := by
    have h := hd F w (by simpa [similitudeOrderedNorm] using hw) (d.symm p)
    rw [d.apply_symm_apply] at h
    exact h
  apply hinj
  rw [map_mul, map_mul, map_inv, hcomp, hcomp, ← aux _ _ hp]
  exact he F _ ((aux _ _ hw).trans hc') (d.symm p)

private theorem transport_trans (i : G ⟶ H)
    (hi : ∀ a, j a = AdelicGroupPoints.map k G H i a) {psi : Y →* Y} {g u : P} {y : Y}
    (hu : SimilitudeStablyConjugate g u)
    {m : Measure (C[r g])} {mu : Measure (C[r u])} {nu : Measure (twistedCentralizer psi y)}
    (hd : SimilitudeMeasuredTransport (G := G) (H := G) (MonoidHom.id _) (MonoidHom.id _) 1 m mu)
    (he : SimilitudeMeasuredTransport (G := G) (H := H) j θ l m nu) :
    SimilitudeMeasuredTransport (G := G) (H := H) j θ l mu nu := by
  obtain ⟨d, rfl, dq, da⟩ := hd
  obtain ⟨e, rfl, eq, ea⟩ := he
  refine ⟨d.symm.trans e, ?_, ?_, action_trans j θ l i hi hu da ea⟩
  · rw [Measure.map_map (f := ⇑d) (g := ⇑(d.symm.trans e)) (d.symm.trans e).continuous.measurable d.continuous.measurable]
    congr 1
    funext p
    exact congrArg e (d.symm_apply_apply p)
  · intro hy p
    have h := dq ⟨u, rfl⟩ (d.symm p)
    rw [d.apply_symm_apply] at h
    exact h.symm.trans (eq hy (d.symm p))

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

omit [LocallyOfFiniteType G.X.hom] in
private theorem measures (psi : Y →* Y) (hpsi : ∀ a : Y, (psi a).val = θ a.val)
    (hc : Continuous psi) (p : Y → P → Prop)
    (h : ∀ (y : Y) (g : P), p y g →
      HasSimilitudeAdelicCentralizerComparison (G := G) (H := H) j θ l g y.val)
    (m : ∀ g : P, Measure (C[r g])) (hm : ∀ g, (m g).IsHaarMeasure) :
    ∃ nu : ∀ y : Y, Measure (twistedCentralizer psi y),
      (∀ y, (nu y).IsHaarMeasure) ∧ ∀ y, (∃ g, p y g) →
        SimilitudeMeasuredTransport (G := G) (H := H) j θ l (m (Classical.epsilon (p y))) (nu y) := by
  have aux (y : Y) : ∃ nu : Measure (twistedCentralizer psi y),
      nu.IsHaarMeasure ∧ ((∃ g, p y g) →
        SimilitudeMeasuredTransport (G := G) (H := H) j θ l (m (Classical.epsilon (p y))) nu) := by
    have := (isClosed_twistedCentralizer psi hc y).locallyCompactSpace
    by_cases hy : ∃ g, p y g
    · let g := Classical.epsilon (p y)
      have := hm g
      obtain ⟨nu, hn, he⟩ := restrict j θ l psi hpsi g y (h y g (Classical.epsilon_spec hy)) (m g)
      exact ⟨nu, hn, fun _ => he⟩
    · exact ⟨Measure.haar, inferInstance, fun h' => (hy h').elim⟩
  choose nu hn he using aux
  exact ⟨nu, hn, he⟩

omit [LocallyOfFiniteType H.X.hom] in
private theorem based (i : G ⟶ H) (hi : ∀ a, j a = AdelicGroupPoints.map k G H i a)
    (psi : Y →* Y) (v : Langlands.Global.FinitePlace k)
    (p : X → P → Prop) (q : Y → P → Prop)
    (hp : ∀ g u, p (r u) g → IsSimilitudeAdelicStableClass g (r u).val)
    (m : ∀ g : P, Measure (C[r g])) (mu : ∀ x : X, Measure (C[x]))
    (nu : ∀ y : Y, Measure (twistedCentralizer psi y))
    (hm : ∀ x, (∃ g, p x g) → SimilitudeMeasuredTransport (G := G) (H := G)
      (MonoidHom.id _) (MonoidHom.id _) 1 (m (Classical.epsilon (p x))) (mu x))
    (hn : ∀ y, (∃ g, q y g) → SimilitudeMeasuredTransport (G := G) (H := H) j θ l
      (m (Classical.epsilon (q y))) (nu y))
    (u : P) (y : Y) (hu : q y u) (he : p (r u) = q y) :
    SimilitudeMeasuredTransport (G := G) (H := H) j θ l (mu (r u)) (nu y) := by
  have hx : ∃ g, p (r u) g := he.symm ▸ (show ∃ g, q y g from ⟨u, hu⟩)
  have hs := (isSimilitudeAdelicStableClass_rational_iff v _ _).mp
    (hp _ u (Classical.epsilon_spec hx))
  apply transport_trans j θ l i hi hs (hm _ hx)
  rw [show Classical.epsilon (p (r u)) = Classical.epsilon (q y) from congrArg Classical.epsilon he]
  exact hn y ⟨u, hu⟩

private theorem simultaneous (i : G ⟶ H) (hi : ∀ a, j a = AdelicGroupPoints.map k G H i a)
    (psi : Y →* Y) (hpsi : ∀ a : Y, (psi a).val = θ a.val) (hc : Continuous psi)
    (v : Langlands.Global.FinitePlace k) (p : X → P → Prop) (q : Y → P → Prop)
    (hp : ∀ g u, p (r u) g → IsSimilitudeAdelicStableClass g (r u).val)
    (ep : ∀ g x, p x g → p (r g) = p x) (eq : ∀ g y, q y g → p (r g) = q y)
    (ha₀ : ∀ x g, p x g → HasSimilitudeAdelicCentralizerComparison (G := G) (H := G)
      (MonoidHom.id _) (MonoidHom.id _) 1 g x.val)
    (hb₀ : ∀ y g, q y g → HasSimilitudeAdelicCentralizerComparison (G := G) (H := H) j θ l g y.val) :
    ∃ (a : ∀ x : X, Measure (C[x])) (b : ∀ y : Y, Measure (twistedCentralizer psi y)),
      (∀ x, (a x).IsHaarMeasure) ∧ (∀ y, (b y).IsHaarMeasure) ∧ ∀ g : P,
      (∀ x, p x g → SimilitudeMeasuredTransport (G := G) (H := G)
        (MonoidHom.id _) (MonoidHom.id _) 1 (a (r g)) (a x)) ∧
      (∀ y, q y g → SimilitudeMeasuredTransport (G := G) (H := H) j θ l (a (r g)) (b y)) := by
  have cl (g : P) := (isClosed_twistedCentralizer (MonoidHom.id X) continuous_id (r g)).locallyCompactSpace
  let m := fun g : P => (Measure.haar : Measure (twistedCentralizer (MonoidHom.id X) (r g)))
  have hm (g : P) : (m g).IsHaarMeasure := by unfold m; infer_instance
  obtain ⟨a, ha, ea⟩ := measures (G := G) (H := G) (MonoidHom.id _) (MonoidHom.id _) 1
    (MonoidHom.id _) (fun _ => rfl) continuous_id p ha₀ m hm
  obtain ⟨b, hb, eb⟩ := measures (G := G) (H := H) j θ l psi hpsi
    hc q hb₀ m hm
  refine ⟨a, b, ha, hb, ?_⟩
  intro g
  constructor
  · intro x hx
    refine based (G := G) (H := G) (MonoidHom.id _) (MonoidHom.id _) 1 (𝟙 G) ?_
      (MonoidHom.id _) v p p hp m a a ea ea g x hx ?_
    · intro z
      exact (DFunLike.congr_fun (affinePointsTarget_identity (G := G) (CommAlgCat.of k (Adeles k))) z).symm
    · exact ep g x hx
  · intro y hy
    refine based (G := G) (H := H) j θ l i hi psi v p q
      hp m a b ea eb g y hy ?_
    exact eq g y hy

end MeasuredCentralizers
open MeasuredCentralizers
variable {k M L B : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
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
local notation "P" => RationalGroupPoints k G
local notation "r" => rationalNormOne k G
local notation "J" => (AdelicGroupPoints.map k G H j).toMonoidHom
local notation "T" => (adelicAut k τ).toMonoidHom
local notation "rep[" g "]" => IsSimilitudeOrdinaryTraceRepresentative D (r g)
local notation "ord[" x ", " g "]" => IsSimilitudeAdelicStableClass g (x : X).val
local notation "tw[" y ", " g "]" => IsSimilitudeAdelicNormClass j τ l g (y : Y).val

private theorem same_ordinary {x : X} {g : P} (hx : ord[x, g]) (u : P) :
    ord[r g, u] ↔ ord[x, u] := by
  constructor
  · intro h
    exact ⟨fun v => (h.1 v).trans (hx.1 v), fun v => (h.2 v).trans (hx.2 v)⟩
  · intro h
    exact ⟨fun v => (h.1 v).trans (hx.1 v).symm, fun v => (h.2 v).trans (hx.2 v).symm⟩

private theorem same_twisted {y : Y} {g : P} (hy : tw[y, g]) (u : P) :
    ord[r g, u] ↔ tw[y, u] := by
  constructor
  · intro h
    exact ⟨fun v => SimilitudeStablyConjugate.trans (hy.1 v) ((h.1 v).symm.map j),
      fun v => SimilitudeStablyConjugate.trans (hy.2 v) ((h.2 v).symm.map j)⟩
  · intro h
    exact ⟨fun v => (stablyConjugate_weilUnit_iff (L := L) (F := v.Completion) _ _).mp
      ((SimilitudeStablyConjugate.symm (h.1 v)).trans (hy.1 v)),
      fun v => (stablyConjugate_weilUnit_iff (L := L) (F := FiniteCompletion k v) _ _).mp
        ((SimilitudeStablyConjugate.symm (h.2 v)).trans (hy.2 v))⟩

/-- Centralizer measures transported from a common reference in each fibre. -/
theorem similitudeMeasuredCentralizers : SimilitudeMeasuredCentralizers D := by
  intro C
  let p := fun (x : X) (g : P) => rep[g] ∧ ord[x, g]
  let q := fun (y : Y) (g : P) => rep[g] ∧ tw[y, g]
  have h := similitudeAdelicCentralizerComparison D C
  have aux := simultaneous («G» := G) («H» := H) J T l j (fun _ => rfl) θ (fun _ => rfl)
    (normOneAut k τ).continuous D.v₁ p q (fun _ _ h' => h'.2)
    (fun g x hx => funext fun u => propext (and_congr_right fun _ => same_ordinary D hx.2 u))
    (fun g y hy => funext fun u => propext (and_congr_right fun _ => same_twisted D hy.2 u))
    (fun x g hg => (h g hg.1).1 _ hg.2) (fun y g hg => (h g hg.1).2 _ hg.2)
  exact aux.elim fun a h' => h'.elim fun b hb => ⟨a, b, hb.1, hb.2.1, fun g hg =>
    ⟨fun x hx => (hb.2.2 g).1 x ⟨hg, hx⟩, fun y hy => (hb.2.2 g).2 y ⟨hg, hy⟩⟩⟩

end Langlands.BaseChange.Unitary
