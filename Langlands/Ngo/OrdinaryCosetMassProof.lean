import Langlands.Ngo.OrdinaryCosetMass
import Langlands.Ngo.CompletedCosetMassProof
import Langlands.Ngo.OrdinaryCupProof
import Langlands.Ngo.OrdinaryNormalizationProof

/-! # From the completed coset formula to the ordinary comparison -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open CategoryTheory AlgebraicGeometry MeasureTheory MulAction
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo
open Nonstandard Nonstandard.ReductiveLieOrbit Endoscopy.LocalDuality
open Counting GroupoidCardinality Endoscopy.StableOrbit
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion BaseChange.Unitary
universe u i y

attribute [local instance] fieldL algebraL galoisL closedL topL ringL t2L

namespace CosetFibre
section Mass
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {J : CommGroupScheme (Spec (.of k))}
  [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  {d : ReductiveLieOrbit J} (M : IntegralModel ↥𝒪[k] k J.toGrp)
  {L : Type u} [Field L] [ValuativeRel L] [Algebra k L] [ValuativeExtension k L]
  {ρ : Gal(L/k)} {hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
    z ∈ Set.range (algebraMap ↥𝒪[L] L)}
local notation "R" => rationalPoints J.toGrp
private local instance : TopologicalSpace R := rationalPointTopology k J.X
private local instance : MeasurableSpace R := borel _
private local instance : BorelSpace R := ⟨rfl⟩
private local instance : IsTopologicalGroup R := rationalPoint_isTopologicalGroup k J.toGrp

omit [LocallyOfFiniteType J.X.hom] in
private theorem divide (dt : pointMeasure J) [dt.IsHaarMeasure] {a b : ℂ}
    (h : a = (dt.real (M.integralPoints : Set R) : ℂ) * b) :
    a / (dt.real (M.integralPoints : Set R) : ℂ) = b := by
  have hpos := ENNReal.toReal_pos
    ((integralOpen M).isOpen.measure_pos dt ⟨1, (integralOpen M).one_mem⟩).ne'
    (show dt (integralOpen M : Set R) < ⊤ from (integralOpen_compact M).measure_lt_top).ne
  exact (div_eq_iff (Complex.ofReal_ne_zero.mpr hpos.ne')).mpr (h.trans (mul_comm _ _))

variable {M}

private def Computes (A : CosetFibre d M L ρ hρ) : Prop :=
  Nonempty (d.L ≃ₐ[k] SeparableClosure k) ∧
  ∀ e : d.L ≃ₐ[k] SeparableClosure k,
  ∃ r : TorusH1 k d.L J ≃* TorusH1 k (SeparableClosure k) J,
    CarriesOrbitCocycles e J r ∧
    ∀ [Finite (Skeleton A.twists)], ∃ h : GroupoidCardinality.IsFinite A.twists,
    ∀ (dt : pointMeasure J) [dt.IsHaarMeasure],
      let v := (dt.real (M.integralPoints : Set R) : ℂ)
      stableCard h / v = d.orbital dt ∧
      ∀ χ ξ, IsTransportedParameter k d.L J r χ ξ → A.weighted h ξ / v = kappaLieIntegral d dt χ

end Mass

set_option maxHeartbeats 1600000 in
private theorem construct (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (Fr : Gal(SeparableClosure k/k))
    (hFr : LocalGalois.SepClosed.absoluteResidueHom k (SeparableClosure k) Fr =
      Galois.FiniteField.geometricFrobenius 𝓀[k]) :
    let L := CompletedField k
    let ρ := completedFieldAut k (Fr.restrictNormal (inertiaFixedField k))
    ∃ hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L),
    ∀ (J : CommGroupScheme (Spec (.of k))) [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom],
      IsTorus J.toGrp → ∀ (d : ReductiveLieOrbit J) (M : IntegralModel ↥𝒪[k] k J.toGrp)
        [Smooth d.model.group.X.hom] [ConnectedSpace (integralSpecialFibre k d.model.group).X.left]
        [Smooth M.group.X.hom] [ConnectedSpace (integralSpecialFibre k M.group).X.left],
      IntegralConjugation d M L → ∃ A : CosetFibre d M L ρ hρ, A.Computes := by
  intro L ρ
  have mass := completedCosetMass k Fr hFr
  let hρ := mass.choose
  refine ⟨hρ, ?_⟩
  intro J _ _ hJ d M _ _ _ _ hk
  unfold IntegralConjugation at hk
  have h := mass.choose_spec J hJ d M (by with_reducible_and_instances exact hk)
  let a : MulAction (PicardPoints M L) (LieCosets d L) := by with_reducible_and_instances exact h.choose
  let τ : LieCosets d L ≃ LieCosets d L := by with_reducible_and_instances exact h.choose_spec.choose
  have ht := h.choose_spec.choose_spec
  have hc := ht.choose_spec.2.2
  let A : CosetFibre d M L ρ hρ :=
    ⟨a, τ, by with_reducible_and_instances exact ht.choose,
      by unfold CosetLaws; with_reducible_and_instances exact ⟨ht.choose_spec.1, ht.choose_spec.2.1⟩,
      by with_reducible_and_instances exact hc.choose⟩
  refine ⟨A, by with_reducible_and_instances exact hc.choose_spec.1, ?_⟩
  intro e
  have hr := hc.choose_spec.2 e
  refine ⟨hr.choose, by with_reducible_and_instances exact hr.choose_spec.1, ?_⟩
  intro hf
  have hm := @hr.choose_spec.2.2 (by with_reducible_and_instances exact hf)
  refine ⟨by with_reducible_and_instances exact hm.choose, ?_⟩
  let : TopologicalSpace (rationalPoints J.toGrp) := rationalPointTopology k J.X
  let : MeasurableSpace (rationalPoints J.toGrp) := borel _
  intro dt _ v
  refine ⟨divide M dt (by with_reducible_and_instances exact (hm.choose_spec dt).1), ?_⟩
  intro χ ξ hξ
  apply divide M dt
  unfold weighted
  with_reducible_and_instances exact (hm.choose_spec dt).2 χ ξ hξ

end CosetFibre

attribute [local instance] OrdinaryPair.baseField OrdinaryPair.finite OrdinaryPair.field
  OrdinaryPair.valuation OrdinaryPair.topology OrdinaryPair.localField OrdinaryPair.algebra
  cameral_isAffine cameral_locallyOfFiniteType

private theorem transfer_test {X Y : Type*} {U : X → Prop} {V : Y → Prop} (R : X → Y → Prop)
    (hx : ∀ x, U x ↔ ∃ y, V y ∧ R x y) (hy : ∀ y, V y → ∃ x, R x y)
    (f : X → ℂ) (g : Y → ℂ) (b c q : ℂ) (he : c = b)
    (h : ∀ x y, R x y → g y = f x) :
    (∀ x, U x → f x = q * b) ↔ ∀ y, V y → g y = q * c := by
  subst c
  constructor
  · intro H y hv
    obtain ⟨x, hr⟩ := hy y hv
    exact (h x y hr).trans (H x ((hx x).2 ⟨y, hv, hr⟩))
  · intro H x hu
    obtain ⟨y, hv, hr⟩ := (hx x).1 hu
    exact (h x y hr).symm.trans (H y hv)

set_option maxHeartbeats 1300000 in
private theorem CosetFibre.compare (P : OrdinaryPair.{u,i,y})
    {M : IntegralModel ↥𝒪[P.F] P.F P.J.group.toGrp} {N : IntegralModel ↥𝒪[P.F] P.F P.K.group.toGrp}
    {L : Type u} [Field L] [ValuativeRel L] [Algebra P.F L] [ValuativeExtension P.F L]
    {ρ : Gal(L/P.F)} {hρ : ∀ z : L, ρ z ∈ Set.range (algebraMap ↥𝒪[L] L) ↔
      z ∈ Set.range (algebraMap ↥𝒪[L] L)}
    (A : CosetFibre P.s M L ρ hρ) (B : CosetFibre P.t N L ρ hρ)
    (hA : A.Computes) (hB : B.Computes) :
      Nonempty (P.s.L ≃ₐ[P.F] SeparableClosure P.F) ∧
      ∀ [Finite (Skeleton A.twists)] [Finite (Skeleton B.twists)],
      ∃ (h : GroupoidCardinality.IsFinite A.twists) (g : GroupoidCardinality.IsFinite B.twists),
        letI : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
        letI : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
        letI : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
        letI : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
        ∀ (dt : pointMeasure P.J.group) (du : pointMeasure P.K.group) [dt.IsHaarMeasure] [du.IsHaarMeasure],
        P.Matching dt du → ∀ e : P.s.L ≃ₐ[P.F] SeparableClosure P.F,
        (P.Comparison ↔ ∀ ξ, P.IsCompletedParameter e ξ →
          A.weighted h ξ / (dt.real (M.integralPoints : Set (rationalPoints P.J.group.toGrp)) : ℂ) =
          (Nat.card P.k : ℂ) ^ P.exponent *
            (stableCard g / (du.real (N.integralPoints : Set (rationalPoints P.K.group.toGrp)) : ℂ))) := by
  unfold CosetFibre.Computes at hA hB
  refine ⟨hA.1, ?_⟩
  intro fa fb
  have ha := @(hA.2 hA.1.some).choose_spec.2 fa
  have hb := @(hB.2 hB.1.some).choose_spec.2 fb
  have hg := hb.choose_spec
  refine ⟨ha.choose, hb.choose, ?_⟩
  let : TopologicalSpace (rationalPoints P.J.group.toGrp) := rationalPointTopology P.F P.J.group.X
  let : TopologicalSpace (rationalPoints P.K.group.toGrp) := rationalPointTopology P.F P.K.group.X
  let : MeasurableSpace (rationalPoints P.J.group.toGrp) := borel _
  let : MeasurableSpace (rationalPoints P.K.group.toGrp) := borel _
  intro dt du _ _ hm e
  have hr := hA.2 e
  have hw := (@hr.choose_spec.2 fa).choose_spec
  have ht := (ordinaryCup P e hr.choose hr.choose_spec.1).2
  refine ((ordinaryNormalization P dt).2 du hm).trans ?_
  refine transfer_test (U := P.HasCharacter) (V := P.IsCompletedParameter e)
    (IsTransportedParameter P.F P.s.L P.J.group hr.choose) ht.1 ht.2
    (kappaLieIntegral P.s dt)
    (fun ξ => A.weighted ha.choose ξ / (dt.real (M.integralPoints : Set (rationalPoints P.J.group.toGrp)) : ℂ))
    (P.t.orbital du) (stableCard hb.choose / (du.real (N.integralPoints : Set (rationalPoints P.K.group.toGrp)) : ℂ))
    ((Nat.card P.k : ℂ) ^ P.exponent) (hg du).1 ?_
  with_reducible_and_instances exact (hw dt).2

set_option maxHeartbeats 3300000 in
/-- Choose both fibres for the same Frobenius, then apply the two mass formulas
and the correspondence between cameral parameters and endoscopic characters. -/
theorem ordinaryCosetMass : OrdinaryCosetMassStatement.{u,i,y} := by
  intro P Fr hFr L ρ
  have hc := CosetFibre.construct P.F Fr hFr
  refine ⟨hc.choose, ?_⟩
  intro M N _ _ _ _ _ _ _ _ hM hN
  have am := hc.choose_spec P.J.group P.J.torus.isTorus P.s M hM
  have bm := hc.choose_spec P.K.group P.K.torus.isTorus P.t N hN
  refine ⟨am.choose, bm.choose, ?_⟩
  with_reducible_and_instances exact CosetFibre.compare P am.choose bm.choose am.choose_spec bm.choose_spec

end Langlands.Ngo
