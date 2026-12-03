import Langlands.Representation.Hecke.IntegralFamilyCornerCommutativityStatement
import Langlands.Representation.Hecke.HyperspecialCornerCommutativityStatement
import Langlands.Representation.Hecke.CornerCoordinateTransport
import Langlands.Global.IntegralIwasawaFamilyReduction
import Langlands.Global.GoodIntegralModelCompletions
import Langlands.Global.FiniteTypeIntegralFamily
import Langlands.Global.FiniteCompletionLocalField
import Langlands.GroupScheme.IntegralModel.CoefficientPoints
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.GroupScheme.Rational.IdentityParabolic

/-!
# Corner commutativity of integral families from the hyperspecial case

`integralFamilyCornerCommutativity_of_hyperspecial` derives
`Langlands.Hecke.IntegralFamilyCornerCommutativityStatement` from
`Langlands.Hecke.HyperspecialCornerCommutativityStatement`. At almost every finite place the
subgroup of an integral family equals the image of the integral points of the canonical
completion of a good `S`-integral model of `G`, which has connected reductive special fibre.
The hyperspecial case applies over the completion and commutativity transfers along the
comparison between rational points of the base change and local coefficient points.
-/

noncomputable section

universe uF

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Hecke.IntegralFamilyCorner

section Comparison

variable {F : Type uF} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

/-- A family of local subgroups on which every regular function is integral at almost every
finite place is contained, at almost every finite place, in every family that absorbs the local
components of each adelic point. -/
theorem eventually_le_of_integral_of_absorbing
    (K L : ∀ v : FinitePlace F, Subgroup (PlaceGroupPoints F G (.inr v)))
    (hK : ∀ a : Γ(G.X.left, ⊤), ∀ᶠ v : FinitePlace F in cofinite, ∀ k ∈ K v,
      G.affinePointEvaluation (placeCompletion F (.inr v)) k a ∈ v.adicCompletionIntegers F)
    (hL : ∀ g : AdelicGroupPoints F G,
      ∀ᶠ v : FinitePlace F in cofinite, atPlace F G (.inr v) g ∈ L v) :
    ∀ᶠ v : FinitePlace F in cofinite, K v ≤ L v := by
  classical
  have hw : ∀ v, ¬ K v ≤ L v → ∃ k, k ∈ K v ∧ k ∉ L v := fun v h => by
    by_contra hk
    exact h fun k hkK => by_contra fun hkL => hk ⟨k, hkK, hkL⟩
  let x : ∀ i : Place F, PlaceGroupPoints F G i := fun i =>
    match i with
    | .inl _ => 1
    | .inr v => if h : K v ≤ L v then 1 else (hw v h).choose
  have hxK : ∀ v : FinitePlace F, x (.inr v) ∈ K v := fun v => by
    by_cases h : K v ≤ L v
    · simp only [x, h]
      exact (K v).one_mem
    · simp only [x, h]
      exact (hw v h).choose_spec.1
  have hx : IsAdelicFamily F G x := fun a => (hK a).mono fun v hv => hv _ (hxK v)
  refine (hL (glue F G x hx)).mono fun v hv => ?_
  rw [atPlace_glue] at hv
  by_contra h
  simp only [x, h] at hv
  exact (hw v h).choose_spec.2 hv

end Comparison

section Transport

variable {G₁ G₂ : Type uF}
  [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁] [MeasurableSpace G₁] [BorelSpace G₁]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] [MeasurableSpace G₂] [BorelSpace G₂]

/-- Commutativity of a compact-open Hecke corner transfers along a measure-preserving
topological group equivalence matching the two subgroups. -/
theorem corner_mul_comm_of_equiv (d : G₁ ≃ₜ* G₂) (m : Measure G₁) [m.IsHaarMeasure]
    (ν : Measure G₂) [ν.IsHaarMeasure] (U : OpenSubgroup G₁) (V : OpenSubgroup G₂)
    (hU : IsCompact (U : Set G₁)) (hV : IsCompact (V : Set G₂))
    (hUV : ∀ g, d g ∈ V ↔ g ∈ U) (hmν : MeasurePreserving d m ν)
    (hcomm : ∀ f g : HeckeAlgebra.Corner m U hU, f * g = g * f) :
    ∀ f g : HeckeAlgebra.Corner ν V hV, f * g = g * f := by
  intro f g
  apply (cornerCoordinateEquiv d m ν U V hU hV hUV hmν).injective
  rw [map_mul, map_mul, hcomm]

omit [IsTopologicalGroup G₁] [IsTopologicalGroup G₂] in
/-- A topological group equivalence carries the pushforward of a measure by its inverse to the
measure. -/
theorem measurePreserving_map_symm (d : G₁ ≃ₜ* G₂) (ν : Measure G₂) :
    MeasurePreserving d (ν.map d.symm) ν := by
  have h₁ : Measurable (d : G₁ → G₂) := d.continuous.measurable
  have h₂ : Measurable (d.symm : G₂ → G₁) := d.symm.continuous.measurable
  refine ⟨h₁, ?_⟩
  rw [Measure.map_map h₁ h₂]
  have hid : (d : G₁ → G₂) ∘ d.symm = id := funext fun y => d.apply_symm_apply y
  rw [hid, Measure.map_id]

/-- Commutativity of the corners of all compact open subgroups with underlying subgroup `I`, for
all Haar measures, transfers along a topological group equivalence carrying `I` onto `V`. -/
theorem corner_mul_comm_of_comap (d : G₁ ≃ₜ* G₂) (ν : Measure G₂)
    [ν.IsHaarMeasure] (V : OpenSubgroup G₂) (hV : IsCompact (V : Set G₂)) (I : Subgroup G₁)
    (hVI : ∀ g, d g ∈ V ↔ g ∈ I)
    (hcomm : ∀ (K : OpenSubgroup G₁) (hK : IsCompact (K : Set G₁)), K.toSubgroup = I →
      ∀ (m : Measure G₁) [m.IsHaarMeasure], ∀ f g : HeckeAlgebra.Corner m K hK, f * g = g * f) :
    ∀ f g : HeckeAlgebra.Corner ν V hV, f * g = g * f := by
  let K : OpenSubgroup G₁ := V.comap d.toMonoidHom d.continuous
  have hK : IsCompact (K : Set G₁) := d.toHomeomorph.isCompact_preimage.mpr hV
  have hKI : K.toSubgroup = I := by
    ext g
    exact hVI g
  have : (ν.map d.symm).IsHaarMeasure := d.symm.isHaarMeasure_map ν
  exact corner_mul_comm_of_equiv d (ν.map d.symm) ν K V hK hV (fun _ => Iff.rfl)
    (measurePreserving_map_symm d ν) (hcomm K hK hKI (ν.map d.symm))

end Transport

section Place

local instance placeCompletionValuativeRel (F : Type uF) [Field F] [NumberField F]
    (v : FinitePlace F) : ValuativeRel (FiniteCompletion F v) :=
  FiniteCompletion.valuativeRel v

open IntegralModel.ReductiveParabolicSpreading in
/-- At a finite place outside `S`, the hyperspecial case gives commutativity of the corner of
an open compact subgroup equal to the image of a good model. -/
theorem corner_mul_comm_of_model (h : HyperspecialCornerCommutativityStatement.{uF})
    {F : Type uF} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (hG : IsConnectedReductive G) (S : Finset (FinitePlace F))
    (M : ModelData ((S : Set (FinitePlace F)).integer F) F (𝟙 G))
    (v : {v : FinitePlace F // v ∉ S})
    (U : OpenSubgroup (PlaceGroupPoints F G (.inr v.1)))
    (hU : IsCompact (U : Set (PlaceGroupPoints F G (.inr v.1))))
    (hUeq : U.toSubgroup = IntegralModelCompletions.subgroup F S v M.ambient)
    (m : Measure (PlaceGroupPoints F G (.inr v.1))) [m.IsHaarMeasure] :
    ∀ f g : HeckeAlgebra.Corner m U hU, f * g = g * f := by
  have : IsNonarchimedeanLocalField (FiniteCompletion F v.1) :=
    FiniteCompletion.isNonarchimedeanLocalField v.1
  let Gv := (GroupScheme.baseChange (Spec.algebraMap F (FiniteCompletion F v.1))).obj G
  have hGv : IsConnectedReductive Gv :=
    connectedReductiveFieldExtensionStatement F (FiniteCompletion F v.1) G hG
  let Mv := IntegralModelCompletions.canonicalModel F S v M.ambient
  have hsp := (IntegralModelCompletions.canonicalModelData_specialFibre F S v M).1
  have hloc := h (FiniteCompletion F v.1) Gv hGv Mv hsp
  have : IsAffineHom Gv.X.hom := hGv.isAffineHom
  have : IsAffine Gv.X.left := isAffine_of_isAffineHom Gv.X.hom
  have : Smooth Gv.X.hom := hGv.smooth
  let : TopologicalSpace (rationalPoints Gv) :=
    rationalPointTopology (FiniteCompletion F v.1) Gv.X
  have : IsTopologicalGroup (rationalPoints Gv) :=
    rationalPoint_isTopologicalGroup (FiniteCompletion F v.1) Gv
  let : MeasurableSpace (rationalPoints Gv) := borel (rationalPoints Gv)
  have : BorelSpace (rationalPoints Gv) := ⟨rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : rationalPoints Gv ≃ₜ* PlaceGroupPoints F G (.inr v.1),
      ∀ x, d x = GaloisPointComparison.baseChangeCoeffEquiv F (FiniteCompletion F v.1) G x :=
    ⟨GaloisPointComparison.baseChangeCoeffContinuousMulEquiv F (FiniteCompletion F v.1) G,
      fun _ => rfl⟩
  have hUI : ∀ x, d x ∈ U ↔ x ∈ Mv.integralPoints := by
    intro x
    have h₁ : (d x ∈ U) ↔ (d x ∈ IntegralModelCompletions.subgroup F S v M.ambient) := by
      rw [← hUeq]
      rfl
    rw [h₁, ← IntegralModelCompletions.canonicalSubgroup_eq_subgroup]
    refine (IntegralModel.mem_coefficientIntegralPoints_iff F (FiniteCompletion F v.1) Mv
      (d x)).trans ?_
    rw [hd, MulEquiv.symm_apply_apply]
  exact corner_mul_comm_of_comap d m U hU Mv.integralPoints hUI hloc

end Place

section Main

/-- The commutativity of the Hecke corners of an integral family at almost all places follows
from the commutativity of the unramified Hecke algebra of a hyperspecial subgroup. -/
theorem integralFamilyCornerCommutativity_of_hyperspecial
    (h : HyperspecialCornerCommutativityStatement.{uF}) :
    IntegralFamilyCornerCommutativityStatement.{uF} := by
  intro F _ _ G _ _ hG _ U hU hint habs μp _
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have h₁ : ∀ᶠ v : FinitePlace F in cofinite,
      (U v).toSubgroup ≤ FiniteTypeIntegralFamily.subgroup F G v :=
    eventually_le_of_integral_of_absorbing (fun v => (U v).toSubgroup)
      (FiniteTypeIntegralFamily.subgroup F G) (fun a => hint a)
      (fun g => (FiniteTypeIntegralFamily.eventually_projection_mem F G
        (AdelicGroupPoints.finite F G g)).mono fun v hv => by
          rw [← atFinitePlace_eq_finite F G v g] at hv
          exact hv)
  have h₂ : ∀ᶠ v : FinitePlace F in cofinite,
      FiniteTypeIntegralFamily.subgroup F G v ≤ (U v).toSubgroup :=
    eventually_le_of_integral_of_absorbing (FiniteTypeIntegralFamily.subgroup F G)
      (fun v => (U v).toSubgroup)
      (fun a => FiniteTypeIntegralFamily.eventually_uniform_integral F G a) habs
  let D := IntegralIwasawaFamily.goodModelData F G hG G (𝟙 G) hG.isParabolicSubgroup_id
  filter_upwards [h₁, h₂, IntegralModelCompletions.eventually_subgroup_eq F D.1 D.2.ambient,
    D.1.eventually_cofinite_notMem] with v h₁ h₂ h₃ hv
  exact corner_mul_comm_of_model h hG D.1 D.2 ⟨v, hv⟩ (U v) (hU v)
    ((le_antisymm h₁ h₂).trans (h₃ hv)) (μp v)

end Main

end Langlands.Hecke.IntegralFamilyCorner
