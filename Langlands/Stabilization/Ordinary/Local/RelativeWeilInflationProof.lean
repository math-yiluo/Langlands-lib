import Langlands.Stabilization.Ordinary.Local.RelativeWeilInflation
import Langlands.Stabilization.Ordinary.Local.DegreeOneHeckeProof
import Langlands.Stabilization.Ordinary.Local.FrobeniusDetectionProof
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilTransferReduction
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMapReduction
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! # Restriction to the idèle class subgroup and descent -/

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.Global.AdelicFunctoriality.FiniteExtension (SplitsCompletelyAt)
open Langlands.ClassFieldTheory.Global Langlands.Endoscopy.TwistedConjugacy Filter
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace RelativeWeilInflation

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E] {c : FundamentalClass.ClassFamily.{u}}

/-- Almost every degree-one prime is above a completely split place outside `V`. -/
theorem split_test (V : Finset (FinitePlace F)) :
    ∀ᶠ w : FinitePlace E in cofinite, w.asIdeal.absNorm.Prime →
      w.under (𝓞 F) ∉ V ∧ SplitsCompletelyAt (N := E) (w.under (𝓞 F)) := by
  classical
  let U := V.biUnion fun v => Finset.univ.image (fun w : FinitePlacesAbove E v => w.val)
  have hr := AdelicFunctoriality.finite_setOf_ramificationIdx_ne_one F E
  apply eventually_cofinite.mpr
  refine ((Finset.finite_toSet U).union hr).subset ?_
  intro w hw
  by_contra h
  have hv : w.under (𝓞 F) ∉ V := by
    intro h'
    exact h (Or.inl (Finset.mem_biUnion.mpr ⟨_, h', Finset.mem_image.mpr
      ⟨⟨w, ⟨rfl⟩⟩, Finset.mem_univ _, rfl⟩⟩))
  have he : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
    by_contra he
    exact h (Or.inr he)
  apply hw
  intro hn
  refine ⟨hv, ?_⟩
  let v := w.under (𝓞 F)
  have : w.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have hf : w.asIdeal.inertiaDeg (𝓞 F) = 1 := by
    have h' := Nat.prime_iff.mp hn
    rw [← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal] at h'
    exact (prime_pow_iff.mp h').2
  intro q hq
  rw [localDegree_eq v q,
    Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal q.asIdeal w.asIdeal (E ≃ₐ[F] E),
    Ideal.inertiaDeg_eq_of_isGaloisGroup v.asIdeal q.asIdeal w.asIdeal (E ≃ₐ[F] E),
    he, hf, one_mul]

variable {v₀ : FinitePlace F} {w₀ : FinitePlace E} [w₀.asIdeal.LiesOver v₀.asIdeal]
  {r : Langlands.LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v₀ w₀)}
  {ι : Langlands.Weil.Local.localWeilGroup (padicField v₀) →ₜ* RelativeWeilGroup c F E}

set_option maxHeartbeats 800000 in
private theorem image_at_split (hι : IsLocalRelativeWeilMap (c := c) v₀ w₀ r ι)
    (hs : SplitsCompletelyAt (N := E) v₀) (g : Langlands.Weil.Local.localWeilGroup (padicField v₀)) :
    projection c F E (ι g) = 1 := by
  have hcard : Nat.card ((projection c F E).comp ι.toMonoidHom).range = 1 := by
    rw [range_projection_comp_eq hι, card_range_decompositionHom]
    exact hs w₀ inferInstance
  have he := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact congrArg Subtype.val (he.elim (⟨_, g, rfl⟩ : ((projection c F E).comp ι.toMonoidHom).range) 1)

set_option maxHeartbeats 800000 in
private theorem contains_units (hι : IsLocalRelativeWeilMap (c := c) v₀ w₀ r ι)
    (x : (FiniteCompletion E w₀)ˣ) :
    inclusion c F E (finiteClassInclusion E w₀ x) ∈ ι.toMonoidHom.range := by
  have hs : Function.Surjective
      (Langlands.LocalFactor.RankOne.reciprocityUnits (towerPadicField v₀ w₀) r) := by
    let := (towerPadicField v₀ w₀).canonicalTopologicalData.topology
    exact r.surjective.comp QuotientGroup.mk_surjective
  obtain ⟨g, hg⟩ := hs x
  refine ⟨(completionWeilMap v₀ w₀ g)⁻¹, ?_⟩
  change ι _ = _
  rw [map_inv, hι.2.2, hg, inv_inv]
  rfl

variable {A : Type w} [CommGroup A] [TopologicalSpace A]

private theorem detect {I : Type v} (e : A ≃ₜ* (I → ℂˣ)) (f : IdeleClasses E →ₜ* A)
    (hf : ∀ᶠ w : FinitePlace E in cofinite, w.asIdeal.absNorm.Prime →
      ∀ x, f (finiteClassInclusion E w x) = 1) (x : IdeleClasses E) : f x = 1 := by
  apply e.injective
  rw [map_one]
  funext i
  let χ : HeckeCharacter E := {
    toFun := fun a => e (f a) i
    map_one' := by simp
    map_mul' := by simp
    continuous_toFun := (continuous_apply i).comp (e.continuous.comp f.continuous) }
  have hχ : χ = 1 := by
    apply degreeOneHecke E χ
    filter_upwards [hf] with w hw h
    apply ContinuousMonoidHom.ext
    intro a
    change e (f (finiteClassInclusion E w a)) i = 1
    rw [hw h a, map_one]; rfl
  exact DFunLike.congr_fun hχ x

end RelativeWeilInflation

open RelativeWeilInflation

set_option maxHeartbeats 2400000 in
/-- The local restriction kernel at the relative Weil group. -/
theorem relativeWeilInflation : RelativeWeilInflationStatement.{u,v,w} := by
  classical
  intro F E _ _ _ _ _ _ c r ι hι A _ _ _ _ _ _ I e π ha z hz localNeutral descends
  have hinc (x : IdeleClasses E) : π (inclusion c F E x) = 1 :=
    MonoidHom.mem_ker.mp ((RelativeWeilGroup.exact c F E).le ⟨x, rfl⟩)
  have ht : krullTopology F E = relativeGaloisTopology F E := DiscreteTopology.eq_bot
  have hcont : Continuous (inclusion c F E) := by
    rw [ht]
    let := relativeGaloisTopology F E
    exact (continuousInclusion c F E).continuous
  let : IsTopologicalGroup (RelativeWeilGroup c F E) := by
    rw [ht]
    exact ClassExtension.isTopologicalGroup (c F E)
  let f : IdeleClasses E →ₜ* A := {
    toMonoidHom := MonoidHom.mk' (fun x => z.val (inclusion c F E x)) (by
      intro x y
      rw [map_mul, z.property, ha, hinc, one_smul])
    continuous_toFun := hz.comp hcont }
  have hd := (frobeniusDetection.{u,u,w}).1 (RelativeWeilGroup c F E) (E ≃ₐ[F] E)
    π (projection_surjective c F E) A ha Set.univ (by simp) z hz
  have forward : (∀ᶠ w : FinitePlace E in cofinite, w.asIdeal.absNorm.Prime →
      localNeutral (w.under (𝓞 F))) → descends := by
    intro h
    have hf : ∀ᶠ w : FinitePlace E in cofinite, w.asIdeal.absNorm.Prime →
        ∀ x, f (finiteClassInclusion E w x) = 1 := by
      filter_upwards [h] with w hw hp x
      let v := w.under (𝓞 F)
      let q : FinitePlacesAbove E v := ⟨w, ⟨rfl⟩⟩
      obtain ⟨a, hloc⟩ := hw hp q
      obtain ⟨g, hg⟩ := contains_units (c := c) (r := r v q) (ι := ι v q) (hι v q) x
      change ι v q g = inclusion c F E (finiteClassInclusion E w x) at hg
      have he := hloc g
      rw [hg, ha, hinc, one_smul, inv_mul_cancel] at he
      exact he
    apply hd.mp
    intro g _
    obtain ⟨x, hx⟩ := (RelativeWeilGroup.exact c F E).ge g.property
    refine ⟨1, ?_⟩
    rw [← hx, smul_one, inv_mul_cancel]
    exact detect e f hf x
  refine ⟨forward, fun V => ⟨fun h => forward ?_, fun h v _ hs w => ?_⟩⟩
  · filter_upwards [split_test (E := E) V] with w hw hp
    exact h _ (hw hp).1 (hw hp).2
  · refine ⟨1, fun g => ?_⟩
    have hg : ι v w g ∈ π.ker := MonoidHom.mem_ker.mpr
      (image_at_split (c := c) (r := r v w) (ι := ι v w) (hι v w) hs g)
    obtain ⟨a, he⟩ := hd.mpr h ⟨_, hg⟩ (Set.mem_univ _)
    change z.val (ι v w g) = a⁻¹ * (ι v w g • a) at he
    rw [he, ha, MonoidHom.mem_ker.mp hg, one_smul, inv_mul_cancel, smul_one, inv_mul_cancel]

end Langlands.Stabilization.Ordinary.Local
