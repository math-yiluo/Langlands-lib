import Langlands.Stabilization.Local.ArchimedeanGlobalization
import Langlands.Stabilization.Local.ArchimedeanWeilProof
import Langlands.Stabilization.Local.DecompositionBaseProof

noncomputable section

namespace Langlands.Stabilization.Local.ArchimedeanGlobalization

open NumberField ClassFieldTheory.Global Weil.Archimedean WeilLocalization
open Endoscopy Endoscopy.Nonstandard Endoscopy.Weighted Endoscopy.MW
open LeviComparison TwistedTerms DualTwist
open Langlands.Global.AdelicFunctoriality
open scoped NumberField.LiesOver

private theorem eq_of_coords {Γ W A C : Type} [Group Γ] [Group W] [TopologicalSpace W]
    [CommGroup A] [TopologicalSpace A] [CommGroup C] {T : Terms Γ A C} {q : W →* Γ}
    {x y : Cocycle T q} (hf : x.f = y.f) (hb : x.b = y.b) : x = y := by
  cases x
  cases y
  cases hf
  cases hb
  rfl

private theorem extends_of_splits {c : FundamentalClass.ClassFamily.{0}} {B : Type}
    [Field B] [NumberField B] {Ω : Type} [Field Ω] [Algebra B Ω]
    {h : FundamentalClass.Restriction c} {S : WeilMapSystem c B Ω h}
    {N : FiniteGaloisIntermediateField B Ω} {W : Type} [Group W] [TopologicalSpace W]
    {j : W →ₜ* S.WeilGroup} (hs : ArchimedeanWeil.Splits.{0,0,0} S N j) :
    Extends S N j := by
  obtain ⟨R, hR, hq⟩ := hs.1
  unfold Extends
  intro q r D θ σ hσ I hM y a₀ hy
  obtain ⟨t, ht, ha⟩ := hy
  have hcomp (g) : r (R g) = q g := hq g
  let T := terms D θ σ hσ
  let z : Cocycle T q := {
    f := y.f ∘ R
    continuous := y.continuous.comp R.continuous
    law := by
      intro g k
      simp only [Function.comp_apply, map_mul, y.law, hcomp]
      rfl
    b := QuotientGroup.mk' (dualCentre D) t
    compat := by
      intro g
      have hm : reduced D θ (y.f (R g)) * t / dualAction D (σ (r (R g))) t ∈ dualCentre D :=
        ha (R g) ▸ (a₀.val (R g)).property
      have he : QuotientGroup.mk' (dualCentre D) (reduced D θ (y.f (R g)) * t) =
          QuotientGroup.mk' (dualCentre D) (dualAction D (σ (r (R g))) t) :=
        QuotientGroup.eq_iff_div_mem.mpr hm
      rw [map_mul, mul_comm, hcomp] at he
      exact he.symm }
  let a : centralCocycles D (CentralImage.action D σ q) := ⟨a₀.val ∘ R, by
    refine ⟨fun i => (a₀.property.1 i).comp R.continuous, ?_⟩
    intro g k
    simp only [Function.comp_apply, map_mul, a₀.property.2]
    change _ * centreAction D (σ (r (R g))) _ = _ * centreAction D (σ (q g)) _
    rw [hcomp]⟩
  refine ⟨z, a, eq_of_coords ?_ ht, ⟨z, t, a, rfl, rfl, rfl, ?_⟩, ?_⟩
  · exact funext fun w => congrArg y.f (hR w)
  · intro g
    have he := ha (R g)
    rw [hcomp] at he
    exact he
  · exact fun w => congrArg a₀.val (hR w)

private theorem enlarge {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    [IsAlgClosure F Ω] (E : FiniteGaloisIntermediateField F Ω) :
    ∃ M : FiniteGaloisIntermediateField F Ω, E ≤ M ∧
      ∀ ψ : M →+* ℂ, ¬ ComplexEmbedding.IsReal ψ := by
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed F
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : Ω) zero_lt_two
  let A := FiniteGaloisIntermediateField.adjoin F ({i} : Set Ω)
  let M := E ⊔ A
  have hle := (FiniteGaloisIntermediateField.le_iff A M).mp le_sup_right
  have hiM : i ∈ M.toIntermediateField :=
    hle (FiniteGaloisIntermediateField.subset_adjoin F {i} (Set.mem_singleton _))
  let z : M := ⟨i, hiM⟩
  have hz : z ^ 2 = -1 := Subtype.ext hi
  refine ⟨M, le_sup_left, ?_⟩
  intro ψ hψ
  have h := congrArg hψ.embedding hz
  rw [map_pow, map_neg, map_one] at h
  exact (by norm_num : (-1 : ℝ) < 0).not_ge (h ▸ sq_nonneg (hψ.embedding z))

private theorem closure {F B Ω : Type} [Field F] [Field B] [Field Ω] [Algebra F B]
    [Algebra F Ω] [Algebra B Ω] (_ : IsScalarTower F B Ω) [IsAlgClosure F Ω] :
    IsAlgClosure B Ω :=
  ⟨IsAlgClosure.isAlgClosed F, Algebra.IsAlgebraic.tower_top (K := F) B⟩

private theorem degrees {F M : Type} [Field F] [NumberField F] [Field M] [NumberField M]
    [Algebra F M] [IsGalois F M] (φ : F →+* ℂ) (ψ : M →+* ℂ)
    (hψ : ψ.comp (algebraMap F M) = φ) (hc : ¬ ComplexEmbedding.IsReal ψ) :
    let w := InfinitePlace.mk ψ
    let B := IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[F] M) w)
    (ComplexEmbedding.IsReal (ψ.comp (algebraMap B M)) ↔ ComplexEmbedding.IsReal φ) ∧
    (ComplexEmbedding.IsReal φ → Module.finrank B M = 2) ∧
    (¬ ComplexEmbedding.IsReal φ → Module.finrank B M = 1) := by
  intro w B
  let v := InfinitePlace.mk φ
  have hov : w.comap (algebraMap F M) = v := congrArg InfinitePlace.mk hψ
  have hw : w.LiesOver v := ⟨congrArg Subtype.val hov⟩
  have hu : w.IsUnramified F ↔ ¬ ComplexEmbedding.IsReal φ := by
    rw [InfinitePlace.isUnramified_iff, hov, ← InfinitePlace.not_isReal_iff_isComplex]
    simp only [w, v, InfinitePlace.isReal_mk_iff, hc, false_or]
  have hdeg : Module.finrank B M = Nat.card (MulAction.stabilizer (M ≃ₐ[F] M) w) :=
    IntermediateField.finrank_fixedField_eq_card _
  refine ⟨?_, fun h => hdeg.trans
    (InfinitePlace.not_isUnramified_iff_card_stabilizer_eq_two.mp (fun H => hu.mp H h)),
    fun h => hdeg.trans (InfinitePlace.isUnramified_iff_card_stabilizer_eq_one.mp (hu.mpr h))⟩
  obtain ⟨t, ht, ⟨e⟩, -⟩ := (DecompositionBase.restrict F M).2 v ⟨w, hw⟩
  have ht' : w.comap (algebraMap B M) = t.val := InfinitePlace.LiesOver.comap_eq w t.val
  have h1 : Module.finrank v.Completion t.val.Completion = 1 :=
    Module.nonempty_algEquiv_iff_finrank_eq_one.mp ⟨e.symm⟩
  have hmul := InfinitePlace.mult_mul_finrank v t.val
  rw [h1, mul_one] at hmul
  rw [← InfinitePlace.isReal_mk_iff, ← InfinitePlace.comap_mk, ht',
    ← InfinitePlace.isReal_mk_iff]
  constructor
  · intro h
    have h' := h.comap (algebraMap F B)
    rw [InfinitePlace.LiesOver.comap_eq t.val v] at h'
    exact h'
  · intro h
    by_contra hh
    have ht2 := (InfinitePlace.not_isReal_iff_isComplex.mp hh).mult_eq_two
    have hv1 : v.mult = 1 := h.mult_eq_one
    omega

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1000000 in
theorem globalize : Statement := by
  intro F Ω _ _ _ _ _ φ E
  obtain ⟨M, hM, hc⟩ := enlarge E
  let := NumberField.of_module_finite F M
  let ψ := ComplexEmbedding.lift M φ
  have hψ : ψ.comp (algebraMap F M) = φ := ComplexEmbedding.lift_comp_algebraMap M φ
  let w := InfinitePlace.mk ψ
  let B := IntermediateField.fixedField (MulAction.stabilizer (M ≃ₐ[F] M) w)
  obtain ⟨he, h2, h1⟩ := degrees φ ψ hψ (hc ψ)
  let alg : Algebra B Ω := ((algebraMap M Ω).comp (algebraMap B M)).toAlgebra
  have tower : IsScalarTower F B Ω := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply F M Ω, IsScalarTower.algebraMap_apply F B M]
    rfl
  have clo : IsAlgClosure B Ω := closure tower
  let R : IntermediateField B Ω := M.toIntermediateField.toSubfield.toIntermediateField
    (fun x => (algebraMap B M x).property)
  let N : FiniteGaloisIntermediateField B Ω :=
    { toIntermediateField := R
      finiteDimensional := (inferInstance : FiniteDimensional B M)
      isGalois := (inferInstance : IsGalois B M) }
  let τ := ψ.comp (algebraMap B M)
  refine ⟨B, inferInstance, inferInstance, inferInstance, alg, tower, clo, τ, N, ?_,
    he, fun _ h => (FiniteGaloisIntermediateField.le_iff E M).mp hM h, hc, h2, h1, ?_⟩
  · unfold τ
    rw [RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hψ]
  · intro c h S
    obtain ⟨hC, hR⟩ := ArchimedeanWeil.lift.{0,0,0} S N τ
    constructor
    · intro hr j hj
      have : Algebra.IsQuadraticExtension B N := ⟨h2 hr⟩
      apply extends_of_splits
      exact hR (fun ξ _ => hc ξ) j hj
    · intro hr j hj
      apply extends_of_splits
      exact hC (h1 hr) j hj

end Langlands.Stabilization.Local.ArchimedeanGlobalization
