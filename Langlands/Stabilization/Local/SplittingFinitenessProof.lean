import Langlands.Stabilization.Local.SplittingFiniteness
import Langlands.Stabilization.Local.WeilLocalizationProof
import Langlands.Stabilization.Local.WeilAbelianizationProof
import Langlands.Stabilization.Local.DualTwistProof
import Langlands.Stabilization.Local.CharacterFinitenessProof
import Langlands.Global.IdeleClosedSubgroupDensity

/-! # Restriction, finite ambiguity, and detection by sharp values -/

noncomputable section

namespace Langlands.Stabilization.Local.SplittingFiniteness

open Endoscopy Endoscopy.Nonstandard DualTwist TwistedTerms WeilLocalization
open Global Global.AdelicFunctoriality Global.CompletionPadic ClassFieldTheory.Global
open WeilAbelianization

universe u i x y

variable {F : Type u} [Field F] [NumberField F]
  {c : FundamentalClass.ClassFamily.{u}} {Ω : Type u} [Field Ω] [Algebra F Ω]
  {h : FundamentalClass.Restriction c} {S : WeilMapSystem c F Ω h}
  {E : FiniteGaloisIntermediateField F Ω}
  {D : BasedDatum.{i,x,y}} {θ : basedAutomorphisms D.datum D.base}
  {σ : (E ≃ₐ[F] E) →* D.datum.Aut} {hσ : ∀ g, Commute (σ g) θ.val}
  {V : Finset (FinitePlace F)} {a : (projection S E).ker →* dualCentre D}

private theorem finite_above (E : FiniteGaloisIntermediateField F Ω) (V : Finset (FinitePlace F)) :
    (above E V).Finite :=
  Set.finite_range _

private def descended (z : Parameter S E D θ σ hσ) : IdeleClasses E →ₜ* First D θ :=
  (descend S E (character z.val)).exists.choose

private theorem descended_apply (z : Parameter S E D θ σ hσ) (w : (projection S E).ker) :
    descended z (toClasses S E w) = character z.val w :=
  DFunLike.congr_fun (descend S E (character z.val)).exists.choose_spec w

private theorem unit_eq_one {z : Parameter S E D θ σ hσ} (hz : unramifiedOutside V z)
    (v : FinitePlace E) (hv : v ∉ above E V)
    (t) (ht : t ∈ (Submonoid.ofClass (v.adicCompletionIntegers E)).units) :
    descended z (finiteClassInclusion E v t) = 1 := by
  obtain ⟨w, hw⟩ := (classes_open S E).surjective (finiteClassInclusion E v t)
  rw [← hw, descended_apply]
  have he : (⟨character z.val w, z.property w⟩ : U D θ) = 1 :=
    sharp_injective D θ ((hz v hv t ht w hw).trans (map_one _).symm)
  exact congrArg Subtype.val he

private theorem belongs {z b : Parameter S E D θ σ hσ}
    (hz : z ∈ bounded S E D θ σ hσ V a) (hb : b ∈ bounded S E D θ σ hσ V a) :
    (descended z).toMonoidHom ∈ CharacterFiniteness.family (above E V)
      (ambiguity D θ) (descended b).toMonoidHom := by
  refine ⟨?_, ?_, ?_⟩
  · exact (descended z).continuous.div' (descended b).continuous
  · intro t
    obtain ⟨w, rfl⟩ := (classes_open S E).surjective t
    change descended z (toClasses S E w) / descended b (toClasses S E w) ∈ _
    rw [descended_apply, descended_apply]
    let r : U D θ := ⟨character z.val w / character b.val w,
      (U D θ).div_mem (z.property w) (b.property w)⟩
    apply (mem_ambiguity D θ r).mpr
    change reduced D θ (character z.val w / character b.val w) = 1
    rw [map_div, hz.1 w, hb.1 w, div_self']
  · intro v hv t ht
    exact (unit_eq_one hz.2 v hv t ht).trans (unit_eq_one hb.2 v hv t ht).symm

private theorem finite_characters (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (D : BasedDatum.{i,x,y}) (θ : basedAutomorphisms D.datum D.base)
    (σ : (E ≃ₐ[F] E) →* D.datum.Aut) (hσ : ∀ g, Commute (σ g) θ.val)
    (V : Finset (FinitePlace F)) (a : (projection S E).ker →* dualCentre D) :
    ((fun z => character z.val) '' bounded S E D θ σ hσ V a).Finite := by
  rcases (bounded S E D θ σ hσ V a).eq_empty_or_nonempty with he | ⟨b, hb⟩
  · rw [he, Set.image_empty]
    exact Set.finite_empty
  have : Finite (ambiguity D θ) := DualTwist.finite_image D θ _ inf_le_right
  have hf := CharacterFiniteness.family_finite (A := ambiguity D θ)
    (ψ := (descended b).toMonoidHom) (finite_above E V)
  let forget := fun f : (projection S E).ker →ₜ* First D θ => f.toMonoidHom
  have hi : Function.Injective forget := by
    intro f g he
    ext w
    exact DFunLike.congr_fun he w
  apply Set.Finite.of_finite_image _ hi.injOn
  refine (hf.image fun f => f.comp (toClasses S E).toMonoidHom).subset ?_
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  exact ⟨_, belongs hz hb, MonoidHom.ext (descended_apply z)⟩

/-- Agreement on all local idèles away from finitely many places suffices for
Hausdorff targets, by applying idèle density to the closed equalizer. -/
private theorem ext_outside {K : Type u} [Field K] [NumberField K]
    {A : Type*} [CommGroup A] [TopologicalSpace A] [T2Space A]
    (ρ τ : IdeleClasses K →ₜ* A) {T : Set (FinitePlace K)} (hT : T.Finite)
    (he : ∀ v ∉ T, ∀ t, ρ (finiteClassInclusion K v t) = τ (finiteClassInclusion K v t)) :
    ρ = τ := by
  let B := MonoidHom.eqLocus ρ.toMonoidHom τ.toMonoidHom
  let H := B.comap (ideleClassMap K).toMonoidHom
  have hc : IsClosed (B : Set (IdeleClasses K)) := isClosed_eq ρ.continuous τ.continuous
  have hh : H = ⊤ := by
    apply IdeleDensity.eq_top_of_isClosed H hT.toFinset
      (hc.preimage (ideleClassMap K).continuous)
    · intro r
      have h1 : ideleClassMap K (diagonalUnits K r) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨r, rfl⟩
      change ideleClassMap K (diagonalUnits K r) ∈ B
      rw [h1]
      exact B.one_mem
    · intro v hv t
      exact he v (by simpa using hv) t
  ext t
  obtain ⟨r, rfl⟩ := QuotientGroup.mk'_surjective (principalIdeles K) t
  exact (show r ∈ H from hh ▸ Subgroup.mem_top _)

theorem finiteness : Statement.{u,i,x,y} := by
  intro c F _ _ Ω _ _ _ h S E D θ σ hσ V a X
  have hf := finite_characters S E D θ σ hσ V a
  refine ⟨hf, ?_⟩
  intro p hp j hj
  obtain ⟨hinj, hfin⟩ := (localization S E p hp j hj).2 (terms D θ σ hσ)
  constructor
  · intro z z' he
    apply or_iff_not_imp_left.mpr
    intro hne
    by_contra! hg
    have hd : descended z = descended z' := by
      apply ext_outside _ _ (finite_above E V)
      intro v hv t
      obtain ⟨w, hw⟩ := (classes_open S E).surjective (finiteClassInclusion E v t)
      rw [← hw, descended_apply, descended_apply]
      have hval : (⟨character z.val w, z.property w⟩ : U D θ) =
          ⟨character z'.val w, z'.property w⟩ := sharp_injective D θ (hg v hv t w hw)
      exact congrArg Subtype.val hval
    apply hne
    apply Subtype.ext
    apply hinj
    refine Prod.ext he ?_
    change character z.val = character z'.val
    ext w
    rw [← descended_apply z, ← descended_apply z', hd]
  · intro Y hy
    refine ⟨fun h => h.image _, fun hloc => ?_⟩
    apply Set.Finite.of_finite_image _ Subtype.val_injective.injOn
    apply (hfin (Subtype.val '' Y)).mpr
    rw [Set.image_image, Set.image_image]
    exact ⟨hloc, hf.subset (Set.image_mono hy)⟩

end Langlands.Stabilization.Local.SplittingFiniteness
