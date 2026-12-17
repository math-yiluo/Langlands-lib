import Langlands.AlgebraicGeometry.FibrewiseDefectExtension
import Langlands.AlgebraicGeometry.FibrewiseDefectExtension.Geometry
import Langlands.AlgebraicGeometry.FibrewiseDefectExtension.Sections
import Langlands.AlgebraicGeometry.FibrewiseDefectExtension.Linear

/-! # Invariance of the normalization defect of geometric fibres -/

noncomputable section
universe u v w
open CategoryTheory Limits AlgebraicGeometry
namespace Langlands.AlgebraicGeometry
namespace DefectExtension

variable {G : Type v} [Group G] {L : Type w} [AddCommGroup L]
    [Module.Free ℤ L] [Module.Finite ℤ L]
    {K K' : Type u} [Field K] [Field K']

/-- The projection of the extended fibre is equivariant. -/
private lemma projection {U Y : Scheme.{u}} (f : Y ⟶ U) (ρ : G →* Aut (Over.mk f))
    (a : Spec (.of K) ⟶ U) (e : Spec (.of K') ⟶ Spec (.of K)) :
    ∃ p : pullback f (e ≫ a) ⟶ pullback f a,
      IsPullback p (pullback.snd f (e ≫ a)) (pullback.snd f a) e ∧
        ∀ g, (fibreAction f ρ K' (e ≫ a) g).asIso.hom ≫ p =
          p ≫ (fibreAction f ρ K a g).asIso.hom := by
  let p := pullback.lift (pullback.fst f (e ≫ a)) (pullback.snd f (e ≫ a) ≫ e)
    (by rw [pullback.condition, Category.assoc])
  have h₁ : p ≫ pullback.fst f a = pullback.fst f (e ≫ a) := pullback.lift_fst _ _ _
  have h₂ : p ≫ pullback.snd f a = pullback.snd f (e ≫ a) ≫ e := pullback.lift_snd _ _ _
  refine ⟨p, IsPullback.of_right ?_ h₂ (IsPullback.of_hasPullback f a), fun g ↦ ?_⟩
  · rw [h₁]
    exact IsPullback.of_hasPullback f (e ≫ a)
  · apply pullback.hom_ext
    · rw [Category.assoc, h₁, fibreAction_fst, Category.assoc, fibreAction_fst,
        ← Category.assoc, h₁]
    · rw [Category.assoc, h₂, fibreAction_hom_assoc, Category.assoc, fibreAction_hom, h₂]

/-- Compare the values of the defect on a pair of equivariant normalizations. -/
private lemma value_eq [Algebra K K'] {X X' Z Z' : Scheme.{u}}
    [IsNoetherian X] [IsNoetherian X'] {p : X' ⟶ X} [Flat p]
    {x : X ⟶ Spec (.of K)} {x' : X' ⟶ Spec (.of K')} [QuasiCompact x]
    (hp : IsPullback p x' x (Spec.map (CommRingCat.ofHom (algebraMap K K'))))
    {ρ : G →* Aut X} {ρ' : G →* Aut X'} (hρ : ∀ g, (ρ g).asIso.hom ≫ x = x)
    (hρ' : ∀ g, (ρ' g).asIso.hom ≫ x' = x')
    (he : ∀ g, (ρ' g).asIso.hom ≫ p = p ≫ (ρ g).asIso.hom)
    {ξ : Z ⟶ X} {ξ' : Z' ⟶ X'} (h : IsCurveNormalization ξ) (h' : IsCurveNormalization ξ')
    {q : Z' ⟶ Z} (hq : IsPullback q ξ' ξ p) {σ : G →* Aut Z} {σ' : G →* Aut Z'}
    (hσ : ∀ g, (σ g).asIso.hom ≫ ξ = ξ ≫ (ρ g).asIso.hom)
    (hσ' : ∀ g, (σ' g).asIso.hom ≫ ξ' = ξ' ≫ (ρ' g).asIso.hom)
    (κ : G →* (L ≃ₗ[ℤ] L)) :
    equivariantNormalizationDefect K x ξ ρ σ hσ hρ (dualLatticeAction K κ) =
      equivariantNormalizationDefect K' x' ξ' ρ' σ' hσ' hρ' (dualLatticeAction K' κ) := by
  have : IsFinite ξ := h.1
  obtain ⟨E, hE⟩ := sections_equivariant hp hq
  have hb := fun g ↦ equivariant h h' hq (he g) (hσ g) (hσ' g)
  exact defect_eq x ξ ρ σ hσ hρ x' ξ' ρ' σ' hσ' hρ' κ E
    (fun g ↦ hE (hσ g) (hρ g) (hσ' g) (hρ' g) (he g) (hb g))

private lemma defects_eq {U Y : Scheme.{u}} (f : Y ⟶ U) [LocallyOfFiniteType f]
    [QuasiCompact f] (ρ : G →* Aut (Over.mk f)) (κ : G →* (L ≃ₗ[ℤ] L))
    [IsAlgClosed K] [Algebra K K'] (a : Spec (.of K) ⟶ U) :
    fibreNormalizationDefects f ρ κ K' (Spec.map (CommRingCat.ofHom (algebraMap K K')) ≫ a) =
      fibreNormalizationDefects f ρ κ K a := by
  let e := Spec.map (CommRingCat.ofHom (algebraMap K K'))
  obtain ⟨p, hp, he⟩ := projection f ρ a e
  have : IsNoetherian (pullback f a) := stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd f a)
  have : IsNoetherian (pullback f (e ≫ a)) :=
    stacks_isNoetherian_of_locallyOfFiniteType (pullback.snd f (e ≫ a))
  have : Flat p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : Surjective p := MorphismProperty.of_isPullback hp.flip inferInstance
  have : UniversallyOpen p := MorphismProperty.of_isPullback hp.flip inferInstance
  ext n
  constructor
  · rintro ⟨Z', ξ', h', σ', hσ', rfl⟩
    obtain ⟨W, hd, hn⟩ := normal_open p h'
    obtain ⟨Z, ξ, h⟩ := exists_normalization (pullback.snd f a) W hd hn
    obtain ⟨σ, hσ⟩ := lift_action h (fibreAction f ρ K a)
    obtain ⟨q, hq⟩ := comparison hp h h'
    exact ⟨Z, ξ, h, σ, hσ, (value_eq hp (fibreAction_hom f ρ K a)
      (fibreAction_hom f ρ K' (e ≫ a)) he h h' hq hσ hσ' κ).symm⟩
  · rintro ⟨Z, ξ, h, σ, hσ, rfl⟩
    have hq := IsPullback.of_hasPullback ξ p
    have h' := ascends hp h hq
    obtain ⟨σ', hσ'⟩ := lift_action h' (fibreAction f ρ K' (e ≫ a))
    exact ⟨_, _, h', σ', hσ', value_eq hp (fibreAction_hom f ρ K a)
      (fibreAction_hom f ρ K' (e ≫ a)) he h h' hq hσ hσ' κ⟩

end DefectExtension

/-- The equivariant normalization defect is unchanged by extending a geometric point. -/
theorem fibrewiseDefectExtensionInvariant : FibrewiseDefectExtensionInvariantStatement.{u,v,w} := by
  intro U Y f _ _ G _ _ ρ L _ _ _ κ K K' _ _ _ _ a e
  obtain ⟨φ, rfl⟩ := Spec.map_surjective e
  let : Algebra K K' := φ.hom.toAlgebra
  exact congrArg sInf (DefectExtension.defects_eq (K' := K') f ρ κ a)

end Langlands.AlgebraicGeometry
