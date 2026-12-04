import Langlands.Covering.KazhdanPatterson.KPUniformJacquetProfiles
import Langlands.Covering.KazhdanPatterson.KPStrictJacquetPolynomials

/-! # Central annihilating polynomials on uniform Jacquet modules from Jacquet profiles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General _root_.Polynomial
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option quotPrecheck false

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- The scalar by which a central element `z` of the uniform covered Levi acts on the conjugate,
by the canonical lift of the block permutation `e`, of a representation with central
character `χ`. -/
def kpUniformProfileScalar (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (e : Equiv.Perm (Fin m)) (z : Subgroup.center (kpStandardLevi σ I)) : ℂ :=
  ((χ.comp (kpUniformCenterConjHom hd σ (kpUniformPermutationLift_normalizes_standard hd σ e)))
    z : ℂ)

/-- A morphism followed by an isomorphism is zero only if the morphism is zero. -/
private theorem comp_iso_ne_zero'' {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z : SmoothRep.{0, u, u} ℂ G} (g : X ⟶ Y) (hg : g ≠ 0) (e : Y ≅ Z) : g ≫ e.hom ≠ 0 := by
  intro h
  apply hg
  have h' : (g ≫ e.hom) ≫ e.inv = 0 := by rw [h, Limits.zero_comp]
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h'

variable {hd σ D hn}

/-- **Central polynomials on the Jacquet module of a subrepresentation.** Let `A` be a cuspidal
representation of the uniform covered Levi with regular central character `χ`, and let `Y`
embed in the normalized induction of `A`. A polynomial vanishing at the scalars
`kpUniformProfileScalar χ e z` of the Jacquet profiles `e` of `Y` annihilates the action of the
central element `z` on the normalized Jacquet module of `Y` along the uniform covered Levi. -/
theorem aeval_kpUniformJacquet_eq_zero_of_profiles
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    {Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    (ι : letI := D.topology; Y ⟶ (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A)
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (z : Subgroup.center (kpStandardLevi σ I)) (p : ℂ[X])
    (hp : ∀ e : Equiv.Perm (Fin m), HasKPUniformProfile hd σ D hn A Y e →
      p.IsRoot (kpUniformProfileScalar hd σ χ e z)) :
    letI := D.topology
    aeval (((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Y).representation
      (z : kpStandardLevi σ I)) p = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨l, s, ρ, hρ, hinj, hgr⟩ :=
    kpUniformSelfJacquet_centralFiltration hd σ D hn kpLeviCuspidalGeometricLemma A hA χ hχ hreg
  let J := kpLeviJacquet.{u, u} σ D hn (Finset.subset_univ I)
  have hfinj : Function.Injective (SmoothRep.hom (J.map ι)) :=
    Derivative.LevelCalculus.map_injective_of_exact
      (kpUniformJacquet_exact (hd := hd) (σ := σ) (D := D) (hn := hn)) ι hι
  refine CentralCharacterSplitting.aeval_eq_zero_of_centralGradedProjection_eq_zero s _ hinj hgr
    (SmoothRep.hom (J.map ι)) hfinj (fun j => HasKPUniformProfile hd σ D hn A Y (ρ j)) ?_ z p
    (fun j hj => hp (ρ j) hj)
  intro j hj
  by_contra hne
  apply hj
  obtain ⟨E⟩ := hρ j
  let g : J.obj Y ⟶ s.smoothGradedObject j := SmoothRep.ofHom
    ((CentralCharacterSplitting.centralGradedProjection s _ hinj hgr j).comp
      (SmoothRep.hom (J.map ι)))
  have hg : g ≠ 0 := by
    intro h0
    apply hne
    exact congrArg SmoothRep.hom h0
  exact ⟨g ≫ E.hom, comp_iso_ne_zero'' g hg E⟩

/-- **Strict annihilators from Jacquet profiles.** In the situation of
`aeval_kpUniformJacquet_eq_zero_of_profiles`, if the scalars `kpUniformProfileScalar χ e z` of
all Jacquet profiles `e` of `Y` have norm below one, the action of `z` on the normalized Jacquet
module of `Y` has a strict annihilator. -/
theorem hasStrictAnnihilator_kpUniformJacquet_of_profiles
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    {Y : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ)}
    (ι : letI := D.topology; Y ⟶ (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A)
    (hι : letI := D.topology; Function.Injective (SmoothRep.hom ι))
    (z : Subgroup.center (kpStandardLevi σ I))
    (hlt : ∀ e : Equiv.Perm (Fin m), HasKPUniformProfile hd σ D hn A Y e →
      ‖kpUniformProfileScalar hd σ χ e z‖ < 1) :
    letI := D.topology
    HasStrictAnnihilator (((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj Y).representation
      (z : kpStandardLevi σ I)) := by
  classical
  let P := Finset.univ.filter fun e : Equiv.Perm (Fin m) => HasKPUniformProfile hd σ D hn A Y e
  refine ⟨∏ e ∈ P, (X - C (kpUniformProfileScalar hd σ χ e z)), monic_prod_of_monic _ _
    (fun e _ => monic_X_sub_C _), ?_, ?_⟩
  · intro t ht
    simp only [Polynomial.IsRoot, eval_prod, eval_sub, eval_X, eval_C] at ht
    obtain ⟨e, he, hz⟩ := Finset.prod_eq_zero_iff.mp ht
    rw [sub_eq_zero.mp hz]
    exact hlt e (Finset.mem_filter.mp he).2
  · apply aeval_kpUniformJacquet_eq_zero_of_profiles A hA χ hχ hreg ι hι z
    intro e he
    simp only [Polynomial.IsRoot, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩) (sub_self _)

end Langlands.KazhdanPatterson
