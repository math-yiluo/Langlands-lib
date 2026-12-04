import Langlands.Covering.KazhdanPatterson.KPUniformSelfJacquetFiltration
import Langlands.Covering.KazhdanPatterson.KPLeviSelfJacquetMultiplicity
import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof

/-! # Cuspidal induction from a uniform covered Levi with regular central characters -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General
open GeneralLinear (BlockShape)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by an element normalizing the uniform covered Levi preserves its center. -/
theorem conj_mem_center_kpStandardLevi {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (z : Subgroup.center (kpStandardLevi σ I)) :
    ∃ h : g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g ∈ kpStandardLevi σ I,
      (⟨_, h⟩ : kpStandardLevi σ I) ∈ Subgroup.center (kpStandardLevi σ I) := by
  have hz : ((z : kpStandardLevi σ I) : σ.Extension) ∈ kpStandardLevi σ I :=
    (z : kpStandardLevi σ I).property
  refine ⟨(hg _).mp hz, ?_⟩
  rw [Subgroup.mem_center_iff]
  intro y
  have hy : g * (y : σ.Extension) * g⁻¹ ∈ kpStandardLevi σ I := by
    apply (hg _).mpr
    simpa [mul_assoc] using y.property
  have hcomm := Subgroup.mem_center_iff.mp z.property ⟨_, hy⟩
  have hcomm' : (g * (y : σ.Extension) * g⁻¹) * ((z : kpStandardLevi σ I) : σ.Extension) =
      ((z : kpStandardLevi σ I) : σ.Extension) * (g * (y : σ.Extension) * g⁻¹) :=
    congrArg Subtype.val hcomm
  apply Subtype.ext
  change (y : σ.Extension) * (g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g) =
    g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g * (y : σ.Extension)
  have := congrArg (fun t => g⁻¹ * t * g) hcomm'
  simp only [mul_assoc, inv_mul_cancel_left] at this
  simpa [mul_assoc] using this

/-- The central element `g⁻¹ z g` of the uniform covered Levi. -/
def kpUniformCenterConj {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (z : Subgroup.center (kpStandardLevi σ I)) : Subgroup.center (kpStandardLevi σ I) :=
  ⟨⟨_, (conj_mem_center_kpStandardLevi hd σ hg z).1⟩,
    (conj_mem_center_kpStandardLevi hd σ hg z).2⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem coe_kpUniformCenterConj {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (z : Subgroup.center (kpStandardLevi σ I)) :
    (((kpUniformCenterConj hd σ hg z : kpStandardLevi σ I)) : σ.Extension) =
      g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g := rfl

/-- A character of the center of the uniform covered Levi is regular when its conjugates by
the canonical lifts of distinct block permutations are distinct. -/
def IsKPUniformRegularCharacter (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ) : Prop :=
  ∀ e e' : Equiv.Perm (Fin m),
    (∀ z, χ (kpUniformCenterConj hd σ (kpUniformPermutationLift_normalizes_standard hd σ e) z) =
      χ (kpUniformCenterConj hd σ (kpUniformPermutationLift_normalizes_standard hd σ e') z)) →
    e = e'

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by an element of the Levi fixes its central elements. -/
theorem kpUniformCenterConj_of_mem {g : σ.Extension} (hgI : g ∈ kpStandardLevi σ I)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (z : Subgroup.center (kpStandardLevi σ I)) : kpUniformCenterConj hd σ hg z = z := by
  apply Subtype.ext
  apply Subtype.ext
  change g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g = _
  have hcomm := congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨g, hgI⟩)
  change g * ((z : kpStandardLevi σ I) : σ.Extension) =
    ((z : kpStandardLevi σ I) : σ.Extension) * g at hcomm
  rw [mul_assoc, ← hcomm, inv_mul_cancel_left]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by `g` agrees on the center with conjugation by any `g'` with
`g⁻¹ g'` in the Levi. -/
theorem kpUniformCenterConj_eq_of_inv_mul_mem {g g' : σ.Extension}
    (hgg' : g⁻¹ * g' ∈ kpStandardLevi σ I)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (hg' : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g'⁻¹ * x * g' ∈ kpStandardLevi σ I)
    (z : Subgroup.center (kpStandardLevi σ I)) :
    kpUniformCenterConj hd σ hg z = kpUniformCenterConj hd σ hg' z := by
  let h : kpStandardLevi σ I := ⟨g⁻¹ * g', hgg'⟩
  have hc := congrArg Subtype.val (Subgroup.mem_center_iff.mp
    (kpUniformCenterConj hd σ hg z).property h)
  change g⁻¹ * g' * (g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g) =
    g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g * (g⁻¹ * g') at hc
  apply Subtype.ext
  apply Subtype.ext
  change g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g =
    g'⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g'
  have hc' : g'⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g' =
      (g⁻¹ * g')⁻¹ * (g⁻¹ * ((z : kpStandardLevi σ I) : σ.Extension) * g) * (g⁻¹ * g') := by
    group
  have key : ∀ h c : σ.Extension, h * c = c * h → c = h⁻¹ * c * h := by
    intro h c hhc
    rw [mul_assoc, ← hhc, inv_mul_cancel_left]
  rw [hc']
  exact key _ _ hc

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scalar_eq_of_linearMap {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) {v : V} (hv : T v ≠ 0) {a b : ℂ}
    (h : T (a • v) = b • T v) : a = b := by
  rw [map_smul] at h
  exact smul_left_injective ℂ hv h

/-- An isomorphism with a conjugate identifies the conjugated central character. -/
theorem centralCharacter_conj_eq_of_iso
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : letI := D.topology; Nontrivial A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (hiso : letI := D.topology; Nonempty (A ≅ (conjugationFunctor g hg).obj A))
    (z : Subgroup.center (kpStandardLevi σ I)) :
    χ z = χ (kpUniformCenterConj hd σ hg z) := by
  let : TopologicalSpace σ.Extension := D.topology
  refine hiso.elim fun f => ?_
  refine (exists_ne (0 : A)).elim fun v hv => ?_
  let T : A →ₗ[ℂ] A := (SmoothRep.hom f.hom).toLinearMap
  have hfv : T v ≠ 0 := by
    intro h0
    apply hv
    have h1 : SmoothRep.hom (f.hom ≫ f.inv) v = SmoothRep.hom f.inv (T v) := rfl
    rw [f.hom_inv_id, h0] at h1
    exact h1.trans (map_zero (SmoothRep.hom f.inv))
  have hint : T (A.representation (z : kpStandardLevi σ I) v) =
      A.representation (kpUniformCenterConj hd σ hg z : kpStandardLevi σ I) (T v) :=
    Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom f.hom)
      (z : kpStandardLevi σ I) v
  have h2 : T ((χ z : ℂ) • v) = (χ (kpUniformCenterConj hd σ hg z) : ℂ) • T v :=
    ((congrArg T (hχ z v)).symm.trans hint).trans (hχ _ (T v))
  exact Units.ext (scalar_eq_of_linearMap T hfv h2)

/-- A regular central character forces the multiplicity-one hypothesis on Weyl conjugates. -/
theorem mem_kpStandardLevi_of_conj_iso_of_regular
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : letI := D.topology; Nontrivial A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (g : σ.Extension) (hgW : KPWeylAssociate σ I I g)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (hiso : letI := D.topology; Nonempty (A ≅ (conjugationFunctor g hg).obj A)) :
    g ∈ kpStandardLevi σ I := by
  obtain ⟨e, he⟩ := exists_kpUniformPermutationLift_inv_mul_mem hd σ g hgW hg
  have h1mem : kpUniformPermutationLift hd σ 1 ∈ kpStandardLevi σ I := by
    rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
    exact (kpUniformPermutationLift_mem_iff hd σ 1).mpr rfl
  have hle : e = 1 := by
    apply hreg
    intro z
    rw [← kpUniformCenterConj_eq_of_inv_mul_mem hd σ he hg, kpUniformCenterConj_of_mem hd σ h1mem,
      ← centralCharacter_conj_eq_of_iso hd σ D A hA χ hχ hg hiso z]
  subst hle
  have h2 := (kpStandardLevi σ I).mul_mem h1mem ((kpStandardLevi σ I).inv_mem he)
  rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h2

/-- Induction from the uniform covered Levi of an irreducible cuspidal representation with
regular central character has finite length and an irreducible socle of multiplicity one. -/
theorem kpUniformInduction_isIrreducibleSocle_of_regular
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hirr : letI := D.topology; A.IsIrreducible)
    (hcusp : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ) :
    letI := D.topology
    let P := (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj A
    P.HasFiniteLength ∧ ∃ V : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ),
      IsIrreducibleSocle P.representation V.representation ∧
        HasJordanHolderMultiplicity P.obj V.obj 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  intro P
  have hfin : P.HasFiniteLength :=
    (kpLeviCuspidalTheory F (m * d) n σ D hn Finset.univ).2.1 I (Finset.subset_univ I) A hirr hcusp
  have hnt : Nontrivial A :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ I)) A.representation.asModule
  have hmult := kpLeviJacquetInduction_multiplicity_one kpLeviCuspidalGeometricLemma σ D hn
    (Finset.subset_univ I) A hirr hcusp
    (fun g hgW hg hiso => mem_kpStandardLevi_of_conj_iso_of_regular hd σ D A hnt χ hχ hreg
      g hgW hg hiso)
  exact ⟨hfin, kpLeviInduction_socle_of_selfJacquetMultiplicityOne σ D hn (Finset.subset_univ I)
    A hirr hfin hmult⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Conjugation by an element normalizing the uniform covered Levi, as an endomorphism of the
center of that Levi. -/
def kpUniformCenterConjHom {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
    Subgroup.center (kpStandardLevi σ I) →* Subgroup.center (kpStandardLevi σ I) where
  toFun := kpUniformCenterConj hd σ hg
  map_one' := by
    apply Subtype.ext
    apply Subtype.ext
    change g⁻¹ * 1 * g = 1
    group
  map_mul' x y := by
    apply Subtype.ext
    apply Subtype.ext
    change g⁻¹ * (((x : kpStandardLevi σ I) : σ.Extension) * ((y : kpStandardLevi σ I) : σ.Extension))
        * g = (g⁻¹ * ((x : kpStandardLevi σ I) : σ.Extension) * g) *
        (g⁻¹ * ((y : kpStandardLevi σ I) : σ.Extension) * g)
    group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp]
theorem kpUniformCenterConjHom_apply {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (z : Subgroup.center (kpStandardLevi σ I)) :
    kpUniformCenterConjHom hd σ hg z = kpUniformCenterConj hd σ hg z := rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A central scalar action transports backwards along an isomorphism of smooth
representations. -/
theorem central_smul_of_iso {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : SmoothRep.{0, u, u} ℂ G} (e : X ≅ Y) (c : Subgroup.center G → ℂ)
    (hY : ∀ (z : Subgroup.center G) (v : Y), Y.representation (z : G) v = c z • v)
    (z : Subgroup.center G) (v : X) : X.representation (z : G) v = c z • v := by
  have hinj : ∀ x y : X, SmoothRep.hom e.hom x = SmoothRep.hom e.hom y → x = y := by
    intro x y hxy
    have hx : SmoothRep.hom (e.hom ≫ e.inv) x = SmoothRep.hom e.inv (SmoothRep.hom e.hom x) := rfl
    have hy : SmoothRep.hom (e.hom ≫ e.inv) y = SmoothRep.hom e.inv (SmoothRep.hom e.hom y) := rfl
    rw [e.hom_inv_id] at hx hy
    exact hx.trans ((congrArg (SmoothRep.hom e.inv) hxy).trans hy.symm)
  apply hinj
  rw [map_smul]
  exact (Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom e.hom) (z : G) v).trans
    (hY z _)

/-- A conjugate of a representation with central character `χ` has the conjugated central
character. -/
theorem conjugationFunctor_obj_central
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    {g : σ.Extension}
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) :
    letI := D.topology
    ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : (conjugationFunctor g hg).obj A),
      ((conjugationFunctor g hg).obj A).representation (z : kpStandardLevi σ I) v =
        ((χ.comp (kpUniformCenterConjHom hd σ hg)) z : ℂ) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  intro z v
  exact hχ (kpUniformCenterConj hd σ hg z) v

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Regularity makes the conjugated central characters indexed by distinct block permutations
distinct. -/
theorem injective_centralConj_of_regular
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hreg : IsKPUniformRegularCharacter hd σ χ) :
    Function.Injective fun e : Equiv.Perm (Fin m) =>
      χ.comp (kpUniformCenterConjHom hd σ (kpUniformPermutationLift_normalizes_standard hd σ e)) := by
  intro e e' h
  exact hreg e e' fun z => DFunLike.congr_fun h z

/-- The self-Jacquet module of the induction of a cuspidal representation with regular central
character has a filtration whose graded pieces are the conjugates by the canonical block
permutation lifts, and these pieces have pairwise distinct central characters. -/
theorem kpUniformSelfJacquet_centralFiltration
    (hgeo : KPLeviCuspidalGeometricLemmaStatement.{u})
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (z : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (z : kpStandardLevi σ I) v = (χ z : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    let hI : I ⊆ Finset.univ := Finset.subset_univ _
    let V := (kpLeviJacquet σ D hn hI).obj ((kpLeviInduction σ D hn hI).obj A)
    ∃ (l : ℕ) (s : ObjectRepFiltration V.obj l) (ρ : Fin l ≃ Equiv.Perm (Fin m)),
      (∀ j, Nonempty (s.smoothGradedObject j ≅
        (conjugationFunctor (kpUniformPermutationLift hd σ (ρ j))
          (kpUniformPermutationLift_normalizes_standard hd σ (ρ j))).obj A)) ∧
      Function.Injective (fun j => χ.comp (kpUniformCenterConjHom hd σ
        (kpUniformPermutationLift_normalizes_standard hd σ (ρ j)))) ∧
      ∀ (j : Fin l) (z : Subgroup.center (kpStandardLevi σ I)) (v : s.gradedRepresentation j),
        (s.gradedRepresentation j).ρ (z : kpStandardLevi σ I) v =
          ((χ.comp (kpUniformCenterConjHom hd σ
            (kpUniformPermutationLift_normalizes_standard hd σ (ρ j)))) z : ℂ) • v := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro hI V
  refine (kpUniformSelfJacquetFullFiltration hd σ D hn hgeo A hA).elim fun l hl => ?_
  refine hl.elim fun s hs => ?_
  refine hs.elim fun ρ hρ => ?_
  refine ⟨l, s, ρ, hρ, ?_, ?_⟩
  · exact (injective_centralConj_of_regular hd σ χ hreg).comp ρ.injective
  · intro j z v
    refine (hρ j).elim fun e => ?_
    exact central_smul_of_iso e _
      (conjugationFunctor_obj_central hd σ D A χ hχ
        (kpUniformPermutationLift_normalizes_standard hd σ (ρ j))) z v

end Langlands.KazhdanPatterson
