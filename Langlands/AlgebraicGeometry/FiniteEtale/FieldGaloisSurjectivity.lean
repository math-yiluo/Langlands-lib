import Langlands.AlgebraicGeometry.FiniteEtale.FieldPointGaloisAction
import Langlands.AlgebraicGeometry.FiniteEtale.OpenImmersionExtension
import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
import Mathlib.FieldTheory.Galois.Profinite

/-! # The Galois action on the finite étale fibre functor of a field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped FintypeCatDiscrete

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

namespace Langlands.AlgebraicGeometry.FiniteEtale

open PointTopology (AffineCoordinateRing affineSchemeOverIso affineCoordinateSpecMap
  affineRingPointEquiv ringTestMap ringTestMap_affineRingPointEquiv ringTestMap_comp)

section

variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] {S : Scheme.{u}}
  (j : Spec (.of K) ⟶ S) {s : Spec (.of Ω) ⟶ S} (h : Spec.algebraMap K Ω ≫ j = s)
  (hs : ∀ Y : Cover S, Finite (Fiber s Y))

/-- The field-point Galois action with a specified name for the composite geometric point. -/
def fieldPointGaloisActionAt : Gal(Ω/K) →* FundamentalGroup s hs := by
  subst s
  exact fieldPointGaloisAction j hs

/-- On each geometric fibre the action is precomposition with the field automorphism. -/
theorem fieldPointGaloisActionAt_smul_left (σ : Gal(Ω/K)) (Y : Cover S) (x : Fiber s Y) :
    (fieldPointGaloisActionAt j h hs σ • x).left =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ x.left := by
  subst s
  rfl

/-- Transporting the geometric point by its defining equality preserves continuity. -/
theorem continuous_fieldPointGaloisActionAt [IsAlgClosed Ω] :
    Continuous (fieldPointGaloisActionAt j h hs) := by
  subst s
  exact continuous_fieldPointGaloisAction j hs

end

/-- A pointed morphism sends the loop of a field automorphism to the loop of its restriction
of scalars, since both act by the same precomposition on geometric points. -/
theorem fundamentalGroupMap_fieldPointGaloisActionAt
    {K L Ω : Type u} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
    {S T : Scheme.{u}} (b : T ⟶ S) (j : Spec (.of K) ⟶ S) (j' : Spec (.of L) ⟶ T)
    {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω) ⟶ T}
    (hs : Spec.algebraMap K Ω ≫ j = s) (ht : Spec.algebraMap L Ω ≫ j' = t)
    (h : t ≫ b = s) (fs : ∀ Y : Cover S, Finite (Fiber s Y))
    (ft : ∀ Y : Cover T, Finite (Fiber t Y)) (σ : Gal(Ω/L)) :
    fundamentalGroupMap b t s h ft fs (fieldPointGaloisActionAt j' ht ft σ) =
      fieldPointGaloisActionAt j hs fs (σ.restrictScalars K) := by
  apply fundamentalGroup_ext
  intro Y x
  apply Over.OverMorphism.ext
  rw [fundamentalGroupMap_smul_left, fieldPointGaloisActionAt_smul_left,
    fieldPointGaloisActionAt_smul_left, Category.assoc, pullbackFiberEquiv_apply_left_fst]
  rfl

/-- For an algebraic closure that is Galois over the field, its automorphisms induce every
element of the finite étale fundamental group of the field spectrum. -/
def FieldGaloisSurjectivityStatement : Prop :=
  ∀ (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [IsGalois K Ω],
    Function.Surjective
      (fieldPointGaloisActionAt (K := K) (Ω := Ω) (𝟙 _)
        (Category.comp_id (Spec.algebraMap K Ω)) (geometricFiberFinite _))

private theorem connectedSpace_of_connectedCover {K Ω : Type u} [Field K] [Field Ω]
    [Algebra K Ω] (Y : Cover (Spec (.of K))) [PreGaloisCategory.IsConnected Y]
    (x : Fiber (Spec.algebraMap K Ω) Y) : ConnectedSpace Y.obj.left := by
  have : Nonempty (Spec (.of Ω)) := inferInstance
  refine connectedSpace_iff_clopen.mpr ⟨Nonempty.map x.left this, ?_⟩
  intro U hU
  by_cases h : U = ∅
  · exact Or.inl h
  let V : Y.obj.left.Opens := ⟨U, hU.isOpen⟩
  have : IsClosedImmersion V.ι := IsClosedImmersion.of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact hU.isClosed)
  let Z := cover (V.ι ≫ Y.obj.hom)
  let v : Z ⟶ Y := ObjectProperty.homMk (Over.homMk V.ι)
  have : Mono v := (coverToScheme _).mono_of_mono_map (inferInstanceAs (Mono V.ι))
  have hn : IsInitial Z → False := by
    intro hZ
    have hEmpty := isInitial_iff_isEmpty.mp ⟨hZ.isInitialObj (coverToScheme _) _⟩
    obtain ⟨z⟩ := (Set.nonempty_iff_ne_empty.mpr h).to_subtype
    exact hEmpty.false z
  have : IsIso v := PreGaloisCategory.IsConnected.noTrivialComponent Z v hn
  have : IsIso V.ι := inferInstanceAs (IsIso ((coverToScheme _).map v))
  have hV := range_eq_univ V.ι
  rw [Scheme.Opens.range_ι] at hV
  exact Or.inr hV

/-- On a connected finite étale cover of the field, any two lifts of the geometric point
are embeddings of one finite field extension and differ by an ambient Galois automorphism. -/
private theorem exists_galois_smul_eq_of_isConnected
    (K Ω : Type u) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Normal K Ω]
    (Y : Cover (Spec (.of K))) [PreGaloisCategory.IsConnected Y]
    (x y : Fiber (Spec.algebraMap K Ω) Y) :
    ∃ σ : Gal(Ω/K), fieldPointGaloisActionAt (𝟙 _) (Category.comp_id (Spec.algebraMap K Ω))
      (geometricFiberFinite _) σ • x = y := by
  let : IsAffine Y.obj.left := isAffine_of_isAffineHom Y.obj.hom
  let A := AffineCoordinateRing K Y.obj
  let i := affineSchemeOverIso K Y.obj
  have hfinite : IsFinite (Spec.algebraMap K A) := by
    rw [affineCoordinateSpecMap]
    infer_instance
  have hetale : Etale (Spec.algebraMap K A) := by
    rw [affineCoordinateSpecMap]
    infer_instance
  let : Module.Finite K A := RingHom.finite_algebraMap.mp ((IsFinite.SpecMap_iff _).mp hfinite)
  let : Algebra.Etale K A := RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp hetale)
  let a := affineRingPointEquiv K A Ω (x ≫ i.hom)
  let b := affineRingPointEquiv K A Ω (y ≫ i.hom)
  have : Nontrivial A := a.toRingHom.domain_nontrivial
  have : ConnectedSpace Y.obj.left := connectedSpace_of_connectedCover Y x
  let homeo := Y.obj.left.isoSpec.hom.homeomorph
  have : ConnectedSpace (PrimeSpectrum A) := homeo.surjective.connectedSpace homeo.continuous
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : Subsingleton (PrimeSpectrum A) := PreconnectedSpace.trivial_of_discrete
  have : IsReduced A := Algebra.FormallyUnramified.isReduced_of_field K A
  let : Field A := (PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mp ‹_›).toField
  let f : a.fieldRange →ₐ[K] Ω := b.comp a.equivFieldRange.symm.toAlgHom
  let τ := f.liftNormal Ω
  let σ : Gal(Ω/K) := AlgEquiv.ofBijective τ (AlgHom.normal_bijective K Ω Ω τ)
  have hσ : σ.toAlgHom.comp a = b := by
    ext z
    change τ (a z) = b z
    have hz := f.liftNormal_commutes Ω (a.equivFieldRange z)
    change τ (a z) = b (a.equivFieldRange.symm (a.equivFieldRange z)) at hz
    simpa only [AlgEquiv.symm_apply_apply] using hz
  refine ⟨σ, ?_⟩
  rw [← cancel_mono i.hom]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left, fieldPointGaloisActionAt_smul_left, Category.assoc]
  have hpoint : ringTestMap K σ.toAlgHom ≫ (x ≫ i.hom) = (y ≫ i.hom) := by
    calc
      _ = ringTestMap K (σ.toAlgHom.comp a) := by
        rw [ringTestMap_comp, show a = _ from rfl, ringTestMap_affineRingPointEquiv]
      _ = _ := by
        rw [hσ]
        exact ringTestMap_affineRingPointEquiv K (y ≫ i.hom)
  exact congrArg (fun p : PointTopology.RingPoint K (PointTopology.ringTest K A) Ω => p.left)
    hpoint

/-- Fibre transitivity and compactness of the Krull Galois group give surjectivity on
automorphisms of the finite étale fibre functor. -/
theorem fieldGaloisSurjectivity : FieldGaloisSurjectivityStatement.{u} := by
  intro K Ω _ _ _ _ _
  let s := Spec.algebraMap K Ω
  let hs (Y : Cover (Spec (.of K))) := geometricFiberFinite s Y
  obtain ⟨hG, hF⟩ := geometricGaloisFiberFunctor s hs
  let F := fiberFunctor s hs
  let G := Gal(Ω/K)
  let α := fieldPointGaloisActionAt (𝟙 _) (Category.comp_id s) hs
  let (Y : Cover (Spec (.of K))) : MulAction G (F.obj Y) := MulAction.compHom (F.obj Y) α
  let : PreGaloisCategory.IsNaturalSMul F G := {
    naturality g _ _ f x := (smul_naturality s hs f (α g) x).symm
  }
  let (Y : Cover (Spec (.of K))) : ContinuousSMul G (F.obj Y) :=
    MulAction.continuousSMul_compHom
      (continuous_fieldPointGaloisActionAt (𝟙 _) (Category.comp_id s) hs)
  have htrans (Y : Cover (Spec (.of K))) [PreGaloisCategory.IsGalois Y] :
      MulAction.IsPretransitive G (F.obj Y) :=
    ⟨exists_galois_smul_eq_of_isConnected K Ω Y⟩
  have hα : PreGaloisCategory.toAut F G = α := by
    ext g : 1
    exact fundamentalGroup_ext (fun _ _ => rfl)
  change Function.Surjective α
  rw [← hα]
  exact PreGaloisCategory.toAut_surjective_of_isPretransitive F G htrans

end Langlands.AlgebraicGeometry.FiniteEtale
