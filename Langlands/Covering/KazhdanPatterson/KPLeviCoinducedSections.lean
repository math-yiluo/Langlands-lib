import Langlands.Covering.KazhdanPatterson.KPLeviSmoothCoinduction
import Langlands.Covering.KazhdanPatterson.KPLeviInducedTrace
import Langlands.Covering.KazhdanPatterson.KPArchAdelicAssembly
import Langlands.Covering.KazhdanPatterson.KPLeviCompactOperator
import Langlands.Representation.Archimedean.FiniteCoverTopology
import Langlands.Global.HeckeDeterminantLocalConstancy

/-! # Dense adelic sections by evaluation in continuous coinduction -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 350000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Langlands.Archimedean
variable {H Z : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup Z] [NormedSpace ℂ Z]

namespace KPSectionRealization
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] {P : Subgroup G} (σ : ContRepresentation ℂ P Z)
  {Y : Type} [AddCommGroup Y] [Module ℂ Y] (e : Z ≃ₗ[ℂ] Y)
  {π : G →* (H →L[ℂ] H)}
local notation "F" => σ.coindV (subgroupSubtypeHom P)
local notation "A" => σ.coind (subgroupSubtypeHom P)
local notation "R" => (A).toRepresentation ℂ G _
variable (J : σ.coindV (subgroupSubtypeHom P) →L[ℂ] H) (hj : ∀ g f, π g (J f) = J (σ.coind (subgroupSubtypeHom P) g f))

/-- Evaluate smooth sections at the identity, transporting values along `e`.
The realization uses the given intertwiner on continuous coinduction. -/
def ofCoind : KPSectionRealization π Y where
  space := (smoothAlong N R).toSubmodule
  add := inferInstance
  moduleSpace := inferInstance
  action := (smoothAlong N R).toRepresentation
  eval := { toFun := fun x => e (x.val.val 1)
            map_add' := fun _ _ => map_add e _ _
            map_smul' := fun _ _ => map_smul e _ _ }
  separate x hx := by
    apply Subtype.ext
    apply Subtype.ext
    apply ContinuousMap.ext
    intro a
    change x.val.val a = 0
    have h : e (x.val.val (1 * a)) = 0 := hx a
    rw [one_mul] at h
    exact e.map_eq_zero_iff.mp h
  realize := J.toLinearMap.comp (smoothAlong N R).toSubmodule.subtype
  equivariant g x := (hj g x.val).symm

variable {N σ e J hj}
theorem ofCoind_eval (p : P) (f : (ofCoind N σ e J hj).space) :
    (ofCoind N σ e J hj).eval ((ofCoind N σ e J hj).action p.val f) =
      e (σ p (e.symm ((ofCoind N σ e J hj).eval f))) := by
  let x : F := f.val
  change e (x.val (1 * p.val)) = e (σ p (e.symm (e (x.val 1))))
  rw [e.symm_apply_apply,one_mul]
  have h : x.val (p.val * 1) = σ p (x.val 1) := x.property p 1
  rw [mul_one] at h
  exact congrArg e h

theorem ofCoind_dense [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
    [LocallyCompactSpace N] [TotallyDisconnectedSpace N] [CompleteSpace Z] (hd : DenseRange J) :
    DenseRange (ofCoind N σ e J hj).realize :=
  hd.comp (dense_smoothAlong_coind N σ).denseRange_val J.continuous

theorem ofCoind_smooth : IsSmooth ((ofCoind N σ e J hj).action.comp N.subtype) :=
  smoothAlong_smooth N R
end KPSectionRealization

namespace KPTraceCoverData
open NumberField IsDedekindDomain
open Global KTheory GlobalClassFieldTheory.Reciprocity ClosedSemidirect
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ} (C : KPTraceCoverData hζ (r+1) c)
local notation "G" => C.datum.cocycle.Extension
local notation "N" => kpFiniteAdelicCover C.datum
local notation "cov" => isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace G := C.datum.adelicTopology
private local instance : IsTopologicalGroup G := C.datum.adelic_isTopologicalGroup C.levels
private local instance : AlgebraicGeometry.LocallyOfFiniteType (kpLinearScheme K (r+1)).X.hom := by
  have := (Langlands.GroupScheme.isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  infer_instance
private local instance : LocallyCompactSpace G := (cov).locallyCompactSpace
private local instance : T2Space G := (cov).t2Space
private local instance : SecondCountableTopology G := (cov).secondCountableTopology

theorem finiteCover_totallyDisconnected : TotallyDisconnectedSpace N := by
  have h := (KPArchRadial.finiteProjection_cover C.datum C.levels C.proj).isLocalHomeomorph
  have := finiteAdelicGL_totallyDisconnectedSpace K (r+1)
  constructor
  intro s _ hs
  apply hs.isDiscrete_iff_subsingleton.mp
  apply h.isLocalHomeomorphOn.isDiscrete_of_image
  exact (isTotallyDisconnected_of_totallyDisconnectedSpace _ _
    (Set.Subset.refl _) (hs.image _ h.continuous.continuousOn)).isDiscrete

variable {C} {V : Finset (Global.FinitePlace K)} (hV : C.IsUniformOutside V) (D : C.LeviSectionFamily)
  {P : Subgroup C.datum.cocycle.Extension} (σ : ContRepresentation ℂ P Z) (e : Z ≃ₗ[ℂ] D.space)
local notation "Good" => {v : Global.FinitePlace K // v ∉ V}

/-- Each local parabolic maps into the inducing subgroup and its inducing
law agrees there with the global one, after identification of coefficients. -/
def MatchesLocalInduction : Prop :=
  ∀ v : Good,
    let L := C.tameSplit v.val (hV v).1
    letI := L.topology
    haveI := L.isTopologicalGroup
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace
      (HeightOneSpectrum.adicAbv K v.val).Completion (r+1)
    haveI := L.locallyCompactSpace
    let T := kpParabolicTriple _ L (kpFinitePlace_natCast_ne_zero (n := n) v.val) D.shape
    ∀ p : T.P, ∃ q : P, C.twistedEmbedding v.val p.val = q.val ∧
      ∀ z, e (σ q z) = (trivialRadicalCharacter T).inducingRepresentation (D.action v.val) p (e z)

variable {σ e D hV}
/-- A continuous intertwiner from continuous coinduction with dense range
provides the sections used to compute the outside Hecke action. -/
theorem AdelicUnitaryAction.hasDenseSections_of_coind [CompleteSpace Z]
    (π : C.AdelicUnitaryAction H) (hm : MatchesLocalInduction hV D σ e)
    (J : σ.coindV (subgroupSubtypeHom P) →L[ℂ] H) (hd : DenseRange J)
    (hj : ∀ g f, π.action g (J f) = J (σ.coind (subgroupSubtypeHom P) g f)) :
    π.HasDenseSections hV D := by
  have : (N).Normal := by unfold kpFiniteAdelicCover; infer_instance
  have : LocallyCompactSpace N :=
    (KPArchRadial.finiteProjection_cover C.datum C.levels C.proj).locallyCompactSpace
  have := C.finiteCover_totallyDisconnected
  refine ⟨KPSectionRealization.ofCoind N σ e J hj, KPSectionRealization.ofCoind_dense hd,
    KPSectionRealization.ofCoind_smooth, ?_⟩
  intro v p x
  obtain ⟨q,hq,he⟩ := hm v p
  rw [hq, KPSectionRealization.ofCoind_eval, he, e.apply_symm_apply]

end KPTraceCoverData
end Langlands.KazhdanPatterson
