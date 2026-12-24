import Langlands.Stabilization.Elliptic.AdelicTorusPlaces
import Langlands.ClassFieldTheory.Global.RealFundamentalClass
import Langlands.ClassFieldTheory.Global.LocalClassExtension

/-! The two idèle cocycles for the local-to-global transfer. -/

noncomputable section

open NumberField IsDedekindDomain
open scoped Classical

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global Global.AdelicFunctoriality Global.CompletionPadic Galois GaloisCohomology
open ClassFieldTheory.Global ClassFieldTheory.Local
open scoped Global.AdelicFunctoriality.FiniteExtension

attribute [local instance] relativeIdeleAction relativeIdeleClassAction
  isGalois_adicCompletion FiniteExtension.local_finite

private theorem arithmetic_spec :
    FundamentalClass.Generates arithmeticClasses ∧ FundamentalClass.Restriction arithmeticClasses ∧
    FundamentalClass.Inflation arithmeticClasses ∧
    FundamentalClass.LocalCompatibility (fun p _ => (localRelativeClassFormation.{0} p).choose)
      arithmeticClasses :=
  (fundamentalClass_exists (fun p _ => (localRelativeClassFormation.{0} p).choose)
    fun p _ => ⟨(localRelativeClassFormation.{0} p).choose_spec.2.1,
      (localRelativeClassFormation.{0} p).choose_spec.1⟩).choose_spec

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [IsGalois F E]

/-- An idèle two-cocycle on a subgroup, together with the condition that its
image in the class group represents the restricted arithmetic class. -/
def CompatibleLift {H : Type} [Group H] (d : H →* Gal(E/F)) (z : H × H → Ideles E) : Prop :=
  (∀ k l m, z (k * l, m) * z (k, l) = (d k • z (l, m)) * z (k, l * m)) ∧
    ∃ y : RelativeIdeleCocycle F E, y.cohomologyClass = arithmeticClasses F E ∧
    ∃ a : H → IdeleClassGroup (𝓞 E) E, a 1 = 1 ∧
      ∀ k l, QuotientGroup.mk (z (k, l)) * a (k * l) =
        a k * (d k • a l) * y (d k, d l)

section Finite

variable (v : HeightOneSpectrum (𝓞 F)) (q : HeightOneSpectrum (𝓞 E))
  [q.asIdeal.LiesOver v.asIdeal]

/-- Extend the local fundamental cocycle by one at every other place. -/
def finiteLift (z : CompletionUnitCocycle v q) : CompletionGalois v q × CompletionGalois v q →
    Ideles E := fun t => IdeleGroup.ofAdicCompletion (𝓞 E) E q (z t)

theorem finite_compatible (z : CompletionUnitCocycle v q)
    (hz : IsFundamentalClass (padicField v).Carrier (q.adicCompletion E)
      ((localRelativeClassFormation.{0} (residuePrime v)).choose.relative
        (padicField v) (q.adicCompletion E)) (CompletionUnitCocycle.cohomologyClass z)) :
    CompatibleLift (FundamentalClass.decompositionHom v q) (finiteLift v q z) := by
  constructor
  · intro k l m
    have h := congrArg (IdeleGroup.ofAdicCompletion (𝓞 E) E q) (z.cocycle k l m)
    rw [map_mul, map_mul] at h
    unfold finiteLift
    rw [h]
    exact congrArg (· * _) (relativeIdeleAut_decompositionHom_ofAdicCompletion v q k (z (l, m))).symm
  obtain ⟨y, hy⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F E)
  obtain ⟨a, ha⟩ := arithmetic_spec.2.2.2 F E v q (CompletionUnitCocycle.toCocycle₂ z) y hz hy
  exact ⟨y, hy, a, (LocalCocycleMap.mapData v q z y a ha).cochain_one, ha⟩

end Finite

section Two

variable {H : Type} [Group H]

/-- The normalized cochain supported at the unique pair of nonidentity
elements of a group of order two. -/
def twoCochain {M : Type} [One M] (u : M) (p : H × H) : M :=
  if p.1 = 1 ∨ p.2 = 1 then 1 else u

private theorem two_compatible (d : H →* Gal(E/F)) (u : Ideles E) (c : H) (hc : c ≠ 1)
    (hH : ∀ s : H, s = 1 ∨ s = c) (hu : d c • u = u)
    (y : RelativeIdeleCocycle F E) (hy : y.cohomologyClass = arithmeticClasses F E)
    (b : IdeleClassGroup (𝓞 E) E)
    (hb : QuotientGroup.mk u = b * (d c • b) * y (d c, d c)) :
    CompatibleLift d (twoCochain u) := by
  have hcc : c * c = 1 := (hH (c * c)).resolve_right fun h =>
    hc (mul_left_cancel (h.trans (mul_one c).symm))
  constructor
  · intro k l m
    rcases hH k with rfl | rfl <;> rcases hH l with rfl | rfl <;>
      rcases hH m with rfl | rfl <;> simp [twoCochain, hcc, hc, hu]
  refine ⟨y, hy, fun s => if s = 1 then 1 else b, by simp, ?_⟩
  intro k l
  rcases hH k with rfl | rfl <;> rcases hH l with rfl | rfl <;>
    simp [twoCochain, hcc, hc, hb] <;>
    first
      | exact (mul_one (1 * b)).symm
      | exact (one_mul b).trans (mul_one b).symm
      | exact mul_one (M := IdeleClassGroup (𝓞 E) E) _

end Two

section Real

variable (ι : PlaceEmbeddings F (AlgebraicClosure F)) (K : IntermediateField F (AlgebraicClosure F))
  [NumberField K] [IsGalois F K] (w : NumberField.InfinitePlace F)

/-- The sign idèle supported on the chosen place. -/
def signIdele : Ideles K :=
  IdeleGroup.ofCompletion (𝓞 K) K (realPlace ι K w) (-1)

theorem signIdele_fixed (s : Gal(AlgebraicClosure w.Completion/w.Completion)) :
    realRestrictHom ι K w s • signIdele ι K w = signIdele ι K w := by
  have h := (infinitePlaceEquiv_eq_self_iff _ _).mpr (realRestrict_mem_stabilizer ι K w s)
  refine (relativeIdeleAut_ofCompletion_of_eq h (-1)).trans ?_
  apply congrArg (IdeleGroup.ofCompletion (𝓞 K) K (realPlace ι K w))
  apply Units.ext
  apply (realCompletionToClosure ι K w).injective
  rw [realCompletionToClosure_coordinate_smul, ideleInfiniteCoordinate_ofCompletion_self]
  simp

theorem real_compatible (hreal : RealFundamentalClassStatement.{0}) (hw : w.IsReal)
    (hc : (realPlace ι K w).IsComplex) :
    CompatibleLift (realRestrictHom ι K w) (twoCochain (signIdele ι K w)) := by
  let d := realRestrictHom ι K w
  let c := closureConj w hw
  have hne : d c ≠ 1 := fun h => closureConj_ne_one w hw
    (real_restrict_injective ι K w hw hc (h.trans (map_one d).symm))
  obtain ⟨y, hy⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (arithmeticClasses F K)
  obtain ⟨b, hb⟩ := hreal arithmeticClasses arithmetic_spec.1 arithmetic_spec.2.1
    F K (realPlace ι K w) (d c) (isConj_embedding_mk
      (isConj_realRestrict_closureConj ι K w hw)) hne y hy
  exact two_compatible d _ c (closureConj_ne_one w hw) (eq_one_or_eq_closureConj w hw)
    (signIdele_fixed ι K w c) y hy b hb

end Real

end Langlands.Stabilization.Elliptic.TorusTransfer
