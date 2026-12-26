import Langlands.Endoscopy.Global.Auxiliary
import Langlands.Endoscopy.Global.PlaceMatching

/-! # Realized ordinary transfer data and local image loci -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

attribute [local instance] Component.pointTopology

/-- Compact subgroups on the actual local components, maximal at infinity. -/
structure TransferLevels (G : GlobalKGroup F) where
  K : ∀ v i, Subgroup (((G.localGroup v).component i).points)
  compact : ∀ v i, IsCompact (K v i : Set ((G.localGroup v).component i).points)
  maximal : ∀ v, (∃ w, v = .inl w) → ∀ i,
    ∀ L : Subgroup ((G.localGroup v).component i).points,
      IsCompact (L : Set ((G.localGroup v).component i).points) → K v i ≤ L → L = K v i

namespace TransferLevels

variable {G : GlobalKGroup F} {Z : GlobalCentralTorus G}

/-- The levels agree with the chosen integral subgroups outside the finite set. -/
def IntegralOutside (K : TransferLevels G) (E : Finset (Place F)) : Prop :=
  ∀ p, Sum.inr p ∉ E → ∀ j, K.K (.inr p) j = G.integral p j

/-- The source tests depend only on the group, levels and central character. -/
def tests (K : TransferLevels G) (ζ : Z.Character) : PlaceTests F := fun v =>
  LocalTestData.source ζ v (K.K v) (K.compact v) (K.maximal v)

end TransferLevels

variable {S : Setting F} {D : S.Datum} {Z : GlobalCentralTorus S.G}

/-- Realized datum with the auxiliary extension, central character and choices of levels. -/
structure TransferSetup (R : Realization D) (ζ : Z.Character) where
  aux : R.Auxiliary
  central : aux.Central Z
  targetCharacter : central.torus.Character
  character : central.IsTargetCharacter ζ targetCharacter
  sourceLevels : TransferLevels S.G
  targetLevels : TransferLevels aux.H

namespace TransferSetup

variable {R : Realization D} {ζ : Z.Character} (T : TransferSetup R ζ)

abbrev source := T.sourceLevels.tests ζ

/-- The designated component of the auxiliary group over the completion. -/
abbrev target : PlaceTests F := fun v =>
  { I := Unit
    inhabited := inferInstance
    finite := inferInstance
    C := fun _ => T.aux.localTarget v
    Z := T.central.torus.LocalPoints v
    embed := fun _ => rationalPoints.map ((T.central.torus.localTorus v).embed (T.aux.localIndex v))
    central := fun _ z x => commute_of_mem_center
      ((T.central.torus.localTorus v).central (T.aux.localIndex v) _ z) x
    χ := T.targetCharacter.localCharacter v
    K := fun _ => T.targetLevels.K v (T.aux.localIndex v)
    compact := fun _ => T.targetLevels.compact v (T.aux.localIndex v)
    maximal := fun h _ => T.targetLevels.maximal v h (T.aux.localIndex v) }

/-- Evaluate the original character on the projection of the single-place element. -/
def projectedCharacter (v : Place F) (z : T.central.torus.LocalPoints v) : ℂˣ :=
  letI : IsAffine T.central.torus.Z.toGrp.X.left := T.central.torus.induced.isAffine
  ζ.character (affinePointsTarget T.central.torus.Z.toGrp (CommGroupScheme.groupHom T.central.project)
    (CommAlgCat.of F (Adeles F)) (AdelicGroupPoints.ofPlaceContinuous F T.central.torus.Z.toGrp v
      (T.central.torus.toPlacePoints v z)))

theorem target_character (v : Place F) (z : T.central.torus.LocalPoints v) :
    (T.target v).χ z = T.central.extendedCharacter.localCharacter v z * T.projectedCharacter v z :=
  T.character.localCharacter T.central v z

/-- Both factors of the central character occur inversely on tests upstairs. -/
theorem target_eval (v : Place F) (f : (T.target v).Test) (z : T.central.torus.LocalPoints v)
    (x : (T.aux.localTarget v).points) :
    (T.target v).eval () ((T.target v).embed () z * x) f =
      ((T.central.extendedCharacter.localCharacter v z)⁻¹ : ℂˣ).val *
        ((T.projectedCharacter v z)⁻¹ : ℂˣ).val * (T.target v).eval () x f := by
  rw [LocalTestData.eval_central, T.target_character, mul_inv]
  rfl

/-- Strong `G`-regularity of the image in the quasi-split inner form, without
requiring that it come from a rational point of the given inner forms. -/
def regular (v : Place F) (q : (T.target v).Index) : Prop :=
  ∃ (e : R.AdmissibleTorus v) (t : rationalPoints e.source.torus.toGrp),
    rationalPoints.map e.source.inclusion t = T.aux.localProjectionPoints v q.2.val ∧
    S.StronglyRegularAt v (e.point t)

/-- The projection to the endoscopic group enters the image relation at every place. -/
def locus (v : Place F) : LocalLocus (T.source v) (T.target v) where
  regular := {q | T.regular v q}
  image q p := T.aux.IsImage v q.2.val p.1 p.2.val

theorem regular_of_image {v : Place F} {q : (T.target v).Index} {p : (T.source v).Index}
    (h : (T.locus v).image q p) : q ∈ (T.locus v).regular := by
  obtain ⟨e, t, ht, hr, _⟩ := h
  exact ⟨e, t, ht, hr⟩

/-- Global conditions on the finite exceptional set and the actual group models. -/
structure GoodOutside (E : Finset (Place F)) : Prop where
  admissible : S.IsAdmissible E
  relevant : R.IsRelevant
  datum : S.IsUnramifiedOutside D E
  auxiliary : T.aux.IsUnramifiedOutside E
  sourceIntegral : T.sourceLevels.IntegralOutside E
  targetIntegral : T.targetLevels.IntegralOutside E

/-- Unramified auxiliary data supply the reductive integral model for the target
level by its agreement with the integral subgroup. -/
theorem GoodOutside.targetHyperspecial {E : Finset (Place F)} (h : T.GoodOutside E)
    (p : FinitePlace F) (hp : Sum.inr p ∉ E) : (T.target (.inr p)).Hyperspecial := by
  intro j
  obtain ⟨M, hM, hi⟩ := (h.auxiliary p hp).2.2.1
  exact ⟨M, hM, hi.trans (h.targetIntegral p hp (T.aux.localIndex (.inr p))).symm⟩

theorem GoodOutside.mono {E V : Finset (Place F)} (h : T.GoodOutside E) (he : E ⊆ V) :
    T.GoodOutside V where
  admissible := h.admissible.mono he
  relevant := h.relevant
  datum := h.datum.mono he
  auxiliary := h.auxiliary.mono T.aux he
  sourceIntegral p hp := h.sourceIntegral p (fun e => hp (he e))
  targetIntegral p hp := h.targetIntegral p (fun e => hp (he e))

/-- A realized source and target with their orbital measures and finite rational
transversals. The factor argument uses normalized orbital integrals. -/
def matrix (a : T.source.Source) (b : T.target.Target)
    (d : ∀ v, (T.locus v).Factors) (r : ∀ v q, (T.locus v).Classes q) : PlaceMatching a b where
  locus := T.locus
  factors := d
  classes := r

end TransferSetup
end Langlands.Endoscopy.Global
