import Langlands.Endoscopy.Classification.AubertFullHaar
import Langlands.Endoscopy.Classification.AubertMeasures
import Langlands.Endoscopy.Classification.LocalPrincipalVolumes
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof
import Langlands.Representation.Plancherel.RationalNormKernelTopology

/-! # Conjugation compatible full centralizer measures -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances
open Counting Langlands.Plancherel
universe b

variable {F : Type b} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

theorem torus_compactPart (T : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom T.X.hom] [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] (hT : IsTorus T) :
    HasCompactPart (rationalPoints T) :=
  HasCompactPart.of_greatest (rationalCommonNormKernel T) (torusNormKernelCompactness F T hT)
    (isOpen_rationalCommonNormKernel T) (compactSubgroup_le_rationalCommonNormKernel T)

variable {G : GroupScheme (Spec (CommRingCat.of F))} {α : G ≅ G}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem torus_range {T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom]
    (j : T ⟶ G) (hj : IsClosedSubgroup j) (hT : IsTorus T) :
    HasCompactPart (rationalPoints.map j).range := by
  have : IsClosedImmersion j.hom.hom.left := hj
  have : IsAffine T.X.left := isAffine_of_isAffineHom j.hom.hom.left
  exact HasCompactPart.range (rationalPoints.map j)
    (isClosedEmbedding_rationalPointMap F j.hom.hom).isEmbedding (torus_compactPart T hT)

private theorem orbit_preserves {L : Type b} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [SecondCountableTopology L]
    [MeasurableSpace L] [BorelSpace L] {dg : Measure L} {H K : Subgroup L}
    (h : HasCompactPart K) (e : H ≃ₜ* K)
    (m : OrbitMeasure dg H) (n : OrbitMeasure dg K)
    (he : m.dh (compactPart H) = n.dh (compactPart K)) :
    MeasurePreserving e m.dh n.dh := by
  let _ : LocallyCompactSpace K := n.closed.locallyCompactSpace
  let _ : SecondCountableTopology K := inferInstanceAs (SecondCountableTopology ↥(K : Set L))
  exact h.preserves e m.dh n.dh he

namespace OrbitalMeasures
variable (p : Regular α) (m : RegularModel α p.val)

omit [LocallyOfFiniteType G.X.hom] in
theorem neutral_compactPart : HasCompactPart (neutralPoints m.i) :=
  torus_range (identityComponentι m.Z ≫ m.i)
    ((IdentityComponent.isClosedSubgroup_identityComponentι m.Z).comp (closed p m)) m.torus

include m in
theorem full_compactPart : HasCompactPart ((rationalTwist α).centralizer p.val) := by
  have := finite p m
  let e := HaarModulus.VectorFiltration.subgroupOfContinuousMulEquiv (neutral_le p m)
  exact HasCompactPart.of_finite _ ((neutral_closed p m).preimage continuous_subtype_val)
    (commutative p m) (HasCompactPart.of_equiv e (neutral_compactPart p m))

variable {dg : Measure (rationalPoints G)} (M : OrbitalMeasures α dg)

/-- Rescale the two stabilizer measures at each point, retaining the chosen model. -/
def normalizedPair (q : Regular α) : Pair dg (neutral_le q (M.model q)) :=
  (⟨M.neutral q, M.full q, M.components q⟩ : Pair dg (neutral_le q (M.model q))).normalized
    (full_compactPart q (M.model q))

def normalized : OrbitalMeasures α dg where
  model := M.model
  neutral q := (M.normalizedPair q).neutral
  full q := (M.normalizedPair q).full
  components q := (M.normalizedPair q).components

theorem volume (q : Regular α) :
    (M.normalized.full q).dh (compactPart ((rationalTwist α).centralizer q.val)) = 1 :=
  Pair.volume (⟨M.neutral q, M.full q, M.components q⟩ : Pair dg (neutral_le q (M.model q)))
    (full_compactPart q (M.model q))

/-- An isomorphism preserves these full centralizer measures even without a
specified conjugating element. -/
theorem fullMeasures [dg.IsHaarMeasure] (A : InvolutiveGroup α) :
    FullMeasures (A.source M.normalized) := by
  intro q r _ e _
  exact orbit_preserves (full_compactPart r (M.model r)) e
    (M.normalized.full q) (M.normalized.full r) ((M.volume q).trans (M.volume r).symm)

end OrbitalMeasures

namespace Rational.Ordinary
variable {E : Auxiliary (Iso.refl G) (Iso.refl G)} {S : Stable E} (o : Ordinary S)

include o in
theorem compact (p : Regular (Iso.refl G)) :
    HasCompactPart (neutralPoints (S.projection p).i) := by
  rw [o.full p]
  exact OrbitalMeasures.full_compactPart p p.property.some

/-- Normalize the ordinary stable orbital measures without changing the ambient Haar measure. -/
def normalized : Stable E :=
  { S with measures := fun p => unitOrbit (S.measures p) (o.compact p) }

theorem ordinary : Ordinary o.normalized := ⟨o.project, o.character, o.full⟩

theorem volume (p : Regular (Iso.refl G)) :
    (o.normalized.measures p).dh (compactPart (neutralPoints (S.projection p).i)) = 1 :=
  unitOrbit_volume (S.measures p) (o.compact p)

theorem preserves (p q : Regular (Iso.refl G))
    (e : neutralPoints (S.projection p).i ≃ₜ* neutralPoints (S.projection q).i) :
    MeasurePreserving e (o.normalized.measures p).dh (o.normalized.measures q).dh := by
  exact orbit_preserves (o.compact q) e (o.normalized.measures p) (o.normalized.measures q)
    ((o.volume p).trans (o.volume q).symm)

theorem torusMeasures : o.normalized.TorusMeasures := fun p q e _ _ => o.preserves p q e

theorem coherent (h : S.Coherent) : o.normalized.Coherent := by
  intro p q c x hx
  obtain ⟨e,he,_⟩ := h p q c x hx
  exact ⟨e,he,o.preserves p q e⟩

end Rational.Ordinary
end Langlands.Endoscopy.Classification.PrincipalCuts
