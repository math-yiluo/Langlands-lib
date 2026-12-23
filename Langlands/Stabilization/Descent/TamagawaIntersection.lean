import Langlands.Stabilization.Descent.TamagawaTwist

/-! # The intersection with the connected fixed dual torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u v w

namespace Tamagawa

/-- Identity component of a subgroup viewed in the ambient group. -/
def neutralIn {T : Type*} [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    (H : AddSubgroup T) : AddSubgroup T :=
  (AddSubgroup.connectedComponentOfZero H).map H.subtype

variable {F : Type u} [Field F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
  {i : I ⟶ G} (R : TorusResolution i) (θ : ambientX R ≃+ ambientX R)
  (U V : Type v) [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (S T : Type w) [AddCommGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S]
  [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]

/-- Exponential diagrams for the inclusion of the connected invariant dual
centre in the dual torus. The difference operators are `1 - θ⁻¹`. -/
structure TwistExponential where
  p : U →+ S
  q : V →+ T
  continuousP : Continuous p
  continuousQ : Continuous q
  openP : IsOpenMap p
  openQ : IsOpenMap q
  ontoP : Function.Surjective p
  ontoQ : Function.Surjective q
  discreteP : DiscreteTopology p.ker
  discreteQ : DiscreteTopology q.ker
  u : ambientX R →+ U
  v : Additive (torusCharacters R).C →+ V
  injU : Function.Injective u
  injV : Function.Injective v
  periodsP : u.range = p.ker
  periodsQ : v.range = q.ker
  L : U →L[ℝ] V
  σ : S →+ T
  embedding : Topology.IsEmbedding σ
  square : ∀ x, q (L x) = σ (p x)
  lattice : ∀ a, L (u a) = v (Additive.ofMul a.toMul.val)
  δ : U →L[ℝ] U
  ε : V →L[ℝ] V
  E : T →+ T
  actP : ∀ a, δ (u a) = u (a - θ.symm a)
  actQ : ∀ x, q (ε x) = E (q x)
  equivariant : ∀ x, ε (L x) = L (δ x)
  imageQ : q.ker.map ε.toLinearMap.toAddMonoidHom =
    (MonoidHom.toAdditive (torusCharacters R).g).range.map v

end Tamagawa

open Tamagawa

/-- The component order and the relative-index formula on p. 914 in the
exponential presentation of the two dual tori. -/
def TamagawaIntersectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F]
    {I G : GroupScheme (Spec (CommRingCat.of F))} [Smooth I.X.hom] [IsAffineHom I.X.hom]
    {i : I ⟶ G} (R : TorusResolution i) [Module.Free ℤ (ambientX R)]
    [Module.Finite ℤ (ambientX R)] (θ : ambientX R ≃+ ambientX R),
    Function.Injective (thetaRestriction R θ) →
    ∀ (U V : Type v) [NormedAddCommGroup U] [NormedSpace ℝ U]
      [NormedAddCommGroup V] [NormedSpace ℝ V]
      (S T : Type w) [AddCommGroup S] [TopologicalSpace S] [IsTopologicalAddGroup S]
      [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
      (D : TwistExponential R θ U V S T),
    let Z := (neutralIn D.E.ker).comap D.σ
    let k := Nat.card (Z ⧸ AddSubgroup.connectedComponentOfZero Z)
    let d := AddMonoidHom.id (ambientX R) - θ.symm.toAddMonoidHom
    k = d.range.relIndex (fullRestriction R).ker ∧ 0 < k ∧
      ((thetaRestriction R θ).range.relIndex (fullRestriction R).range : ℝ) = splitDet θ / k

end Langlands.Stabilization.Descent
