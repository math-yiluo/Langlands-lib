import Langlands.Endoscopy.Weighted.DiagramMatchingParameter
import Langlands.Endoscopy.Weighted.DiagramForwardRepresentatives
import Langlands.Endoscopy.Weighted.DiagramForwardRestrictedTransport
import Langlands.Endoscopy.Weighted.DiagramDescentTransport
import Langlands.Endoscopy.Weighted.DiagramShiftTransportProof
import Langlands.Endoscopy.Weighted.UnramifiedTwistComparisonProof
import Langlands.Endoscopy.Weighted.HyperspecialMatching

/-! # Common Levi representatives at the integral twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField RationalLie
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open Langlands.Endoscopy.Weighted.Unramified
open scoped GeometricLie

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

section Integral

variable {G : GroupScheme (Spec (CommRingCat.of F))} {M : IntegralModel ↥𝒪[F] F G}
  {X : Type v} {B : TwistedSpace (G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}

/-- The corrected transporter and the two models obtained by intersecting
with the original hyperspecial subgroup. -/
structure DiagramIntegralTwist (T : HyperspecialTwistData M B) (y : G.affinePoints 𝔸) where
  δ : Aut G
  action : (B.ad (B.conj y⁻¹ T.base)).toMonoidHom = G.affinePointsTarget δ.asIso.hom 𝔸
  H : GroupScheme (Spec (CommRingCat.of F))
  j : H ⟶ G
  fixed : IsConnectedFixed δ j
  d : G.affinePoints 𝔸
  neutral : d ∈ T.N
  unit : y * d ∈ unramifiedUnit M
  point : B.conj (y * d)⁻¹ T.base = B.conj y⁻¹ T.base
  central : ∀ σ : Γ, (σ • (y * d))⁻¹ * (y * d) ∈ twistCenter (B.ad T.base).toMonoidHom
  c : G ≅ G
  q : T.D ≅ H
  conjugates : G.affinePointsTarget c.hom 𝔸 = (MulAut.conj (y * d)).toMonoidHom
  integral : Nonempty (M.Iso M c)
  square : q.hom ≫ j = T.i ≫ c.hom
  source : IntegralModel ↥𝒪[F] F T.D
  target : IntegralModel ↥𝒪[F] F H
  first : IsIntersectedModel T.i source M
  second : IsIntersectedModel j target M
  comparison : Nonempty (source.Iso target q)
  rational : source.integralPoints.map (rationalPoints.map q.hom) = target.integralPoints
  unramified : (unramifiedUnit source).map (T.D.affinePointsTarget q.hom 𝔸) = unramifiedUnit target

theorem diagramIntegralTwist_exists (hG : IsConnectedReductive G) (hM : IsReductive M.group)
    (hbound : letI : IsAffineHom G.X.hom := hG.isAffineHom
              WaldspurgerGroupBound F G)
    (T : HyperspecialTwistData M B) (hT : T.base ∈ T.unit)
    (y : G.affinePoints 𝔸) (hy : y ∈ twistLocus Γ ⊤ T.I) (hu : B.conj y⁻¹ T.base ∈ T.unit) :
    Nonempty (DiagramIntegralTwist T y) := by
  obtain ⟨_, δ, _, hδ, _, ⟨H, j, hj⟩, _⟩ :=
    transportedTwist F G hG M hM hbound T y hy
  obtain ⟨d, hd, hk, he, hz, c, q, hc, hi, hq, S, P, hs, hp, hm, hr, hu'⟩ :=
    unramifiedTwistComparison F G hG M hM hbound T hT y hy hu δ hδ H j hj
  exact ⟨⟨δ, hδ, H, j, hj, d, hd, hk, he, hz, c, q, hc, hi, hq, S, P, hs, hp, hm, hr, hu'⟩⟩

/-- Keep the pinning and change the embedding of the centralizer. -/
theorem DiagramIntegralTwist.transport [IsAffineHom G.X.hom]
    {T : HyperspecialTwistData M B} {y : G.affinePoints 𝔸} (C : DiagramIntegralTwist T y)
    {m a h b g p n : DiagramPinned F Ω} {L : DiagramLieData m a h b g}
    {I : DiagramInnerData L p} (S : DiagramShiftData I n)
    (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F Ω G) (u : n.group ⟶ G)
    (hu : (n.group.affinePointsTarget u 𝔸).range = T.N)
    (ht : IsDiagramTorusTransport g n i u S.inner T.N 1) :
    IsDiagramTorusTransport g n i (u ≫ C.c.hom) S.inner T.N y ∧
    (n.group.affinePointsTarget (u ≫ C.c.hom) 𝔸).range = T.N.map (MulAut.conj y).toMonoidHom := by
  obtain ⟨S', _, hi, _, _, _, _, hm⟩ := diagramShiftTransport S (Iso.refl n.group)
  specialize hm i u (u ≫ C.c.hom) C.c (Category.id_comp _)
  dsimp only at hm
  rw [hu] at hm
  obtain ⟨⟨e, he, a, ha, h⟩, hN⟩ := hm ht y C.d C.neutral C.conjugates
  refine ⟨⟨e, fun l => (he l).trans (hi l), a, ha, ?_⟩, hN⟩
  let R := GroupScheme.baseChange (algebraBaseMap F Ω)
  exact (congrArg (fun j : n.pin.torus.toGrp ⟶ n.group =>
    CommGroupScheme.groupHom e.hom ≫ R.map j ≫ R.map (u ≫ C.c.hom))
    (Category.comp_id n.pin.inclusion).symm).trans h

end Integral

attribute [local instance] affineSource affineTarget affineFixed affineEndo affineGroup

/-- A single family in the smaller Levi gives rational class representatives
in every integral twist, through the corrected centralizer embeddings. -/
def DiagramCommonClassesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v},
    let K := SeparableClosure F
    let Δ := K ≃ₐ[F] K
    let 𝕂 := CommAlgCat.of F K
    ∀ {B : TwistedSpace (D.G.affinePoints 𝕂) X} {O : DiagramOrigin Z B}
      {ε : D.H.affinePoints 𝕂} {Q : DiagramUnramified O ε}
      {m a h b g p n : DiagramPinned F K}
      {L : DiagramLieData m a h b g} {C : DiagramReferenceCoordinates D L.D m.datum}
      {P : C.Comparison Q} {U : DiagramUnramifiedCharts Q L C}
      {I : DiagramInnerData L p} {S : DiagramShiftData I n}
      {A : DiagramUnramifiedAlignment U S} {R : Differential P}
      {gamma u₀ : D.H.affinePoints 𝕂} (J : DiagramMatchingParameter A R gamma u₀),
    letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
    WaldspurgerGroupBound F D.G → IsQuasiSplit b.group →
    p.RationalChamber → n.RationalChamber → S.Based →
    ∃ r s : DiagramPinned F K, ∃ E : DiagramForwardEllipticFace I r,
    ∃ T : DiagramForwardRestrictedShift S E s, ∃ V : Set s.lie, ∃ W : Set n.lie,
      IsQuasiSplit r.group ∧ T.IdentifiesClasses J.q.1 J.q.2 ∧
      T.CommonRepresentatives J.q.1 V W J.q.2 ∧
      let D₀ := Q.point.twist
      let i := U.target ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map D₀.i
      ∀ y ∈ twistLocus Δ ⊤ D₀.I, B.conj y⁻¹ D₀.base ∈ D₀.unit →
        Nonempty (DiagramIntegralTwist D₀ y) ∧
        ∀ H : DiagramIntegralTwist D₀ y,
          let f := A.inclusion ≫ H.c.hom
          let l := leviLieTransport K f
          let j := twistRationalMap F D.G
          let O' := transportedClass Δ (lieOrbit D₀.N J.Z₀) y
          let N := rationalConjugate j D₀.N y
          IsDiagramTorusTransport g n i f S.inner D₀.N y ∧
          IsDiagramTorusTransport g s i (T.face.incl ≫ f) T.small.inner D₀.N y ∧
          Set.BijOn l W O' ∧
          ∀ x ∈ V,
            let X := lieClassPoint K s.group x
            let Z := fun k => l (Lie.targetMapLinear T.face.incl F (X k))
            Function.Injective Z ∧ Set.range Z ⊆ O' ∧
            (∀ v ∈ O', ∃ k, ∃ a ∈ N, a • Z k = v) ∧
            (∀ k k', ∀ a ∈ N, a • Z k = Z k' → k = k')


end Langlands.Endoscopy.Weighted
