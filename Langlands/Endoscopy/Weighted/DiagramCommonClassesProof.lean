import Langlands.Endoscopy.Weighted.DiagramCommonClasses
import Langlands.Endoscopy.Weighted.DiagramForwardRepresentativesProof
import Langlands.Endoscopy.Weighted.DiagramForwardRestrictedTransportProof
import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestrictionProof
import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.Endoscopy.Weighted.DiagramDescentTransportProof
import Langlands.Endoscopy.Weighted.DiagramIsogenyProof
import Langlands.Endoscopy.Weighted.DescentParametrizationProof

/-! # A single family of representatives for all integral twists -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison CharZeroLocalField RationalLie
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open Langlands.Endoscopy.Weighted.Unramified
open scoped GeometricLie

universe v

namespace DiagramCommonClassesProof

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- The generic fibre of the closed model embedding is closed. -/
private theorem closed [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {H : GroupScheme (Spec (CommRingCat.of F))}
    {M : IntegralModel ↥𝒪[F] F G} {P : IntegralModel ↥𝒪[F] F H}
    {i : H ⟶ G} (hi : IsIntersectedModel i P M) : IsClosedSubgroup i := by
  obtain ⟨e, he⟩ := hi.2.1
  have h := IsClosedSubgroup.iso_comp P.genericIso.symm
    ((he.baseChange (Spec.algebraMap ↥𝒪[F] F)).comp_iso M.genericIso)
  rw [e.generic_comm, Iso.symm_hom, Iso.inv_hom_id_assoc] at h
  exact h

/-- Composition with the chosen isomorphism preserves the geometric image. -/
private theorem image {H L : GroupScheme (Spec (CommRingCat.of F))}
    (q : L ≅ H) (i : H ⟶ G) :
    (L.affinePointsTarget (q.hom ≫ i) 𝔸).range = (H.affinePointsTarget i 𝔸).range := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨x ≫ q.hom.hom.hom, ?_⟩
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  · rintro ⟨x, rfl⟩
    refine ⟨x ≫ q.inv.hom.hom, ?_⟩
    rw [affinePointsTarget_apply, affinePointsTarget_apply, Category.assoc, ← Grp.comp_hom_hom,
      Iso.inv_hom_id_assoc]

/-- Compose the chart into the twisted centralizer with its actual embedding. -/
private theorem include_chart [IsAffineHom G.X.hom]
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {g n : DiagramPinned F Ω} (q : n.group ≅ H) (i : H ⟶ G)
    {j : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F Ω H}
    {e : g.datum.Y ≃ₗ[ℤ] n.datum.Y} (h : IsDiagramTorusTransport g n j q.hom e ⊤ 1) :
    IsDiagramTorusTransport g n (j ≫ (GroupScheme.baseChange (algebraBaseMap F Ω)).map i)
      (q.hom ≫ i) e (H.affinePointsTarget i 𝔸).range 1 := by
  let B := GroupScheme.baseChange (algebraBaseMap F Ω)
  obtain ⟨d, hd, a, _, ha⟩ := h
  refine ⟨d, hd, _, ⟨a, rfl⟩, ?_⟩
  let t := (baseChangeCoeffEquiv F Ω H).symm a
  have ht : t ≫ (B.map i).hom.hom =
      (baseChangeCoeffEquiv F Ω G).symm (H.affinePointsTarget i 𝔸 a) := by
    apply (baseChangeCoeffEquiv F Ω G).injective
    exact (baseChangeCoeffEquiv_map F Ω i t).trans (by simp only [t, MulEquiv.apply_symm_apply])
  rw [one_mul] at ha
  rw [one_mul, B.map_comp, ← Category.assoc _ (B.map q.hom), ← Category.assoc,
    ha, Category.assoc, innerIso_hom_comp, ht, Category.assoc]

/-- The rational subgroup is independent of the presentation of rational points. -/
private theorem rational (N : Subgroup (G.affinePoints 𝔸)) (y : G.affinePoints 𝔸) :
    rationalConjugate (twistRationalMap F G) N y =
      rationalConjugate (GaloisPoint.extend F Ω G) N y := by
  ext z
  rw [mem_rationalConjugate_iff, mem_rationalConjugate_iff]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rationalCoeffEquiv F G x, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨u, rfl⟩ := (rationalCoeffEquiv F G).surjective x
    exact ⟨u, rfl⟩

/-- Carry indexed representatives through the differential, keeping the indices. -/
private theorem carry [CharZero F] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (g : DiagramPinned F Ω) (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F Ω G)
    (x : Ω ⊗[ℤ] g.datum.Y) (Z₀ : Additive (lieKernel G Ω))
    (n : DiagramPinned F Ω) (f : n.group ⟶ G) (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y)
    (N : Subgroup (G.affinePoints 𝔸)) (y : G.affinePoints 𝔸)
    (hZ : Z₀ ∈ diagramTorusImages g i (diagramToralPoint g.datum Ω x))
    (ht : IsDiagramTorusTransport g n i f e N y) (hf : IsClosedSubgroup f)
    (hr : (n.group.affinePointsTarget f 𝔸).range = N.map (MulAut.conj y).toMonoidHom)
    {Idx : Type} (X : Idx → n.lie)
    (hX : LieOrbitRepresentatives (rationalPoints n.group)
      (stableToralClass n.pin (diagramToralPoint n.datum Ω (e.toLinearMap.baseChange Ω x))) X) :
    let W := stableToralClass n.pin (diagramToralPoint n.datum Ω (e.toLinearMap.baseChange Ω x))
    let l := leviLieTransport Ω f
    let C := transportedClass Γ (lieOrbit N Z₀) y
    let A := rationalConjugate (twistRationalMap F G) N y
    let Z := fun k => l (X k)
    Set.BijOn l W C ∧ Function.Injective Z ∧ Set.range Z ⊆ C ∧
      (∀ v ∈ C, ∃ k, ∃ a ∈ A, a • Z k = v) ∧
      ∀ k k', ∀ a ∈ A, a • Z k = Z k' → k = k' := by
  intro W l C A Z
  have hsub : Set.range X ⊆ W := by
    rintro _ ⟨k, rfl⟩
    exact hX.mem k
  have hcov : ∀ v ∈ W, ∃ u ∈ Set.range X,
      ∃ r : Lie.AffinePoints n.group F, adjoint n.group F r u = v := by
    intro v hv
    obtain ⟨k, r, he⟩ := hX.covers v hv
    exact ⟨X k, ⟨k, rfl⟩, AffineWeil.sectionsCoeffEquiv F n.group r, he⟩
  have hsep : ∀ u ∈ Set.range X, ∀ v ∈ Set.range X, ∀ r : Lie.AffinePoints n.group F,
      adjoint n.group F r u = v → u = v := by
    rintro _ ⟨k, rfl⟩ _ ⟨j, rfl⟩ r he
    obtain ⟨a, rfl⟩ := (AffineWeil.sectionsCoeffEquiv F n.group).surjective r
    exact congrArg X (hX.separates k j ⟨a, he⟩)
  obtain ⟨hb, _, _, _, hh, hs⟩ :=
    diagramDescentTransport g i x Z₀ n f e N y (Set.range X) hZ ht hf hr hsub hcov hsep
  have hinj : Function.Injective Z := by
    intro k j he
    have he' := hb.injOn (hX.mem k) (hX.mem j) he
    exact hX.separates k j ⟨1, (one_smul _ _).trans he'⟩
  refine ⟨hb, hinj, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hb.mapsTo (hX.mem k)
  · intro v hv
    obtain ⟨_, ⟨_, ⟨k, rfl⟩, rfl⟩, a, ha, he⟩ := hh v hv
    exact ⟨k, a, by rw [show A = _ from rational N y]; exact ha, he⟩
  · intro k j a ha he
    apply hinj
    rw [show A = _ from rational N y] at ha
    exact hs _ ⟨X k, ⟨k, rfl⟩, rfl⟩ _ ⟨X j, ⟨j, rfl⟩, rfl⟩ a ha he

end DiagramCommonClassesProof

attribute [local instance] affineSource affineTarget affineFixed affineEndo affineGroup

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000 in
open DiagramCommonClassesProof in
/-- The representatives chosen in the elliptic Levi work simultaneously
for the corrected embeddings at every integral twist. -/
theorem diagramCommonClasses : DiagramCommonClassesStatement.{v} := by
  intro F _ _ _ _ _ D Z X K Δ 𝕂 B O ε Q m a h b g p n L C P U I S A R gamma u₀ J
    hbound _ hp hn hS
  let D₀ := Q.point.twist
  let i := U.target ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map D₀.i
  have : Smooth D.G.X.hom := D.redG.smooth
  have : IsAffineHom D₀.D.X.hom := Q.point.red.isAffineHom
  have hcl : IsClosedSubgroup A.inclusion :=
    IsClosedSubgroup.iso_comp A.right (DiagramCommonClassesProof.closed Q.point.intersection)
  have him : (n.group.affinePointsTarget A.inclusion (CommAlgCat.of F K)).range = D₀.N :=
    DiagramCommonClassesProof.image A.right D₀.i
  have htr : IsDiagramTorusTransport g n i A.inclusion S.inner D₀.N 1 :=
    include_chart A.right D₀.i A.second
  obtain ⟨s₁, z, hsplit, _⟩ := J.parameter
  obtain ⟨ψ, hψ, _⟩ := diagramIsogeny.{0} L.T L.P L.first L.second
  obtain ⟨hne, _, ⟨Z', hZ', _⟩, hd⟩ := J.descent
  obtain ⟨hreg, hZ, _, hreal⟩ := (hd Z' hZ').2 s₁ z hsplit
  rw [← J.vector] at hZ
  obtain ⟨_, hq, hcentral, _⟩ := hreal ψ hψ
  let u := s₁ J.product.x
  let v := (z J.product.y).1
  let w := (z J.product.y).2
  let t := diagramSecondCoordinates K L.C (u, v, w)
  have hpair : z J.product.y = (v, w) := Prod.mk.eta.symm
  rw [hpair] at hreg hZ
  obtain ⟨r, hr, ⟨E⟩⟩ := diagramForwardEllipticLevi I hp
  obtain ⟨s, ⟨T⟩⟩ := diagramForwardShiftRestriction S E hS hn
  let V := stableToralClass s.pin (T.small.point u v w)
  let W := stableToralClass n.pin (S.point u v w)
  have hrep : T.IdentifiesClasses J.q.1 J.q.2 ∧ T.CommonRepresentatives J.q.1 V W J.q.2 := by
    rw [hq] at hne ⊢
    exact diagramForwardRepresentatives T hr u v w hreg J.q.2 hcentral hne
  refine ⟨r, s, E, T, V, W, hr, hrep.1, hrep.2, ?_⟩
  intro _ _ y hy hu
  refine ⟨diagramIntegralTwist_exists D.redG D.redM hbound D₀ Q.point.unit y hy hu, ?_⟩
  intro H
  let f := A.inclusion ≫ H.c.hom
  obtain ⟨ht, hN⟩ := H.transport S i A.inclusion him htr
  refine ⟨ht, diagramForwardRestrictedTransport T i f D₀.N y hN ht, ?_⟩
  obtain ⟨⟨x₀, hx₀⟩, _, _, _, _, _, _, _, _, hreps⟩ := hrep.2
  have hall := fun x hx => carry g i t J.Z₀ n f S.inner D₀.N y hZ ht
    (hcl.comp_iso H.c) hN
    (fun k => Lie.targetMapLinear T.face.incl F (lieClassPoint K s.group x k))
    (hreps x hx).2.2.1
  exact ⟨(hall x₀ hx₀).1, fun x hx => (hall x hx).2⟩

end Langlands.Endoscopy.Weighted
