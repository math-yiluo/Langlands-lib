import Langlands.Endoscopy.Weighted.DiagramUnramified
import Langlands.Endoscopy.Weighted.DiagramCentralizerFaceProof
import Langlands.Endoscopy.Weighted.DiagramCentralizerModelsProof

/-! # The defining direction on the neutral fixed torus of the diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme FixedLeviCentralizerProof

universe u v w z

attribute [local instance] twistedLeviTopology

variable {F : Type u} [Field F]

namespace DiagramOriginalDirection

/-- A defining cocharacter of a Levi factors through each maximal torus
of that Levi, including one specified independently of the parabolic. -/
theorem factor {R J : GroupScheme (Spec (CommRingCat.of F))}
    {W : CommGroupScheme (Spec (CommRingCat.of F))}
    (hJ : IsConnectedReductive J) {a : W.toGrp ⟶ J} (ha : IsMaximalTorus a)
    {i : J ⟶ R} {χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ R}
    (h : (Dynamic.centralizer χ).IsRepresentedBy i) :
    ∃ x : cocharacterLattice W, CommGroupScheme.groupHom x ≫ a ≫ i = χ := by
  let c := h.liftOfLE χ (range_le_centralizer χ)
  have hc : c ≫ i = χ := h.liftOfLE_comp _ _
  have : Mono i.hom.hom := h.1
  have hz : IsCentral c := isCentral_of_range_le_centralizer i c (by rw [hc, h.2])
  have ht : (torusCentralizer a).IsRepresentedBy a :=
    ⟨ha.2.1.mono_overHom, (maximalTorusCentralizer F J hJ W a ha).symm⟩
  have hl : SubgroupFunctor.range c ≤ torusCentralizer a := by
    rw [torusCentralizer_eq_centralizer_range]
    exact ((isCentral_iff_range_le_center c).mp hz).trans (SubgroupFunctor.center_le_centralizer _)
  refine ⟨Additive.ofMul (ht.liftOfLE c hl), ?_⟩
  change ht.liftOfLE c hl ≫ a ≫ i = χ
  rw [← Category.assoc, ht.liftOfLE_comp, hc]

end DiagramOriginalDirection

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {T : TwistedLeviModel A U m}
  {H : Type z} [Group H] [TopologicalSpace H] {r : rationalPoints G →* H} {j : Y → H}

/-- `D.G` is the original Levi in `G`. The cocharacter on the fixed torus
of the diagram defines the given parabolic in `G` and its intersection
with the connected centralizer `P.D`. -/
structure DiagramOriginalDirection (Q : DiagramUnramified O ε) (P : CentralizerPoint T r j) where
  model : CentralizerModel P
  i : Q.point.twist.D ⟶ P.D
  square : i ≫ P.incl = Q.point.twist.i ≫ m
  ambient : IsIntersectedModel P.incl model.model T.ambient
  levi : IsIntersectedModel i Q.point.model model.model
  x : cocharacterLattice Q.torus.W
  parabolic : Dynamic.parabolic ((CommGroupScheme.groupHom x ≫ Q.torus.a ≫ i) ≫ P.incl) =
    SubgroupFunctor.range ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫
      T.ambient.genericIso.hom)
  centralizer : Dynamic.centralizer ((CommGroupScheme.groupHom x ≫ Q.torus.a ≫ i) ≫ P.incl) =
    SubgroupFunctor.range m
  intersection : Dynamic.parabolic (CommGroupScheme.groupHom x ≫ Q.torus.a ≫ i) =
    (SubgroupFunctor.range ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).map T.p ≫
      T.ambient.genericIso.hom)).comap P.incl
  original : (Dynamic.centralizer (CommGroupScheme.groupHom x ≫ Q.torus.a ≫ i)).IsRepresentedBy i
  leviIntersection : SubgroupFunctor.range i = (SubgroupFunctor.range m).comap P.incl

namespace DiagramOriginalDirection

variable {Q : DiagramUnramified O ε} {P : CentralizerPoint T r j}

/-- The model on the Levi side is the one in the unramified diagram. -/
theorem exists_direction (Q : DiagramUnramified O ε) (P : CentralizerPoint T r j)
    (hm : T.levi = D.M) (ha : P.leviAdjoint = Q.point.twist.α) :
    Nonempty (DiagramOriginalDirection Q P) := by
  have hf : IsConnectedFixed P.leviAdjoint Q.point.twist.i := ha.symm ▸ Q.point.twist.neutral
  have ht : IsIntersectedModel Q.point.twist.i Q.point.model T.levi :=
    hm.symm ▸ Q.point.intersection
  obtain ⟨C, i, _, hs, -, -, -, -, hC, hi, -, -⟩ :=
    ((diagramCentralizerModels T P).2.2 _ _ hf).2 _ ht
  obtain ⟨ν, hp, hz, hq, hl, hr⟩ := diagramCentralizerFace T P C
  have h := hr _ hf _ hs
  obtain ⟨x, hx⟩ := factor Q.point.red Q.torus.maximal h
  exact ⟨C, i, hs, hC, hi, x, by rw [hx]; exact hp, by rw [hx]; exact hz,
    by rw [hx]; exact hq, by rw [hx]; exact h, h.2.trans hl⟩

theorem central (V : DiagramOriginalDirection Q P) :
    IsCentral (CommGroupScheme.groupHom V.x ≫ Q.torus.w ≫ Q.pair.s) := by
  have : Mono m.hom.hom := T.mono_hom
  apply isCentral_of_range_le_centralizer m
  rw [← Q.torus.square, Category.assoc, Category.assoc, ← V.square,
    ← Category.assoc Q.torus.a, ← Category.assoc, V.centralizer]

end DiagramOriginalDirection
end Langlands.Endoscopy.Weighted
