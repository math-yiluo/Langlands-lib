import Langlands.Endoscopy.Weighted.DiagramUnramifiedParameter
import Langlands.Endoscopy.Weighted.DiagramPinnedDescent
import Langlands.Endoscopy.Weighted.DiagramForwardEllipticLeviProof
import Langlands.GroupScheme.Rational.QuasiSplitClosurePinningProof
import Langlands.GroupScheme.IntegralModel.HyperspecialModelTorusCentralizerProof
import Langlands.GroupScheme.Torus.SplitSubtorusRetract
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # Rational realization of the geometric centralizer comparisons -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates

universe v

variable {F : Type} [Field F]

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

namespace DiagramGeometricAlignment

variable {M : GroupScheme (Spec (CommRingCat.of F))}

/-- Use a regular rational cocharacter of a torus centralizing a maximal
split torus. This gives the descended torus itself in the pinning data. -/
theorem vectors [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom] (h : IsQuasiSplit M) :
    ∃ p : GaloisPinningData F Ω M, DiagramRationalVectors p := by
  let : Smooth M.X.hom := h.isConnectedReductive.smooth
  obtain ⟨A, a, ha, T, t, hc, hclosed, hT⟩ :=
    h.exists_maximalSplitTorus_with_torusCentralizer dynamicCentralizerReductive parabolicDynamic
  let C : TorusCentralizerTorusData a :=
    { torus := { toGrp := T, comm := hT.isCommMonObj }
      inclusion := t
      isTorus := hT
      isClosedSubgroup := hclosed
      represents := hc }
  have hs := GaloisPinningData.isSplitTorus_separableClosure C.torus C.isTorus
  have hM := connectedReductiveFieldExtensionStatement F Ω M h.isConnectedReductive
  have ht := C.isMaximalTorus_baseChange Ω
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence Ω _ hM _ hs _ ht
  let : Finite J := hJ
  let : P.IsReduced := hred
  let ν := C.regularCocharacter ha.1.1
  have hr := hP.root'_ne_zero_of_isRegularCocharacter
    (C.regularCocharacter_baseChange_isRegular Ω ha.1.1 hs)
  let q := GaloisCompatiblePinningData.ofRegularCocharacterOfLocallyOfFiniteType
    C.inclusion hP ν hr hM hs ht
  let p : GaloisPinningData F Ω M :=
    { torus := C.torus
      inclusion := C.inclusion
      isConnectedReductive := hM
      isSplitTorus := hs
      isMaximalTorus := ht
      rootIndex := J
      rootDatum := P
      isRootDatum := hP
      isReduced := hred
      base := q.pinning.base
      pinning := q.pinning.pinning }
  refine ⟨p, fun σ i => ⟨q.action σ i, ?_, q.rootVectors_compatible σ i⟩⟩
  have he (χ : characterLattice q.pinning.torus) : characterLattice.congr q.torusIso χ = χ := by
    change characterLattice.congr (Iso.refl _) χ = χ
    rw [characterLattice.congr_apply, Iso.refl_inv, Category.id_comp]
  have e := q.action_root σ i
  rw [he, he] at e
  exact e.symm

/-- A lattice equivalence between the two pinned split tori lifts to a
torus isomorphism in the same direction. -/
theorem torus (g n : DiagramPinned F Ω) (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y) :
    ∃ d : g.pin.toSplitPinning.torus ≅ n.pin.toSplitPinning.torus,
      ∀ l : g.datum.Y, l ≫ d.hom = e l := by
  obtain ⟨f, hf⟩ := IsSplitTorus.exists_hom_of_cocharacterMap
    (A := g.pin.toSplitPinning.torus) (C := n.pin.toSplitPinning.torus)
    g.pin.isSplitTorus e.toLinearMap
  obtain ⟨j, hj⟩ := IsSplitTorus.exists_hom_of_cocharacterMap
    (A := n.pin.toSplitPinning.torus) (C := g.pin.toSplitPinning.torus)
    n.pin.isSplitTorus e.symm.toLinearMap
  refine ⟨⟨f, j, ?_, ?_⟩, hf⟩
  · apply IsSplitTorus.hom_ext_of_cocharacters_over_field
      (A := g.pin.toSplitPinning.torus) g.pin.isSplitTorus
    intro l
    rw [← Category.assoc, hf, hj, Category.comp_id]
    exact e.symm_apply_apply l
  · apply IsSplitTorus.hom_ext_of_cocharacters_over_field
      (A := n.pin.toSplitPinning.torus) n.pin.isSplitTorus
    intro l
    rw [← Category.assoc, hj, hf, Category.comp_id]
    exact e.apply_symm_apply l

/-- Inner correction of a comparison changes its restriction to the
torus by conjugation in the receiving group. -/
theorem transport [CharZero F] (descent : DiagramPinnedDescentStatement.{0})
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    (g n : DiagramPinned F Ω) (hn : IsQuasiSplit n.group) (hM : IsQuasiSplit M)
    (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F Ω M)
    (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y)
    (ψ : (𝔹).obj n.group ≅ (𝔹).obj M) (hψ : DiagramInnerComparison ψ)
    (d : g.pin.toSplitPinning.torus ≅ n.pin.toSplitPinning.torus)
    (hd : ∀ l : g.datum.Y, l ≫ d.hom = e l)
    (he : CommGroupScheme.groupHom d.hom ≫ n.pin.toSplitPinning.inclusion ≫ ψ.hom = i) :
    ∃ f : n.group ≅ M, IsDiagramTorusTransport g n i f.hom e ⊤ 1 := by
  obtain ⟨p, hp⟩ := vectors hn
  obtain ⟨q, hq⟩ := vectors hM
  obtain ⟨s, r, x, hr, _, hx, -⟩ := descent p q ψ hp hq hψ
  let z : rationalPoints ((𝔹).obj M) := x ≫ ψ.hom.hom.hom
  refine ⟨s.groupIso, d, hd, baseChangeCoeffEquiv F Ω M z, Subgroup.mem_top _, ?_⟩
  have heq : (𝔹).map s.groupIso.hom =
      (((𝔹).obj n.group).innerIso x).hom ≫ ψ.hom :=
    congrArg Iso.hom (hr.symm.trans hx)
  rw [one_mul, MulEquiv.symm_apply_apply, heq, innerIso_hom_comp, ← he,
    Category.assoc, Category.assoc]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

/-- Both fibres needed to apply quasi-splitness come from the same
reductive integral model. -/
theorem integral (descent : DiagramPinnedDescentStatement.{0})
    (N : IntegralModel ↥𝒪[F] F M) (hN : IsReductive N.group)
    (g n : DiagramPinned F Ω) (hn : IsQuasiSplit n.group)
    (i : g.pin.toSplitPinning.torus.toGrp ⟶ baseChanged F Ω M)
    (e : g.datum.Y ≃ₗ[ℤ] n.datum.Y)
    (ψ : (𝔹).obj n.group ≅ (𝔹).obj M) (hψ : DiagramInnerComparison ψ)
    (d : g.pin.toSplitPinning.torus ≅ n.pin.toSplitPinning.torus)
    (hd : ∀ l : g.datum.Y, l ≫ d.hom = e l)
    (he : CommGroupScheme.groupHom d.hom ≫ n.pin.toSplitPinning.inclusion ≫ ψ.hom = i) :
    ∃ f : n.group ≅ M, IsDiagramTorusTransport g n i f.hom e ⊤ 1 := by
  have hM := IsConnectedReductive.of_iso N.genericIso.symm (hN.isConnectedReductive_algebraMap F)
  have : IsAffineHom M.X.hom := hM.isAffineHom
  have : Smooth M.X.hom := hM.smooth
  have hs := N.isQuasiSplit_of_reductive_model hM (hN.isConnectedReductive_algebraMap 𝓀[F])
  exact transport descent g n hn hs i e ψ hψ d hd he

end DiagramGeometricAlignment

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε}
  {m a h b g p n : DiagramPinned F (SeparableClosure F)} {L : DiagramLieData m a h b g}
  {C : DiagramReferenceCoordinates D L.D m.datum}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}
  {push : n.datum.Y ≃ₗ[ℤ] g.datum.Y}

/-- The two comparisons over the separable closure. On the second torus
the cocharacters go first into the ambient barred torus by `push`. -/
structure DiagramCentralizerComparisons (Q : DiagramUnramified O ε)
    (L : DiagramLieData m a h b g) (C : DiagramReferenceCoordinates D L.D m.datum)
    (n : DiagramPinned F (SeparableClosure F)) (push : n.datum.Y ≃ₗ[ℤ] g.datum.Y) where
  left : (𝔹).obj m.group ≅ (𝔹).obj Q.pair.E
  right : (𝔹).obj n.group ≅ (𝔹).obj Q.point.twist.D
  innerLeft : DiagramInnerComparison left
  innerRight : DiagramInnerComparison right
  first : m.pin.toSplitPinning.torus ≅ (𝕋).obj Q.pair.B
  second : n.pin.toSplitPinning.torus ≅ (𝕋).obj Q.torus.W
  source : m.pin.toSplitPinning.inclusion ≫ left.hom =
    CommGroupScheme.groupHom first.hom ≫ (𝔹).map Q.pair.b
  target : n.pin.toSplitPinning.inclusion ≫ right.hom =
    CommGroupScheme.groupHom second.hom ≫ (𝔹).map Q.torus.a
  first_eq : ∀ u : m.datum.Y, C.endoscopic Q (u ≫ first.hom) = u
  second_eq : ∀ u : n.datum.Y, C.fixed Q (u ≫ second.hom) = L.C.g (push u)

/-- Use the given torus coordinates to choose the charts and descend the
two geometric comparisons in their respective inner classes. -/
theorem DiagramCentralizerComparisons.realize (descent : DiagramPinnedDescentStatement.{0})
    (A : DiagramCentralizerComparisons Q L C n push)
    (hm : IsQuasiSplit m.group) (hn : n.RationalChamber)
    (twist : C.θ = L.T.θ) (projection : C.projection = L.T.π)
    (hs : ∀ y, push (S.inner y) = y) :
    ∃ U : DiagramUnramifiedCharts Q L C, Nonempty (DiagramUnramifiedAlignment U S) := by
  obtain ⟨d, hd⟩ := DiagramGeometricAlignment.torus g n S.inner
  let U : DiagramUnramifiedCharts Q L C :=
    { first := A.first
      second := d ≪≫ A.second
      first_eq := A.first_eq
      second_eq := by
        intro y
        erw [Iso.trans_hom, ← Category.assoc, hd, A.second_eq, hs] }
  have hfirst : CommGroupScheme.groupHom (Iso.refl m.pin.toSplitPinning.torus).hom ≫
      m.pin.toSplitPinning.inclusion ≫ A.left.hom = U.source := by
    change 𝟙 _ ≫ _ = _
    rw [Category.id_comp, A.source]
    rfl
  have hsecond : CommGroupScheme.groupHom d.hom ≫
      n.pin.toSplitPinning.inclusion ≫ A.right.hom = U.target := by
    rw [A.target]
    exact (Category.assoc (CommGroupScheme.groupHom d.hom)
      (CommGroupScheme.groupHom A.second.hom) ((𝔹).map Q.torus.a)).symm
  obtain ⟨f, hf⟩ := DiagramGeometricAlignment.integral descent Q.pair.ME Q.pair.modelE.1
    m m hm U.source (LinearEquiv.refl ℤ m.datum.Y) A.left A.innerLeft
    (Iso.refl _) (fun l => Category.comp_id l) hfirst
  obtain ⟨j, hj⟩ := DiagramGeometricAlignment.integral descent Q.point.model Q.point.intersection.1
    g n (quasiSplit_of_rationalChamber diagramStandardLevi n hn) U.target S.inner
    A.right A.innerRight d hd hsecond
  exact ⟨U, ⟨⟨twist, projection, f, j, hf, hj⟩⟩⟩

/-- Obtain rational centralizer identifications in charts which realize
the inverse differential, starting from geometric centralizer comparisons. -/
def DiagramGeometricAlignmentStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    {Q : DiagramUnramified O ε} {m a h b g p n : DiagramPinned F (SeparableClosure F)}
    {L : DiagramLieData m a h b g} {C : DiagramReferenceCoordinates D L.D m.datum}
    {I : DiagramInnerData L p} {S : DiagramShiftData I n} {push : n.datum.Y ≃ₗ[ℤ] g.datum.Y},
    DiagramCentralizerComparisons Q L C n push →
    IsQuasiSplit m.group → n.RationalChamber →
    C.θ = L.T.θ → C.projection = L.T.π → (∀ y, push (S.inner y) = y) →
    ∃ (P : C.Comparison Q) (R : Differential P) (U : DiagramUnramifiedCharts Q L C),
      U.Realizes R ∧ Nonempty (DiagramUnramifiedAlignment U S)


end Langlands.Endoscopy.Weighted
