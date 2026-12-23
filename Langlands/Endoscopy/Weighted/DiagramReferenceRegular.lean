import Langlands.Endoscopy.Weighted.DiagramMatchingParameter
import Langlands.Endoscopy.Weighted.DiagramAmbientRegularProof
import Langlands.Endoscopy.Weighted.DiagramToralTransportProof
import Langlands.GroupScheme.Absolute.RegularPerturbation
import Langlands.GroupScheme.Rational.ParabolicPointConjugation

/-! # Ambient root tests in the original reference tori -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates DiagramUnramifiedAlignment

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {m a h b g : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData m a h b g} {C : DiagramReferenceCoordinates D L.D m.datum}
  {P : C.Comparison Q}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F Ω
local notation "𝔹" => GroupScheme.baseChange (baseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

/-- The geometric quotient viewed as a morphism of commutative groups. -/
abbrev DiagramReference.quotientMap (D : DiagramReference F) :
    (𝕋).obj D.T ⟶ (𝕋).obj D.U := Additive.ofMul D.ξ

/-- Evaluation of a geometric character on a coefficient point. -/
def diagramCharacterValue {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (χ : characterLattice ((𝕋).obj T)) (t : affinePoints T.toGrp 𝔸) : Ω :=
  Lie.characterValue χ (rationalCoeffEquiv Ω (baseChanged F Ω T.toGrp)
    ((baseChangeCoeffEquiv F Ω T.toGrp).symm t))

/-- The orbit sum as a character of the original torus. -/
def DiagramReferenceCoordinates.OrbitCharacter
    (L : DiagramLieData m a h b g) (C : DiagramReferenceCoordinates D L.D m.datum)
    (α : L.D.I) (χ : characterLattice ((𝕋).obj D.T)) : Prop :=
  ∀ x, latticePairing _ χ (C.source x) = diagramRootSum (D := L.D) L.T.θ
    (Function.minimalPeriod L.T.θ.indexEquiv α) α x

/-- The signed restricted roots at `ν`, and avoidance of the signed
root hyperplanes by the representatives of `gamma` in the quotient torus. -/
def DiagramReferenceRegular (L : DiagramLieData m a h b g)
    (C : DiagramReferenceCoordinates D L.D m.datum)
    (ν : affinePoints D.T.toGrp 𝔸) (gamma : D.H.affinePoints 𝔸) : Prop :=
  Set.range g.datum.datum.root' =
    (fun α => (L.D.datum.root' α).comp L.C.g) ''
      {α | ∃ χ, OrbitCharacter L C α χ ∧ diagramCharacterValue χ ν = diagramRootSign L.C Ω α} ∧
  ∀ u : affinePoints D.U.toGrp 𝔸, ∀ r,
    gamma = MulAut.conj r (affinePointsTarget D.U.toGrp D.u 𝔸 u) →
    ∀ α (χ : characterLattice ((𝕋).obj D.U)),
      OrbitCharacter L C α (D.quotientMap ≫ χ) →
      diagramCharacterValue χ u ≠ diagramRootSign L.C Ω α

namespace DiagramReferenceRegular

variable {T U : CommGroupScheme (Spec (CommRingCat.of F))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem pull (f : (𝕋).obj T ⟶ (𝕋).obj U) (χ : characterLattice ((𝕋).obj U))
    (t : affinePoints T.toGrp 𝔸) :
    diagramCharacterValue (f ≫ χ) t =
      diagramCharacterValue χ (diagramExtensionPoints (CommGroupScheme.groupHom f) t) := by
  unfold diagramCharacterValue
  erw [Lie.characterValue_comp]
  simp only [diagramExtensionPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem conj {M : GroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ M} {j : U.toGrp ⟶ M} {x : M.affinePoints 𝔸}
    {d : (𝕋).obj T ≅ (𝕋).obj U} (h : GeometricLie.ConjugatesTori Ω i j x d)
    (t : affinePoints T.toGrp 𝔸) :
    affinePointsTarget U.toGrp j 𝔸 (diagramExtensionPoints (CommGroupScheme.groupHom d.hom) t) =
      MulAut.conj x (affinePointsTarget T.toGrp i 𝔸 t) := by
  let z := (baseChangeCoeffEquiv F Ω T.toGrp).symm t
  have hc :
      rationalPoints.map ((𝔹).map j) (rationalPoints.map (CommGroupScheme.groupHom d.hom) z) =
      rationalPoints.map (((𝔹).obj M).innerIso (GeometricLie.sectionOver Ω x)).hom
        (rationalPoints.map ((𝔹).map i) z) := by
    simp only [rationalPoints.map_apply, Category.assoc]
    exact congrArg (fun f : baseChanged F Ω T.toGrp ⟶ baseChanged F Ω M => z ≫ f.hom.hom) h
  have he := congrArg (baseChangeCoeffEquiv F Ω M) hc
  erw [baseChangeCoeffEquiv_map, rationalPoints_map_innerIso,
    ← DiagramToralTransportProof.baseChangeCoeffEquiv_symm_eq_sectionOver] at he
  simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul, map_inv,
    baseChangeCoeffEquiv_map, z, MulEquiv.apply_symm_apply] at he
  exact he

variable (R : Differential P)

/-- The endoscopic character transported to the reference torus. -/
def reference (χ : m.datum.X) : characterLattice ((𝕋).obj D.U) :=
  characterLattice.congr Q.pair.d (R.endoChar χ)

theorem reference_value (χ : m.datum.X) (t : affinePoints Q.pair.B.toGrp 𝔸) :
    diagramCharacterValue (reference (L := L) R χ)
      (diagramExtensionPoints (CommGroupScheme.groupHom Q.pair.d.hom) t) =
        ((values (L := L) R t χ).toMul : Ω) := by
  rw [← pull, reference, characterLattice.congr_apply, Iso.hom_inv_id_assoc]
  rfl

theorem reference_pair (χ : m.datum.X) (y : m.datum.Y) :
    latticePairing _ (reference (L := L) R χ) (C.target y) = m.datum.datum.toLinearMap χ y := by
  obtain ⟨w, rfl⟩ := P.bijective.2 y
  have he : C.target (C.endoscopic Q w) = cocharacterLattice.congr Q.pair.d w :=
    C.target.apply_symm_apply _
  rw [he, reference, latticePairing_congr, R.pairB]

theorem orbit (hp : C.projection = L.T.π) (α : L.D.I) (χ : m.datum.X)
    (hn : IsDiagramNorm L.T α χ) :
    OrbitCharacter L C α (D.quotientMap ≫ reference (L := L) R χ) := by
  intro x
  have he : C.target (L.T.π x) = C.source x ≫ D.quotientMap := by
    rw [← hp]
    exact C.target.apply_symm_apply _
  rw [← hn, ← reference_pair (L := L) R, he, latticePairing_apply, latticePairing_apply]
  exact congrArg (gmEndEquiv Ω) (Category.assoc _ _ _).symm

theorem unique {α : L.D.I} {χ ψ : characterLattice ((𝕋).obj D.T)}
    (hχ : OrbitCharacter L C α χ) (hψ : OrbitCharacter L C α ψ) : χ = ψ := by
  have hs := GaloisPinningData.isSplitTorus_separableClosure D.T D.maxT.1
  have : (latticePairing ((𝕋).obj D.T)).IsPerfPair := hs.isPerfPair_latticePairing
  apply (LinearMap.IsPerfPair.bijective_left (latticePairing _)).injective
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := C.source.surjective y
  exact (hχ x).trans (hψ x).symm

/-- The two tests pass to the charts of any compatible differential. -/
theorem regular (hp : C.projection = L.T.π) {gamma : D.H.affinePoints 𝔸}
    (hr : DiagramReferenceRegular L C Q.coordinate.ν gamma) :
    DiagramUnramifiedAlignment.Regular L R gamma := by
  constructor
  · unfold HasDiagramCentralizerRoots
    rw [hr.1]
    apply congrArg (Set.image _)
    ext α
    obtain ⟨χ, hn, -⟩ := DiagramAmbientRegular.existsUnique_norm L.T α
    have eval (ψ : m.datum.X) :
        diagramCharacterValue (D.quotientMap ≫ reference (L := L) R ψ) Q.coordinate.ν =
          ((values (L := L) R Q.pair.e ψ).toMul : Ω) := by
      rw [pull]
      exact (congrArg (diagramCharacterValue (reference (L := L) R ψ))
        Q.coordinate.image).trans (reference_value R ψ _)
    constructor
    · rintro ⟨ρ, hρ, he⟩
      refine ⟨χ, hn, ?_⟩
      rw [← eval, unique (orbit R hp α χ hn) hρ]
      exact he
    · rintro ⟨ψ, hψ, he⟩
      exact ⟨_, orbit R hp α ψ hψ, (eval ψ).trans he⟩
  · intro t r hγ α χ hn
    let x := D.Hsc.affinePointsTarget (D.l ≫ D.j) 𝔸 Q.pair.h
    have he : gamma = MulAut.conj (r * x⁻¹)
        (affinePointsTarget D.U.toGrp D.u 𝔸
          (diagramExtensionPoints (CommGroupScheme.groupHom Q.pair.d.hom) t)) := by
      rw [conj Q.pair.conjH, map_mul, MulAut.mul_apply, map_inv]
      exact hγ.trans (congrArg (MulAut.conj r) ((MulAut.conj x).symm_apply_apply _).symm)
    rw [← reference_value]
    exact hr.2 _ _ he α _ (orbit R hp α χ hn)

end DiagramReferenceRegular


end Langlands.Endoscopy.Weighted
