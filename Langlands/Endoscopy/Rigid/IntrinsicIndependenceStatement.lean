import Langlands.Endoscopy.Rigid.RefinedDatum
import Langlands.Endoscopy.Rigid.TransferFactor
import Langlands.Endoscopy.Rigid.PairingStatement
import Langlands.Endoscopy.TransferFactor.WeilRelativeStatements

/-! # Strongly regular matching and independence of the rigid factor (5.1) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj

universe u

/-- The pinning data of the refined datum are realized by the two pinned dual groups
and the given Weil sections. The same lattice map identifies the dual tori and is used
in the admissibility condition on the group side. -/
structure IsPinnedRigidDatum {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    {WF : Type u} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}
    (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (dG : GaloisPinningData F K XG.G) (jG : PinnedDualTorus dG →* ComplexGL L.n)
    (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (jH : PinnedDualTorus dH →* ComplexGL L.n)
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH) (s₀ sH : WF → ComplexGL L.n) : Prop where
  refined : IsRefinedEndoscopicDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s
  lattice : Function.Bijective ℓ
  topologicalGroup : IsTopologicalGroup WF
  continuous : Continuous q
  denseRange : DenseRange q
  dualG : ∃ Ĝ : Cover.PinnedDualGroup dG.toSplitPinning.rootDatum dG.toSplitPinning.base L,
    Cover.IsPinnedWeilSection (q := { q with continuous_toFun := continuous }) (D := Ĝ) (s := s₀) ∧
      jG = Ĝ.torusEmbedding ∧ xG = Ĝ.rootEmbedding ∧ IsLGroupSplitting L.group dG q jG xG s₀
  dualH : ∃ (hH : IsConnected ((fun g => (g, (1 : WF))) ⁻¹' (D.group : Set (ComplexGL L.untwisted.n × WF))))
    (Ĥ : Cover.PinnedDualGroup dH.toSplitPinning.rootDatum dH.toSplitPinning.base
      ⟨L.untwisted.n, D.group, hH⟩),
    Cover.IsPinnedWeilSection (q := { q with continuous_toFun := continuous }) (D := Ĥ) (s := sH) ∧
      jH = Ĥ.torusEmbedding ∧ xH = Ĥ.rootEmbedding ∧ IsLGroupSplitting D.group dH q jH xH sH

/-- A strongly `G`-regular matching pair. The admissible isomorphism is between the
centralizer tori, and a single conjugation after `ψ` carries the inner point to the
specified image in `G`. Thus the same conjugation identifies its full centralizer. -/
def IsStrongRigidMatch {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G H G' : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K))
    (gH : affinePoints H (CommAlgCat.of F F)) (δ' : affinePoints G' (CommAlgCat.of F F)) : Prop :=
  ∃ (T TH : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) (iH : TH.toGrp ⟶ H)
    (f : TH ⟶ T) (δH : affinePoints TH.toGrp (CommAlgCat.of F F))
    (x : affinePoints G (CommAlgCat.of F K)),
    IsMaximalTorus i ∧ IsMaximalTorus iH ∧ IsIso f ∧ IsAdmissibleEmbedding dG dH ℓ i iH f ∧
    affinePointsTarget TH.toGrp iH (CommAlgCat.of F F) δH = gH ∧
    (affinePointsTarget TH.toGrp iH (CommAlgCat.of F K)).range =
      pointCentralizer (GaloisPoint.extend F K H gH) ∧
    let δ := affinePointsTarget T.toGrp i (CommAlgCat.of F F)
      (affinePointsTarget TH.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F) δH)
    x * ψ (GaloisPoint.extend F K G' δ') * x⁻¹ = GaloisPoint.extend F K G δ ∧
    (affinePointsTarget T.toGrp i (CommAlgCat.of F K)).range =
      pointCentralizer (GaloisPoint.extend F K G δ)

/-- Kaletha, Proposition 5.6, first assertion. For a pinned refinement and a strongly
regular matching pair, the stable-conjugacy law for `Δ` implies independence of (5.1)
from all the witnesses in `IsRigidFactorValue`. -/
def RigidFactorIntrinsicIndependenceStatement : Prop :=
  ∀ (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]
    [IsGalois F K] (inv : cohomology (unitsModule F K) 2 → RationalModIntegers),
    IsLocalInvariant F K inv → ∀ (W : UExtension F K), W.IsCanonical inv →
    ∀ iotaT : TorusFamily W, IsKalethaTorusFamily inv W iotaT →
    ∀ (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
      (WF : Type u) [Group WF] [TopologicalSpace WF] (L : MatrixLGroup WF)
      (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
      (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
      (hXG : XG.IsValid K) (dG : GaloisPinningData F K XG.G)
      (jG : PinnedDualTorus dG →* ComplexGL L.n)
      (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
      [IsAffineHom XH.Gbar.X.hom] (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
      (jH : PinnedDualTorus dH →* ComplexGL L.n)
      (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
      (ℓ : cocharacterLattice dH.toSplitPinning.torus →+
        cocharacterLattice dG.toSplitPinning.torus)
      (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH) (s₀ sH : WF → ComplexGL L.n),
      IsPinnedRigidDatum D q XG dG jG xG XH hXH dH jH xH ℓ ζ s s₀ sH →
      ∀ (Δ : affinePoints XH.G (CommAlgCat.of F F) → affinePoints XG.G (CommAlgCat.of F F) → ℂ),
      IsRigidStableFactor iotaT hsurj XG hXG dG XH hXH dH ℓ s Δ →
      ∀ (t : RigidInnerTwist W XG.G XG.z) (gH : affinePoints XH.G (CommAlgCat.of F F))
        (δ' : t.target.affinePoints (CommAlgCat.of F F)) (v v' : ℂ),
        IsStrongRigidMatch dG dH ℓ (isoPoints t.iso).symm gH δ' →
        IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v →
        IsRigidFactorValue iotaT hsurj XG hXG dG XH hXH dH ℓ s t Δ gH δ' v' → v = v'

end Langlands.Endoscopy.Rigid
