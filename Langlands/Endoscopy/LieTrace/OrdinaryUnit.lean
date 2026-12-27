import Langlands.Endoscopy.LieTrace.OrdinaryGeometry
import Langlands.Endoscopy.LieTrace.Transfer
import Langlands.Endoscopy.Weighted.HyperspecialExponential
import Langlands.Endoscopy.Cover.PinnedDualGroup

/-! # The ordinary Lie algebra unit identity in characteristic zero -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LocalDuality LieKernel HarmonicAnalysis MeasureTheory TransferFactor Parameter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie
  LieKernel.Instances ValuativeRel

universe u

section Duality

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- Realize both dual tori by pinned complex dual groups, with the given identification
on cocharacters respecting the roots as linear forms on the full lattices. -/
structure OrdinaryContext.PinnedDuality (C : OrdinaryContext K G G H) : Prop where
  ambient : ∃ (A : Cover.PinnedDualGroup C.pinS.toSplitPinning.rootDatum
      C.pinS.toSplitPinning.base C.L), ∃ s,
    IsLGroupSplitting C.L.group C.pinS (MonoidHom.id _) A.torusEmbedding A.rootEmbedding s ∧
    IsCompatibleDualTori C.pinS C.pinH A.torusEmbedding C.jH C.ell.toAddMonoidHom
  endoscopic : ∃ (hc : IsConnected ((fun g => (g, (1 : K ≃ₐ[F] K))) ⁻¹'
      (C.datum.group : Set (ComplexGL C.L.untwisted.n × (K ≃ₐ[F] K)))))
      (B : Cover.PinnedDualGroup C.pinH.toSplitPinning.rootDatum C.pinH.toSplitPinning.base
        ⟨C.L.untwisted.n, C.datum.group, hc⟩), ∃ s,
    C.jH = B.torusEmbedding ∧
    IsLGroupSplitting C.datum.group C.pinH (MonoidHom.id _) C.jH B.rootEmbedding s
  roots : ∀ j : C.pinH.toSplitPinning.rootIndex, ∃ i : C.pinS.toSplitPinning.rootIndex,
    C.ell (C.pinH.toSplitPinning.rootDatum.coroot j) = C.pinS.toSplitPinning.rootDatum.coroot i ∧
    ∀ y : cocharacterLattice C.pinH.toSplitPinning.torus,
      C.pinS.toSplitPinning.rootDatum.toLinearMap (C.pinS.toSplitPinning.rootDatum.root i) (C.ell y) =
        C.pinH.toSplitPinning.rootDatum.toLinearMap (C.pinH.toSplitPinning.rootDatum.root j) y

/-- Each endoscopic reflection acts on the common cocharacters through an ambient reflection. -/
theorem OrdinaryContext.PinnedDuality.coreflection {C : OrdinaryContext K G G H}
    (h : C.PinnedDuality) (j : C.pinH.toSplitPinning.rootIndex) :
    ∃ i : C.pinS.toSplitPinning.rootIndex, ∀ y,
      C.ell (C.pinH.toSplitPinning.rootDatum.coreflection j y) =
        C.pinS.toSplitPinning.rootDatum.coreflection i (C.ell y) := by
  obtain ⟨i, hi, he⟩ := h.roots j
  refine ⟨i, fun y => ?_⟩
  rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, map_sub, map_zsmul, hi]
  exact congrArg (fun n : ℤ => C.ell y - n • C.pinS.toSplitPinning.rootDatum.coroot i) (he y).symm

end Duality

/-- The torus measures at `y` and `x` correspond: some diagram from `y` to `x` induces
a Cartan identification `e` carrying a Haar measure whose exponential gives the torus
measure at `y` to one whose exponential gives the torus measure at `x`. -/
def OrdinaryMeasuresCorrespond {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G G H) {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (Q : Kernel H ψ) (y : Space H) (x : Space G) : Prop :=
  ∃ (d : C.Diagram y x) (e : Cartan H y ≃ₗ[F] Cartan G x),
    d.target.Y.Induces d.X (d.target.a ≪≫ d.b.symm) e ∧
    ∃ (hy : Regular H y) (hx : Regular G x) (dV : Measure (Cartan H y)),
      dV.IsAddHaarMeasure ∧ CartanExponential H y dV (Q.measures y hy).dh ∧
      CartanExponential G x (dV.map e) (P.measures x hx).dh

/-- Waldspurger §4.9 with the normalization of §4.7, in characteristic zero: for
residue characteristic larger than a bound depending only on the absolute rank, the
indicator of the hyperspecial Lie lattice of `G` transfers to that of `H`. Here `G`
is quasi-split and is its own inner form, the dual groups and roots are compatible
through `C.PinnedDuality`, the transfer factor is `1` at the pairs
`(y, x)` with `x` integral and of unit discriminant, the ambient Haar measures give
the hyperspecial subgroups mass one and the torus measures correspond. -/
def OrdinaryUnitStatement : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ {F K : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    (C : OrdinaryContext K G G H) (D : OrdinaryData G H),
    C.PinnedDuality → OrdinaryGeometry C D → (∀ g, C.twist g = g) → (∀ σ, C.u σ = 1) →
    Module.finrank ℤ (cocharacterLattice C.pinS.toSplitPinning.torus) ≤ n →
    N < ringChar (LocalField.ResidueField F) →
    ∀ (M₁ : IntegralModel ↥𝒪[F] F G) (M₂ : IntegralModel ↥𝒪[F] F H),
      IsReductive M₁.group → IsReductive M₂.group →
      (∀ y x, D.image y x → x ∈ hyperspecialLattice M₁ → lieDiscriminantFactor F x = 1 →
        D.Δ y x = 1) →
      ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (Q : Kernel H ψ),
        P.dg.val (M₁.integralPoints : Set (rationalPoints G)) = 1 →
        Q.dg.val (M₂.integralPoints : Set (rationalPoints H)) = 1 →
        (∀ y x, D.image y x → OrdinaryMeasuresCorrespond C P Q y x) →
        ∀ (f : SchwartzBruhat (Space G)) (h : SchwartzBruhat (Space H)),
          f.val = (hyperspecialLattice M₁).indicator 1 →
          h.val = (hyperspecialLattice M₂).indicator 1 →
          OrdinaryMatches K D P Q f h

end Langlands.Endoscopy.LieTrace
