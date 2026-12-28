import Langlands.Endoscopy.CoTempered.FlagSpectrum
import Langlands.Endoscopy.CoTempered.FlagExclusion
import Langlands.Representation.CompactCoefficient.GroupTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Filtration.IrreducibleMultiplicityProof
import Langlands.Representation.Exponents.LeviInductionFiniteLengthProof
import Langlands.Representation.Exponents.LeviJacquetFiniteLengthProof

/-! # The separated opposite Jacquet filtration on a full standard induction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Support
open GroupScheme RealTorusSpace Aubert.General Aubert.General.RepresentedParabolic
universe u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

section
variable {H L : Type u} [Group H] [Group L] [TopologicalSpace H] [TopologicalSpace L]
  {B T : Rep.{v} ℂ H}

omit [TopologicalSpace H] in
private theorem length_iso {E : Rep.{v} ℂ H} (d : B.ρ.Equiv E.ρ)
    (h : IsFiniteLength (MonoidAlgebra ℂ H) B.ρ.asModule) :
    IsFiniteLength (MonoidAlgebra ℂ H) E.ρ.asModule := by
  rw [← Module.length_ne_top_iff]
  change repLength E.ρ ≠ ⊤
  rw [← repLength_congr d]
  exact Module.length_ne_top_iff.mpr h

private theorem length_pull (e : L ≃ₜ* H)
    (h : IsFiniteLength (MonoidAlgebra ℂ H) B.ρ.asModule) :
    IsFiniteLength (MonoidAlgebra ℂ L) (Representation.asModule (B.ρ.comp e.toMonoidHom)) := by
  obtain ⟨n,s,hs⟩ := MultiplicityAdditivityProof.exists_series h
  apply LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength
    (A := Rep.of (B.ρ.comp e.toMonoidHom)) (n := n)
  refine ⟨s.comp e.toMonoidHom, fun i => ?_⟩
  exact LengthTwo.isIrreducible_of_equiv (s.compGradedEquiv e.toMonoidHom i).symm
    ((isIrreducible_comp_continuousMulEquiv_iff _ e).mpr (hs i))

omit [TopologicalSpace H] in
private theorem length_shape (hi : T.ρ.IsIrreducible)
    (shape : Nonempty (B.ρ.Equiv T.ρ) ∨
      ∃ U : Rep.{v} ℂ H, U.ρ.IsIrreducible ∧ ¬Nonempty (U.ρ.Equiv T.ρ) ∧
        Nonempty (B.ρ.Equiv (T.ρ.prod U.ρ))) :
    IsFiniteLength (MonoidAlgebra ℂ H) B.ρ.asModule := by
  have ht := (irreducibleMultiplicity.2 ℂ H T T hi 1).mpr
    (.inl ⟨⟨Representation.Equiv.refl _⟩, rfl⟩)
  rcases shape with e | ⟨U,hu,hn,⟨e⟩⟩
  · obtain ⟨n,s,hs,-⟩ := ht
    exact length_iso e.some.symm
      (LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength (n := n) ⟨s,hs⟩)
  · have h0 := (irreducibleMultiplicity.2 ℂ H U T hu 0).mpr (.inr ⟨hn,rfl⟩)
    obtain ⟨n,s,hs,-⟩ := jordanHolderProductAdditivity ℂ H T U T 1 0 ht h0
    exact length_iso (B := Rep.of (T.ρ.prod U.ρ)) e.symm
      (LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength (n := n) ⟨s,hs⟩)

end

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  [Smooth G.X.hom] [LocallyOfFiniteType G.X.hom]

attribute [local instance] pointSpace

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  {P M N : GroupScheme (Spec (CommRingCat.of k))}
  {p : P ⟶ G} {l : M ⟶ P} {r : N ⟶ P}
  (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
  (hr : LeviSubgroup.IsGeometricUnipotentRadical r) (hmul : IsIso (subgroupMultiplication l r))
  (O : OppositeLeviParabolicData p l)
  {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ M}
  (pres : ParabolicRootPresentation p l a)

private local instance : Mono pres.data.i.hom.hom.left :=
  pres.isCompatible.maximalSplit.isSplitSubtorus.mono

/-- The geometric lemma functor in rational Levi coordinates. -/
abbrev oppositeRestriction :=
  leviJacquetInductionFunctor.{u,max u v} p l r hp hr hl hmul O.inclusion O.levi O.unipotent
    O.isParabolic O.isRadical O.isLevi O.multiplication

variable {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
  [NonarchimedeanGroup H]

/-- The full opposite Jacquet module with its actual group and value charts
satisfies the selected filtration criterion. -/
theorem geometric (hG : IsConnectedReductive G) (R : RelativeRootReflectionData pres.data.i) :
    haveI := hl.isConnectedReductive.isAffineHom
    letI := leviPointTopology l hl
    haveI := leviPoints_locallyCompactSpace p l hp hl
    haveI := leviPoints_nonarchimedeanGroup p l hp hl
    ∀ (σ : SmoothRep.{0,u,max u v} ℂ (rationalPoints M)) (ψ : leviUnramifiedCharacters l hl),
    IsNormalizedExponentTempered hl.isConnectedReductive σ →
    leviUnramifiedRealPart l hl a pres.isCompatible.splitComponent ψ ∈
      restrictedCorootChamber pres.data.i pres.data.ν pres.data.J pres.data.f R →
    let W := σ.twist ψ.val.toMonoidHom (Plancherel.unramifiedCharacter_isOpen_ker _ ψ)
    ∀ (e : H ≃ₜ* rationalPoints M) (B T Y : Rep.{max u v} ℂ H),
    Representation.Equiv (W.representation.comp e.toMonoidHom) B.ρ →
    Representation.Equiv (((oppositeRestriction hp hl hr hmul O).obj W).ρ.comp e.toMonoidHom) Y.ρ →
    T.ρ.IsIrreducible →
    (Nonempty (B.ρ.Equiv T.ρ) ∨
      ∃ U : Rep.{max u v} ℂ H, U.ρ.IsIrreducible ∧ ¬Nonempty (U.ρ.Equiv T.ρ) ∧
        Nonempty (B.ρ.Equiv (T.ρ.prod U.ρ))) →
    ∀ χ : rationalPoints A.toGrp →* ℂˣ,
    (∀ t x, T.ρ (e.symm (rationalPoints.map a t)) x = (χ t : ℂ) • x) →
    Plancherel.SplitTorus.normalizedRealPart pres.isCompatible.splitComponent.isCentralSplitTorus.1.1 χ =
      leviUnramifiedRealPart l hl a pres.isCompatible.splitComponent ψ →
    SeparatedJacquetPieces Y T := by
  have := hl.isConnectedReductive.isAffineHom
  let := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro σ ψ hσ hψ W e B T Y small chart hi shape χ acts hχ
  have hW : W.HasFiniteLength := by
    let d : Representation.Equiv (B.ρ.comp e.symm.toMonoidHom) W.representation :=
      Representation.Equiv.mk small.symm.toLinearEquiv (fun m => by
        have h := small.symm.isIntertwining' (e.symm m)
        change _ = W.representation (e (e.symm m)) ∘ₗ _ at h
        rw [e.apply_symm_apply] at h
        exact h)
    exact length_iso (B := Rep.of (B.ρ.comp e.symm.toMonoidHom)) (E := W.obj) d
      (length_pull e.symm (length_shape hi shape))
  let I := (leviInductionFunctor p l r hp hr hl hmul).obj W
  have hI : I.HasFiniteLength := leviInductionFiniteLength k G hG P M N p l r hp hl hr hmul W hW
  let F := oppositeRestriction.{u,v} hp hl hr hmul O
  have hF : IsFiniteLength (MonoidAlgebra ℂ (rationalPoints M)) (F.obj W).ρ.asModule :=
    leviJacquetFiniteLength k G hG O.parabolic M O.radical O.inclusion O.levi O.unipotent
      O.isParabolic O.isLevi O.isRadical O.multiplication I hI
  have hY := length_iso (B := Rep.of ((F.obj W).ρ.comp e.toMonoidHom)) (E := Y)
    chart (length_pull e hF)
  have haW : W.IsAdmissible := (SmoothRep.isAdmissible_twist_iff ψ.val.toMonoidHom
    (Plancherel.unramifiedCharacter_isOpen_ker _ ψ) σ).mpr hσ.isAdmissible
  have haI : I.IsAdmissible := leviInductionFunctor_obj_isAdmissible_of_quotientCompactStatement
    arbitraryParabolicQuotientCompact hG p l r hp hl hr hmul W haW
  have haJ := arbitraryParabolicJacquetAdmissibility k G hG O.parabolic M O.radical
    O.inclusion O.levi O.unipotent O.isParabolic O.isLevi O.isRadical O.multiplication I haI
  have haF : IsAdmissible (F.obj W).ρ := isAdmissible_comp_continuousMulEquiv _
    (leviPointsEquiv O.inclusion O.levi O.isParabolic O.isLevi) haJ
  have haY := isAdmissible_of_equiv chart (isAdmissible_comp_continuousMulEquiv _ e haF)
  obtain ⟨m,c,z,hz,D,glue⟩ := representedGeometricLemma.{u,max u v} k G hG P M N O.parabolic M O.radical
    p l r hp hl hr hmul O.inclusion O.levi O.unipotent O.isParabolic O.isLevi O.isRadical O.multiplication
  let i := c.symm (identityParabolicDoubleCoset p O.inclusion)
  have h0 : DoubleCoset.mk (pointImage p) (pointImage O.inclusion) (z i) =
      identityParabolicDoubleCoset p O.inclusion := (hz i).trans (c.apply_symm_apply _)
  let d := atIdentity O (D i) hG (Finite.of_surjective c c.surjective) h0 W
  let axis := e.symm.toMonoidHom.comp (rationalPoints.map a)
  have hc : ∀ t, axis t ∈ Subgroup.center H := by
    intro t
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply e.injective
    rw [map_mul, map_mul, show e (axis t) = rationalPoints.map a t from e.apply_symm_apply _]
    exact Subgroup.mem_center_iff.mp (pres.isCompatible.splitComponent.isCentralSplitTorus.isCentral.map_mem_center t) _
  refine of_glued axis e.toMulEquiv glue W i chart haY hY B T ?_ shape hc χ acts ?_
  · exact (Representation.Equiv.mk d.toLinearEquiv (fun x => d.isIntertwining' (e x)) :
      Representation.Equiv (((D i).pieceFunctor.obj W).ρ.comp e.toMonoidHom)
        (W.representation.comp e.toMonoidHom)).trans small
  · intro b hb θ hθ
    have hne : DoubleCoset.mk (pointImage p) (pointImage O.inclusion) (z b) ≠
        identityParabolicDoubleCoset p O.inclusion := fun h => hb (c.injective
          ((hz b).symm.trans (h.trans (c.apply_symm_apply _).symm)))
    have eq : e.toMulEquiv.toMonoidHom.comp axis = rationalPoints.map a := by
      apply MonoidHom.ext
      intro x
      exact e.apply_symm_apply _
    rw [eq] at hθ
    exact away O (D b) pres hG R hne σ ψ hσ hψ χ θ hχ hθ

end Langlands.Endoscopy.CoTempered.MainDiagram.Support
