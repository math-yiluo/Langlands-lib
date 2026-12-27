import Langlands.GroupScheme.Reductive.StarAction
import Langlands.GroupScheme.Torus.CharacterGaloisOpenStabilizer
import Langlands.GroupScheme.Torus.SurjectionIsogenySectionProof
import Langlands.VirtualRepresentation.FiniteInflation
import Langlands.LocalFactor.LanglandsNormalizationStatement

/-! # The virtual character representation in the Whittaker normalization -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace Langlands.Endoscopy.TransferFactor.Whittaker

open GroupScheme VirtualRepresentation LocalFactor LocalFactor.CommonClosure
open LocalFactor.CommonClosureSpectral

universe u

section Lattices

variable {W X : Type u} [Group W] [AddCommGroup X]

/-- Extension of scalars of an integral action to the complex numbers. -/
def complexAction (ρ : Representation ℤ W X) : Representation ℂ W (ℂ ⊗[ℤ] X) where
  toFun w := (ρ w).baseChange ℂ
  map_one' := by rw [map_one]; exact LinearMap.baseChange_id
  map_mul' g h := by rw [map_mul]; exact LinearMap.baseChange_comp _ _

variable [TopologicalSpace W] [IsTopologicalGroup W] [Module.Finite ℤ X]

/-- A lattice action trivial on an open subgroup gives a continuous complex representation. -/
def continuousAction (ρ : Representation ℤ W X)
    (ho : IsOpen (ρ.asGroupHom.ker : Set W)) :
    {A : FiniteRepresentation.{0,u,u} ℂ W // A.IsContinuous} :=
  ⟨FiniteRepresentation.of (complexAction ρ), by
    apply FiniteRepresentation.isContinuous_of_le_ker _ ρ.asGroupHom.ker ho
    intro w hw
    have he : ρ w = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hw)
    change (ρ w).baseChange ℂ = 1
    rw [he]
    exact LinearMap.baseChange_id⟩

end Lattices

section Tori

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  (q : W →* (K ≃ₐ[F] K)) (hq : Continuous q)
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- The character action of a torus, pulled back along the Weil map, has open kernel. -/
theorem openKernel (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (h : Continuous q) :
    IsOpen ((Representation.asGroupHom
      ((characterLattice.galoisRepresentation F K T).comp q)).ker : Set W) := by
  obtain ⟨E, hE, hfix⟩ :=
    characterLattice.exists_finiteDimensional_galoisRepresentation_eq_self (K := K) T hT
  refine Subgroup.isOpen_mono (H₁ := E.fixingSubgroup.comap q) ?_ (E.fixingSubgroup_isOpen.preimage h)
  intro w hw
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  exact LinearMap.ext (hfix (q w) hw)

/-- The exact virtual group of continuous complex representations of `W`. -/
abbrev Classes (W : Type u) [Group W] [TopologicalSpace W] [IsTopologicalGroup W] :=
  ExactGrothendieckGroup (fun A : FiniteRepresentation.{0,u,u} ℂ W => A.IsContinuous)

/-- The genuine class of the complexified character lattice of the splitting torus. -/
def torusClass (d : GaloisPinningData F K G) : Classes W :=
  letI := (TorusSurjectionIsogenySection.characterLattice_free_finite d.isSplitTorus).2
  ExactGrothendieckGroup.ofRepresentation _ (continuousAction
    ((characterLattice.galoisRepresentation F K d.torus).comp q)
    (openKernel q d.torus ⟨K, inferInstance, inferInstance, d.isSplitTorus⟩ hq))

/-- Kottwitz–Shelstad §5.3 for ordinary endoscopy, with rational splittings of `G` and `H`:
the virtual representation `V_G - V_H`. -/
def virtualClass (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H) : Classes W :=
  torusClass q hq dG - torusClass q hq dH

end Tori

/-- The common Langlands constant of the two Whittaker normalizations in §5.5 of
Kottwitz–Shelstad (2012), for a supplied system of local constants and self-dual measure. -/
def epsilon {p : ℕ} [Fact p.Prime] (B : PadicField.{u} p) (e : ReciprocityFamily B)
    (ε : NonabelianSystem.Assignment.{u,u} B) (hε : NonabelianSystem.IsSystem B e ε)
    (E : Extension B) (ψ : AdditiveCharacter B E) (μ : SelfDualMeasure B E ψ)
    {K : Type u} [Field K] [Algebra E.field K] [IsSepClosure E.field K]
    (q : weilSubgroup B E →* (K ≃ₐ[E.field] K)) (hq : Continuous q)
    {G H : GroupScheme (Spec (CommRingCat.of E.field))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (dG : GaloisPinningData E.field K G) (dH : GaloisPinningData E.field K H) : ℂˣ :=
  conditionalLanglandsConstant B e ε hε E ψ μ (virtualClass q hq dG dH)

end Langlands.Endoscopy.TransferFactor.Whittaker
