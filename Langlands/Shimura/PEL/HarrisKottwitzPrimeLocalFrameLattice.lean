import Langlands.AbelianScheme.Tate.AwayLatticeCommensurability
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalReferenceLattice
import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevel
import Langlands.Shimura.PEL.ScalarExtensionTopology
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # The reference lattice transported by an away Tate frame -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    [Dat.ReferenceLattice]

local notation "R" => Global.PrimeToFiniteAdeles p
local notation "R₀" => Global.primeToIntegralFiniteAdeles p
local notation "V" => R ⊗[ℚ] A

namespace HarrisKottwitzPrimeLocalDatum

/-- The source of a frame is a module over the integral away finite adeles. -/
@[instance_reducible] def referenceAwayScalarModule :
    Module R₀ V :=
  Module.compHom _ (Global.primeToIntegralFiniteAdeles p).subtype

/-- The basis obtained by extending an integer basis of the reference lattice. -/
def referenceAwayBasis :
    Module.Basis (Fin (Module.finrank ℤ Dat.referenceLattice)) R V :=
  ((Module.finBasis ℤ Dat.referenceLattice).extendOfIsLattice ℚ).baseChange R

/-- The integral away adelic span of the integer reference lattice. -/
def awayReferenceLattice :
    letI := referenceAwayScalarModule (A := A) (p := p)
    Submodule R₀ V :=
  letI := referenceAwayScalarModule (A := A) (p := p)
  Submodule.span R₀ (Set.range fun x : Dat.referenceLattice => (1 : R) ⊗ₜ[ℚ] (x : A))

theorem awayReferenceLattice_eq_span_basis :
    letI := referenceAwayScalarModule (A := A) (p := p)
    Dat.awayReferenceLattice = Submodule.span R₀ (Set.range Dat.referenceAwayBasis) := by
  let := referenceAwayScalarModule (A := A) (p := p)
  let b := Module.finBasis ℤ Dat.referenceLattice
  let f : Dat.referenceLattice →ₗ[ℤ] V :=
    ((TensorProduct.mk ℚ R A 1).restrictScalars ℤ).comp Dat.referenceLattice.subtype
  have hf (i : Fin (Module.finrank ℤ Dat.referenceLattice)) :
      f (b i) = Dat.referenceAwayBasis i := by
    rw [referenceAwayBasis, Module.Basis.baseChange_apply, Module.Basis.extendOfIsLattice_apply]
    rfl
  change Submodule.span R₀ (Set.range f) = Submodule.span R₀ (Set.range Dat.referenceAwayBasis)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    rw [map_smul, hf]
    exact (Submodule.span R₀ (Set.range Dat.referenceAwayBasis)).toAddSubgroup.zsmul_mem
      (Submodule.subset_span (Set.mem_range_self i)) _
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [← hf]
    exact Submodule.subset_span (Set.mem_range_self (b i))

/-- The extended integer-order action preserves the integral away reference lattice. -/
theorem integerOrder_smul_mem_awayReferenceLattice (b : Dat.integerOrder) {x : V}
    (hx : x ∈ Dat.awayReferenceLattice) :
    letI := scalarExtensionAlgebraModule A A R
    ((b : A) ⊗ₜ[ℚ] (1 : R)) • x ∈ Dat.awayReferenceLattice := by
  let := referenceAwayScalarModule (A := A) (p := p)
  let f := scalarExtensionAlgebraAction A A R ((b : A) ⊗ₜ[ℚ] (1 : R))
  change f x ∈ Dat.awayReferenceLattice
  refine Submodule.span_induction
    (p := fun y (_ : y ∈ Dat.awayReferenceLattice) => f y ∈ Dat.awayReferenceLattice)
    ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨y, rfl⟩
    change scalarExtensionAlgebraAction A A R ((b : A) ⊗ₜ[ℚ] (1 : R))
      ((1 : R) ⊗ₜ[ℚ] (y : A)) ∈ Dat.awayReferenceLattice
    rw [scalarExtensionAlgebraAction_tmul, one_mul]
    let product : Dat.referenceLattice :=
      ⟨(b : A) * (y : A), Dat.integerOrder_le_referenceLatticeStabilizer b.property y y.property⟩
    exact Submodule.subset_span (Set.mem_range_self product)
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro y z _ _ hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  · intro r y _ hy
    change f ((r : R) • y) ∈ Dat.awayReferenceLattice
    rw [map_smul]
    exact Dat.awayReferenceLattice.smul_mem r hy

end HarrisKottwitzPrimeLocalDatum

namespace HarrisKottwitzPrimeLocalTuple

open GroupScheme.Tate (Index exists_primeTo_lattice_bounds
  primeToIntegralFiniteAdeleModule)

variable {Dat} {P : Prerequisites.{0}} {S : Scheme.{0}} [QuasiSeparatedSpace S]
    {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {a : HarrisGeometricPoint S} (η : X.AwayFrame hAway compatibility a)

/-- The rational away frame is linear over the scalar subalgebra of away finite adeles. -/
def AwayFrame.toAwayLinearEquiv :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
    V ≃ₗ[R] X.AwayTate a :=
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  letI := scalarExtensionAlgebraModule A A R
  letI := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  { η.1.toAddEquiv with
    map_smul' := by
      intro r x
      change η.1 (r • x) =
        Tate.primeToFiniteAdeleAction X.abelian (Over.mk a.hom) hAway r (η.1 x)
      have he := η.1.map_smul ((1 : A) ⊗ₜ[ℚ] r) x
      rw [scalarExtensionAlgebraModule_one_tmul_smul] at he
      change η.1 (r • x) =
        Tate.primeToFiniteAdeleAlgebraAction X.abelian (Over.mk a.hom) hAway X.rationalAction
          ((1 : A) ⊗ₜ[ℚ] r) (η.1 x) at he
      simpa only [Tate.primeToFiniteAdeleAlgebraAction_tmul, map_one, Module.End.one_apply]
        using he }

/-- Restriction of scalars on both sides of the frame. -/
def AwayFrame.toIntegralScalarEquiv :
    letI := HarrisKottwitzPrimeLocalDatum.referenceAwayScalarModule (A := A) (p := p)
    letI := primeToIntegralFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
    V ≃ₗ[R₀] X.AwayTate a :=
  letI := HarrisKottwitzPrimeLocalDatum.referenceAwayScalarModule (A := A) (p := p)
  letI := primeToIntegralFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  { η.toAwayLinearEquiv.toAddEquiv with
    map_smul' := fun r x => η.toAwayLinearEquiv.map_smul (r : R) x }

/-- The image of the reference lattice under the frame at a geometric point. -/
def AwayFrame.lattice :
    letI := primeToIntegralFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
    Submodule R₀ (X.AwayTate a) :=
  letI := HarrisKottwitzPrimeLocalDatum.referenceAwayScalarModule (A := A) (p := p)
  letI := primeToIntegralFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  Dat.awayReferenceLattice.map η.toIntegralScalarEquiv.toLinearMap

@[simp] theorem AwayFrame.apply_mem_lattice_iff (x : V) :
    η.1 x ∈ η.lattice ↔ x ∈ Dat.awayReferenceLattice := by
  change (∃ y ∈ Dat.awayReferenceLattice, η.1 y = η.1 x) ↔ _
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact η.1.injective hyx ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

/-- The prime-local action of an integer-order element preserves the transported lattice. -/
theorem AwayFrame.action_mem_lattice (b : Dat.integerOrder) {w : X.AwayTate a}
    (hw : w ∈ η.lattice) :
    Tate.rationalHomMap (Over.mk a.hom) (fun m => m.Coprime p)
      (homPToHom0 p _ _ (X.action (Dat.integerOrderInclusion b)).asHom) w ∈ η.lattice := by
  let := scalarExtensionAlgebraModule A A R
  let := Tate.primeToFiniteAdeleAlgebraModule X.abelian (Over.mk a.hom) hAway X.rationalAction
  obtain ⟨x, rfl⟩ := η.1.surjective w
  have he := η.1.map_smul ((b : A) ⊗ₜ[ℚ] (1 : R)) x
  change η.1 (((b : A) ⊗ₜ[ℚ] (1 : R)) • x) =
    Tate.primeToFiniteAdeleAlgebraAction X.abelian (Over.mk a.hom) hAway X.rationalAction
      ((b : A) ⊗ₜ[ℚ] (1 : R)) (η.1 x) at he
  have horder : X.rationalAction (b : A) =
      endPToEnd0 p X.abelian (X.action (Dat.integerOrderInclusion b)) :=
    X.rationalAction_order (Dat.integerOrderInclusion b)
  rw [Tate.primeToFiniteAdeleAlgebraAction_tmul, map_one, Module.End.one_apply,
    horder, endPToEnd0_apply, Tate.rationalEndAction_apply] at he
  rw [← he, η.apply_mem_lattice_iff]
  exact Dat.integerOrder_smul_mem_awayReferenceLattice b ((η.apply_mem_lattice_iff x).mp hw)

theorem AwayFrame.lattice_eq_span_basis :
    letI := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
    letI := primeToIntegralFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
    η.lattice = Submodule.span R₀ (Set.range (Dat.referenceAwayBasis.map η.toAwayLinearEquiv)) := by
  let := HarrisKottwitzPrimeLocalDatum.referenceAwayScalarModule (A := A) (p := p)
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  let := primeToIntegralFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  rw [AwayFrame.lattice, Dat.awayReferenceLattice_eq_span_basis, Submodule.map_span,
    ← Set.range_comp]
  rfl

/-- A single prime-to-`p` index gives the two bounds for the transported lattice. -/
theorem AwayFrame.exists_lattice_bounds :
    ∃ k : Index (fun m => m.Coprime p),
      (∀ x : Tate.AwayAt X.abelian a.hom p,
        k.val • GroupScheme.Tate.toRational X.abelian.toGrp (Over.mk a.hom)
          (fun m => m.Coprime p) x ∈ η.lattice) ∧
      (∀ w ∈ η.lattice, ∃ x : Tate.AwayAt X.abelian a.hom p,
        GroupScheme.Tate.toRational X.abelian.toGrp (Over.mk a.hom)
          (fun m => m.Coprime p) x = k.val • w) := by
  let := GroupScheme.Tate.primeToFiniteAdeleModule X.abelian.toGrp (Over.mk a.hom) hAway
  simp only [η.lattice_eq_span_basis]
  exact exists_primeTo_lattice_bounds hAway X.abelian (Module.finrank ℚ E * n ^ 2)
    X.dimension a.hom (fun m hm hc => awayIndex_isUnit s ⟨m, hm, hc⟩)
    (Dat.referenceAwayBasis.map η.toAwayLinearEquiv)

variable [IsLocallyNoetherian S] {U : TameLevel D p}

/-- If the level operators preserve the reference lattice, the transported lattices
of representatives are compatible with finite étale paths. -/
theorem AwayFrame.transport_mem_lattice_iff {a' : HarrisGeometricPoint S}
    (ξ : X.AwayFrame hAway compatibility a')
    (level : X.AwayLevel hAway compatibility U)
    (hη : level.orbit a = TameOrbit.mk U (fun x => η.1 x))
    (hξ : level.orbit a' = TameOrbit.mk U (fun x => ξ.1 x))
    (hU : ∀ u ∈ U.subgroup, ∀ x : V,
      x * (u.unop.val.1 : V) ∈ Dat.awayReferenceLattice ↔ x ∈ Dat.awayReferenceLattice)
    (γ : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (w : X.AwayTate a) :
    X.awayPath γ w ∈ ξ.lattice ↔ w ∈ η.lattice := by
  let := precomposition (D := D) (p := p) (X.AwayTate a')
  have ht := level.transport γ
  rw [hη, hξ, TameOrbit.postcomp_mk] at ht
  obtain ⟨u, hu, he⟩ := (RightOrbit.mk_eq_mk U.subgroup
    (fun x => ξ.1 x) (X.awayPath γ ∘ fun x => η.1 x)).mp ht.symm
  obtain ⟨x, rfl⟩ := η.1.surjective w
  have hx : X.awayPath γ (η.1 x) = ξ.1 (x * (u.unop.val.1 : V)) := congrFun he x
  rw [hx, ξ.apply_mem_lattice_iff, η.apply_mem_lattice_iff]
  exact hU u hu x

#print axioms HarrisKottwitzPrimeLocalDatum.awayReferenceLattice_eq_span_basis
#print axioms HarrisKottwitzPrimeLocalDatum.integerOrder_smul_mem_awayReferenceLattice
#print axioms AwayFrame.apply_mem_lattice_iff
#print axioms AwayFrame.action_mem_lattice
#print axioms AwayFrame.lattice_eq_span_basis
#print axioms AwayFrame.exists_lattice_bounds
#print axioms AwayFrame.transport_mem_lattice_iff

end HarrisKottwitzPrimeLocalTuple
end Langlands.Shimura.CentralSimpleUnitaryData
