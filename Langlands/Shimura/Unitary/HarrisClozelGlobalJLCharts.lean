import Langlands.Shimura.Unitary.HarrisClozelGlobalJLStatement
import Langlands.GroupScheme.FiniteAlgebraSplitLocalChart
import Langlands.JacquetLanglands.Statements
import Langlands.Automorphic.SupercuspidalComponent
import Langlands.TraceFormula.DivisionAlgebraFiniteMatching

/-! # Local charts of a central division algebra at its division and split places -/

noncomputable section

set_option autoImplicit false

open CategoryTheory
open Langlands.Automorphic Langlands.Global Langlands.GroupScheme
open Langlands.JacquetLanglands Langlands.Shimura.FiniteUnitary
open Langlands.TraceFormula
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Shimura.HarrisClozel

variable {E : Type} [Field E] [NumberField E] {A : Type} [Ring A] [Algebra E A]

/-- Scalar extension of a central algebra to a completion is central. -/
theorem completedAlgebra_isCentral [Algebra.IsCentral E A] (v : FinitePlace E) :
    Algebra.IsCentral (FiniteCompletion E v) (CompletedAlgebra E A v) := by
  have key : ∀ x : FiniteCompletion E v ⊗[E] (Subalgebra.center E A),
      Algebra.TensorProduct.map (AlgHom.id E (FiniteCompletion E v))
        (Subalgebra.center E A).val x ∈
        (⊥ : Subalgebra (FiniteCompletion E v) (CompletedAlgebra E A v)) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul l c =>
      obtain ⟨e, he⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out c.2)
      rw [Algebra.mem_bot]
      refine ⟨e • l, ?_⟩
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_id, id_eq, Subalgebra.coe_val,
        Algebra.TensorProduct.algebraMap_apply]
      rw [← he, Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
        TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    | add x y hx hy =>
      rw [map_add]
      exact Subalgebra.add_mem _ hx hy
  constructor
  intro z hz
  have hzc : z ∈ Subalgebra.centralizer E
      (Algebra.TensorProduct.includeRight : A →ₐ[E] FiniteCompletion E v ⊗[E] A).range := by
    rw [Subalgebra.mem_centralizer_iff]
    intro y _
    exact Subalgebra.mem_center_iff.mp hz y
  rw [Subalgebra.centralizer_range_includeRight_eq_center_tensorProduct] at hzc
  obtain ⟨x, rfl⟩ := hzc
  exact key x

/-- At a division place, the completed algebra itself carries the division ring structure
whose multiplication and addition are those of the tensor product. -/
abbrev completedDivisionRing [Nontrivial A] (p : FinitePlace E) (hp : IsDivisionAt E A p) :
    DivisionRing (CompletedAlgebra E A p) :=
  letI : Nontrivial (CompletedAlgebra E A p) :=
    (Algebra.TensorProduct.includeRight_injective
      (B := A) (algebraMap E (FiniteCompletion E p)).injective).nontrivial
  DivisionRing.ofIsUnitOrEqZero fun x => (em (x = 0)).elim Or.inr fun hx => Or.inl (hp x hx)

section LocalTransfer

variable (p : FinitePlace E) (r : ℕ)

local notation "K" => FiniteCompletion E p

local instance rationalFunctionsGroup : AddCommGroup (RationalInvariantFunctions E (r + 1)) :=
  Submodule.addCommGroup _
local instance continuousFunctionsGroup : AddCommGroup (ContinuousRationalFunctions E (r + 1)) :=
  Submodule.addCommGroup _
local instance finiteSmoothFunctionsGroup : AddCommGroup (FiniteSmoothRationalFunctions E (r + 1)) :=
  Submodule.addCommGroup _
local instance automorphicFormsGroup : AddCommGroup (AutomorphicForms E (r + 1)) :=
  Submodule.addCommGroup _
local instance localRealizationAddCommGroup (P : LocalRealization E (r + 1) p) :
    AddCommGroup P.Space := Submodule.addCommGroup _

/-- The square-integrability predicate modulo the center for a supplied group topology. -/
private abbrev squareIntegrableForTopology {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] (t : TopologicalSpace G) (ht : @IsTopologicalGroup G t _)
    (ρ : Representation ℂ G V) : Prop :=
  letI := t
  letI := ht
  letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  haveI : BorelSpace (G ⧸ Subgroup.center G) := ⟨rfl⟩
  ∀ (measure : MeasureTheory.Measure (G ⧸ Subgroup.center G)) [measure.IsHaarMeasure],
    IsSquareIntegrableModCenter ρ measure

private theorem squareIntegrableForTopology_congr {G V : Type} [Group G]
    [AddCommGroup V] [Module ℂ V] {t t' : TopologicalSpace G}
    (e : t = t') (ht : @IsTopologicalGroup G t _) (ht' : @IsTopologicalGroup G t' _)
    (ρ : Representation ℂ G V) :
    squareIntegrableForTopology t ht ρ → squareIntegrableForTopology t' ht' ρ := by
  cases e
  exact id

/-- A square-integrable realization has the same property in the completion
topology used by local Jacquet–Langlands. -/
theorem isSquareIntegrable_completionRepresentation
    (P : LocalRealization E (r + 1) p) (hP : P.IsSquareIntegrable) :
    letI : ValuativeRel K := (CompletionPadic.topologicalData p).valuativeRel
    haveI : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData p).localField
    JacquetLanglands.IsSquareIntegrable P.representation := by
  exact squareIntegrableForTopology_congr
    (FiniteAdelicGL.localGL_topology_eq E p (r + 1)).symm _ _ P.representation hP.2

set_option maxHeartbeats 900000 in
/-- The supercuspidal class of a presented factor gives the Jacquet-vanishing
predicate on the same representation in the completion topology. -/
theorem isSupercuspidal_completionRepresentation
    (P : LocalRealization E (r + 1) p) (hP : P.IsSupercuspidal) :
    GeneralLinear.IsSupercuspidal P.representation := by
  let Fₚ := CompletionPadic.padicField p
  let : TopologicalSpace Fₚ.Carrier := Fₚ.canonicalTopologicalData.topology
  let : TopologicalSpace (GeneralLinear (r + 1) Fₚ.Carrier) :=
    Fₚ.canonicalGeneralLinearTopology (r + 1)
  obtain ⟨hI, hA, σ, hσ⟩ := hP
  obtain ⟨B, rfl⟩ := Quotient.exists_rep σ
  have heq : Correspondence.automorphicClassOf Fₚ B.toIrreducibleAdmissible =
      Correspondence.automorphicClassOf Fₚ (P.padicObject hI hA) := hσ
  obtain ⟨e⟩ := (Correspondence.automorphicClassOf_eq_iff Fₚ _ _).mp heq
  have hp : @GeneralLinear.IsSupercuspidal K _ Fₚ.canonicalTopologicalData.topology
      (r + 1) P.Space _ _ P.representation :=
    GeneralLinear.isSupercuspidal_of_equiv e B.property.2
  exact ⟨P.isAdmissible_canonical_iff.mp hp.1, hp.2⟩

/-- Square-integrability of the presented local component supplies the untwisted
exponent in the local Jacquet–Langlands existence theorem. -/
theorem exists_completionJacquetLanglandsPair
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0})
    (P : LocalRealization E (r + 1) p) (hP : P.IsSquareIntegrable)
    (Δ : Type) [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ]
    [Algebra.IsCentral K Δ] [TopologicalSpace Δ] [IsModuleTopology K Δ]
    (hdim : Module.finrank K Δ = (r + 1) ^ 2) :
    ∃ B : SmoothRep ℂ Δˣ,
      completionJacquetLanglandsPair p (r + 1) Δ (ModuleCat.of ℂ P.Space)
        (ModuleCat.of ℂ B) P.representation B.representation := by
  let : ValuativeRel K := (CompletionPadic.topologicalData p).valuativeRel
  have : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData p).localField
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  have hsq : JacquetLanglands.IsSquareIntegrable P.representation :=
    isSquareIntegrable_completionRepresentation p r P hP
  let ρ : SmoothRep ℂ (GeneralLinear (r + 1) K) :=
    SmoothRep.of P.representation P.isSmooth
  exact (hJL K Δ (r + 1) hdim).1.1 ρ hP.1 hsq.isEssentiallySquareIntegrable

variable {Δ : Type} [DivisionRing Δ] [Algebra (FiniteCompletion E p) Δ]
  [FiniteDimensional (FiniteCompletion E p) Δ] [Algebra.IsCentral (FiniteCompletion E p) Δ]
  [TopologicalSpace Δ] [IsModuleTopology (FiniteCompletion E p) Δ]

/-- The division partner supplied by the completion correspondence is irreducible and admissible. -/
theorem completionJacquetLanglandsPair_right
    {X : ModuleCat ℂ} (π : Representation ℂ (FiniteLocalGL E (r + 1) p) X)
    (B : SmoothRep ℂ Δˣ)
    (h : completionJacquetLanglandsPair p (r + 1) Δ X (ModuleCat.of ℂ B)
      π B.representation) :
    B.IsIrreducible ∧ B.IsAdmissible := by
  let : ValuativeRel K := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData p).localField
  change IsJacquetLanglandsPair K Δ (r + 1) π B.representation at h
  exact ⟨h.isIrreducible_right, h.isAdmissible_right⟩

/-- A change of model for the split member preserves the completion correspondence. -/
theorem completionJacquetLanglandsPair_of_equiv_left
    {X X' Y : ModuleCat ℂ} {π : Representation ℂ (FiniteLocalGL E (r + 1) p) X}
    {π' : Representation ℂ (FiniteLocalGL E (r + 1) p) X'}
    (σ : Representation ℂ Δˣ Y)
    (h : completionJacquetLanglandsPair p (r + 1) Δ X Y π σ)
    (e : π.Equiv π') :
    completionJacquetLanglandsPair p (r + 1) Δ X' Y π' σ := by
  let : ValuativeRel K := (CompletionPadic.topologicalData p).valuativeRel
  let : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData p).localField
  exact IsJacquetLanglandsPair.of_equiv e (Representation.Equiv.refl σ) h

variable [FiniteDimensional E A]

/-- The division-place transfer predicate holds when the constituent in the chosen chart
is equivalent to a local Jacquet–Langlands partner. -/
theorem isDivisionLocalTransfer_of_equiv
    {Δ : Type} [DivisionRing Δ] [Algebra K Δ] [FiniteDimensional K Δ] [Algebra.IsCentral K Δ]
    [topology : TopologicalSpace Δ] [IsModuleTopology K Δ]
    (t : CompletedAlgebra E A p ≃ₐ[K] Δ)
    {X Y Z : ModuleCat ℂ} (π : Representation ℂ (FiniteLocalGL E (r + 1) p) X)
    (σ : Representation ℂ Δˣ Z)
    (τ : Representation ℂ (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr p)) Y)
    (h : completionJacquetLanglandsPair p (r + 1) Δ X Z π σ)
    (eσ : Representation.Equiv
      (σ.comp (FiniteAlgebraUnits.pointChart (Module.finBasis E A) K t).toMonoidHom) τ) :
    IsDivisionLocalTransfer (A := A) p X π Y τ := by
  have htopology : topology = moduleTopology K Δ := eq_moduleTopology K Δ
  subst topology
  refine ⟨Δ, inferInstance, inferInstance, inferInstance, inferInstance, t, ?_⟩
  let : TopologicalSpace Δ := moduleTopology K Δ
  let chart := FiniteAlgebraUnits.pointChart (Module.finBasis E A) K t
  change completionJacquetLanglandsPair p (r + 1) Δ X Y π (τ.comp chart.symm.toMonoidHom)
  let : ValuativeRel K := (CompletionPadic.topologicalData p).valuativeRel
  have : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData p).localField
  let e : σ.Equiv (τ.comp chart.symm.toMonoidHom) :=
    Representation.Equiv.mk eσ.toLinearEquiv fun x =>
      LinearMap.ext fun z => by
        have he := DFunLike.congr_fun (eσ.toIntertwiningMap.isIntertwining' (chart.symm x)) z
        change eσ.toLinearEquiv (σ (chart (chart.symm x)) z) =
          τ (chart.symm x) (eσ.toLinearEquiv z) at he
        rwa [MulEquiv.apply_symm_apply] at he
  exact IsJacquetLanglandsPair.of_equiv (Representation.Equiv.refl π) e h

/-- A finite split equivalence in the spectral charts gives split local transfer. -/
theorem isSplitLocalTransfer_of_equiv
    (s : CompletedAlgebra E A p ≃ₐ[K] Matrix (Fin (r + 1)) (Fin (r + 1)) K)
    {X Y : ModuleCat ℂ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (FiniteLocalGL E (r + 1) p) X)
    (ρ : Representation ℂ
      (PlaceGroupPoints E (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
        (CommRingCat.of E)) (.inr p)) V)
    (τ : Representation ℂ (PlaceGroupPoints E (divisionGroup (E := E) (A := A)) (.inr p)) Y)
    (e : π.Equiv (ρ.comp (matrixTraceChart (r := r) p).symm.toMonoidHom))
    (f : τ.Equiv (ρ.comp (splitLocalTraceChart p s).toMonoidHom)) :
    IsSplitLocalTransfer (A := A) p X π Y τ :=
  ⟨s, ⟨(CuspidalSupport.equivComp e
    (FiniteAlgebraUnits.PlaceChart.matrixChart A p r s).toMonoidHom).trans f.symm⟩⟩

end LocalTransfer

end Langlands.Shimura.HarrisClozel
