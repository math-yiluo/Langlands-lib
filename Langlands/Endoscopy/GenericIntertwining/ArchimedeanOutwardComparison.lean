import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDetectedStability

/-! # Ordinary and twisted Whittaker equations from outward charts -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Shimura _root_.MeasureTheory
  SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel SmoothModel.Component
  SmoothModel.PhaseCoordinate

universe u v b

variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {U : Subgroup G} {χ : U →* ℂˣ} {a : ℝˣ}

namespace SmoothModel.OutwardCharts

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {R : RealReductiveGroup 𝔸 G}
  {S T : ParabolicPair R} {cells : CompactLabel S → JacquetCell U} {D : RootSpectrum S}
  {π : HilbertRepresentation.{v,b} S.leviSubgroup} {t : S.ComplexDual} {ℓ : π.Space →L[ℂ] ℂ}
  (C : OutwardCharts S cells χ a) (d : D.Detected (onZero π) a) (hp : S.IsMinimal)
  (hi : (onZero π).IsIrreducible) (hu : (onZero π).IsUnitary) (hn : ℓ ≠ 0) (j : CompactLabel S)

private local instance (w : WeylLift S T) : MeasurableSpace w.domain := borel _
private local instance (w : WeylLift S T) : BorelSpace w.domain := ⟨rfl⟩

/-- A regular normalization obtained from a detected spectrum and one continuous form. -/
def normalizedFamily : j.lift.MeromorphicFamily (onZero π) 0 := (C.family d hp hi hu hn j).choose

theorem regular : (d.realTrace j).splitData.RegularNormalization (C.normalizedFamily d hp hi hu hn j) :=
  (C.family d hp hi hu hn j).choose_spec.1

theorem hasValue (ht : ∀ X, (t X).re = 0) :
    (d.realTrace j).splitData.HasValue (onZero π) t ((C.normalizedFamily d hp hi hu hn j).op t) :=
  ⟨_,_,C.regular d hp hi hu hn j,(C.regular d hp hi hu hn j).regular.at_imaginary ht,rfl⟩

theorem comparison (h : CuspidalJacquetExistence.{u,v,b}) (ht : ∀ X, (t X).re = 0)
    (hs : D.StableAt (baseLabel S) j t) :
    (C.normalizedFamily d hp hi hu hn j).JacquetComparison t 1
      (cells (baseLabel S)) (cells j) χ ℓ.toLinearMap :=
  (C.family d hp hi hu hn j).choose_spec.2 h t ht hs

include C d hp hi hu in
theorem local_of_stable (h : CuspidalJacquetExistence.{u,v,b}) (ht : ∀ X, (t X).re = 0)
    (hs : D.StableAt (baseLabel S) j t) : ∃! A, LocalComparison π cells χ t a j A := by
  let : Nontrivial π.Space := hi.1
  obtain ⟨f,hf,_⟩ := exists_dual_vector' ℂ (0 : π.Space)
  have hf' : f ≠ 0 := norm_ne_zero_iff.mp (hf.symm ▸ one_ne_zero)
  have v := C.hasValue d hp hi hu hf' j ht
  let A := (C.normalizedFamily d hp hi hu hf' j).op t
  suffices c : LocalComparison π cells χ t a j A from ⟨A,c,fun _ hB => hB.unique c⟩
  refine (localComparison_iff d hi.1).mpr ⟨⟨f,hf⟩,fun I hm B => v.eq_of_matches hu hm,?_⟩
  intro ℓ hn
  have he : (C.normalizedFamily d hp hi hu hn j).op t = A := (C.hasValue d hp hi hu hn j ht).unique v hu
  have c := C.comparison d hp hi hu hn j h ht hs
  choose Ω e nz using fun i => (C.generic i).choose_spec.family_of_minimal (σ := i.lift.act (onZero π))
    h (minimal hp i) (i.lift.act_unitary hu) (i.lift.act_irreducible hi) (ℓ := ℓ) hn
  refine ⟨Ω,fun i => ⟨e i,nz i⟩,?_,?_⟩
  · rw [← he]
    exact (c.at_families (e _) (e j)).whittaker rfl
  · intro ε he' hε
    rw [← he]
    exact (c.at_families ((C.translations _ _ he').left_entire he' hε (e ε)) (e j)).whittaker rfl

include C hp hi hu in
theorem local_of_symmetry (h : CuspidalJacquetExistence.{u,v,b}) (ht : ∀ X, (t X).re = 0)
    (hπ : SplitAction π t) (hk : ∀ m, ∃ z : ℂ, (onZero π).action m = z • ContinuousLinearMap.id ℂ _)
    (hr : ∀ f, LeviSymmetry π f j) : ∃! A, LocalComparison π cells χ t a j A := by
  let : Nontrivial π.Space := hi.1
  obtain ⟨D,d⟩ := C.exists_spectrum hi.1 hk
  obtain ⟨f,hf,_⟩ := exists_dual_vector' ℂ (0 : π.Space)
  have hf' : f ≠ 0 := norm_ne_zero_iff.mp (hf.symm ▸ one_ne_zero)
  exact C.local_of_stable d hp hi hu j h ht (d.stable hπ hi.1 hf' (hr f))

end SmoothModel.OutwardCharts

namespace ClassicalForm.FlagPair

variable {N : ℕ} {K : Type u} [RCLike K] [IsModuleTopology ℝ (Matrix (Fin N) (Fin N) K)]
  {R : RealReductiveGroup (Matrix (Fin N) (Fin N) K) G} {lab : Fin N → ℤ}
  (P : FlagPair R lab) (hl : Function.Injective lab) {π : HilbertRepresentation.{v,b} P.pair.leviSubgroup}
  (hi : π.IsIrreducible) (hu : π.IsUnitary) {cells : CompactLabel P.pair → JacquetCell U}
  (C : OutwardCharts P.pair cells χ a) (h : CuspidalJacquetExistence.{u,v,b}) {j : CompactLabel P.pair}

include hl C h

theorem ordinary_outward (w : WeylLift P.pair P.pair) (hk : w.rep ∈ R.maximalCompact)
    (he : π.IsEquivalent (w.actFull π)) :
    ∃! A, LocalComparison π cells χ (P.phaseParameter hi hu) a ⟨P.pair,w,hk⟩ A := by
  obtain ⟨hs,ht⟩ := P.phaseParameter_spec hi hu
  have hi' := hs.irreducible hi
  have hu' : (onZero π).IsUnitary := fun m => hu ⟨m,m.property.1⟩
  exact C.local_of_symmetry (P.minimal_of_injective hl) hi' hu' _ h ht hs
    (fun m => P.scalar hl hi' hu' ⟨m,m.property.1⟩) (fun f => P.ordinary_symmetry hl hi' hu' f w hk he)

theorem twisted_outward {τ : G ≃* G} {ι : AlgebraInvolution ℝ (Matrix (Fin N) (Fin N) K)}
    {θ : P.pair.splitPart ≃ₗ[ℝ] j.pair.splitPart} (hτ : ParabolicPair.InverseTwist τ ι θ)
    (he : π.IsEquivalent (j.lift.actTwisted hτ π)) :
    ∃! A, LocalComparison π cells χ (P.phaseParameter hi hu) a j A := by
  obtain ⟨hs,ht⟩ := P.phaseParameter_spec hi hu
  have hi' := hs.irreducible hi
  have hu' : (onZero π).IsUnitary := fun m => hu ⟨m,m.property.1⟩
  exact C.local_of_symmetry (P.minimal_of_injective hl) hi' hu' _ h ht hs
    (fun m => P.scalar hl hi' hu' ⟨m,m.property.1⟩) (fun f => P.twisted_symmetry hl hi' hu' f hτ he)

end ClassicalForm.FlagPair
end Langlands.Endoscopy.GenericIntertwining
