import Langlands.Stabilization.Elliptic.TorusLocalizationFiniteCochain
import Langlands.GroupScheme.Torus.RationalCocharacterLift
import Langlands.ClassFieldTheory.Global.LocalClassExtension

/-! # Norm-zero cocharacters from torsion coinvariants at a finite place -/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative IsDedekindDomain
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Elliptic.TorusTransfer

open Global GroupScheme Galois GaloisCohomology Endoscopy Endoscopy.LocalDuality TwistedConjugacy
open TransferFactor.Global LocalTorusComparison ClassFieldTheory.Global ClassFieldTheory.Local
open Global.AdelicFunctoriality Global.CompletionPadic
open scoped Global.AdelicFunctoriality.FiniteExtension
open ProfiniteCohomology BrauerComparison Representation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite

variable {F : Type} [Field F] [NumberField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))


section Norm

/-- When the action factors through a finite quotient, a representative of a torsion class of
coinvariants has norm zero. -/
theorem norm_eq_zero_of_torsion {G Y : Type*} [Group G] [AddCommGroup Y] [Module.IsTorsionFree ℤ Y]
    (ρ : Representation ℤ G Y) (N : Subgroup G) [N.Normal] [Fintype (G ⧸ N)]
    (hN : ∀ n ∈ N, ∀ y, ρ n y = y) (y : Y)
    (hy : Coinvariants.mk ρ y ∈ Submodule.torsion ℤ (Coinvariants ρ)) :
    ∑ a : G ⧸ N, ρ (Quotient.out a) y = 0 := by
  let Nm : Y →ₗ[ℤ] Y := ∑ a : G ⧸ N, ρ (Quotient.out a)
  have hval (y : Y) : Nm y = ∑ a : G ⧸ N, ρ (Quotient.out a) y := LinearMap.sum_apply _ _ _
  have hout (a : G ⧸ N) (g : G) (y : Y) :
      ρ (Quotient.out a * g) y = ρ (Quotient.out (a * (g : G ⧸ N))) y := by
    have hm : ((Quotient.out a * g : G) : G ⧸ N) = ((Quotient.out (a * (g : G ⧸ N)) : G) : G ⧸ N) := by
      rw [QuotientGroup.out_eq', QuotientGroup.mk_mul, QuotientGroup.out_eq']
    have hn := QuotientGroup.eq.mp hm
    have he : Quotient.out (a * (g : G ⧸ N)) =
        (Quotient.out a * g) * ((Quotient.out a * g)⁻¹ * Quotient.out (a * (g : G ⧸ N))) := by
      group
    rw [he, map_mul ρ (Quotient.out a * g), Module.End.mul_apply, hN _ hn]
  have hNm (g : G) : Nm ∘ₗ ρ g = Nm := LinearMap.ext fun y => by
    rw [LinearMap.comp_apply, hval, hval]
    have h1 (a : G ⧸ N) : ρ (Quotient.out a) (ρ g y) = ρ (Quotient.out (a * (g : G ⧸ N))) y := by
      rw [← Module.End.mul_apply, ← map_mul, hout]
    simp only [h1]
    exact Fintype.sum_equiv (Equiv.mulRight (g : G ⧸ N)) _ _ fun a => rfl
  obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff _).mp hy
  change (n.val : ℤ) • Coinvariants.mk ρ y = 0 at hn
  have h := congrArg (Coinvariants.lift ρ Nm hNm) hn
  rw [map_zsmul, map_zero, Coinvariants.lift_mk] at h
  rw [← hval]
  exact (smul_eq_zero.mp h).resolve_left (nonZeroDivisors.ne_zero n.property)

end Norm

section Level

variable (ιP : PlaceEmbeddings F (AlgebraicClosure F)) (E : IntermediateField F (AlgebraicClosure F))
  [NumberField E] [IsGalois F E] [FiniteDimensional F E] (v : HeightOneSpectrum (NumberField.RingOfIntegers F))

attribute [local instance] completedAlgebra completedTower

/-- The subgroup of the level acts trivially on the local cocharacters. -/
theorem completedLevel_fixes (hT : IsTorus T.toGrp)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (σ : Gal(AlgebraicClosure (v.adicCompletion F)/v.adicCompletion F))
    (hσ : σ ∈ ((completedLevel ιP E v).subgroup : Subgroup _))
    (m : Endoscopy.Rigid.Ylat (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))
      (atField F (v.adicCompletion F) T)) :
    torusAction (v.adicCompletion F) (AlgebraicClosure (v.adicCompletion F))
      (atField F (v.adicCompletion F) T) σ m = m := by
  obtain ⟨y, hy⟩ := (chart F (v.adicCompletion F) T (ιP.finite v) hT).surjective m
  obtain ⟨x, rfl⟩ := (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) T hs).2 y
  have hy' : chart F (v.adicCompletion F) T (ιP.finite v) hT
      (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T x) = m := hy
  rw [← hy', ← chart_extension_galois T (v.adicCompletion F) E (ιP.finite v) hT hs σ x,
    finite_restrict ιP E v σ, (mem_completedLevel_iff ιP E v σ).mp hσ, map_one, map_one,
    Module.End.one_apply]

local notation "L" => v.adicCompletion F
local notation "M" => AlgebraicClosure (v.adicCompletion F)
local notation "S" => atField F (v.adicCompletion F) T
local notation "q" => localPlace ιP E v

/-- Transport the vanishing norm of a torsion representative through the chart and reindex
by the Galois group of the completed extension. -/
theorem finite_norm_zero (hT : IsTorus T.toGrp)
    (hs : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T).toGrp)
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj T))
    (lam : Endoscopy.Rigid.Ylat L M S)
    (hlam : chart F L T (ιP.finite v) hT
      (cocharacterLattice.towerExtension F E (AlgebraicClosure F) T x) = lam)
    (htor : Coinvariants.mk (torusAction L M S) lam ∈
      Submodule.torsion ℤ (Coinvariants (torusAction L M S))) :
    (∑ h : CompletionGalois v q, cocharacterLattice.galoisRepresentation F E T
      (FundamentalClass.decompositionHom v q h) x) = 0 := by
  have : Module.IsTorsionFree ℤ (Endoscopy.Rigid.Ylat L M S) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice M
      (IsTorus.baseChange (K := M) (local_isTorus F L T hT))
  have hn : (∑ a : (completedLevel ιP E v).Quot, torusAction L M S (Quotient.out a) lam) = 0 :=
    norm_eq_zero_of_torsion (torusAction L M S) (completedLevel ιP E v).subgroup
      (completedLevel_fixes T ιP E v hT hs) lam htor
  apply (cocharacterLattice.towerExtension_bijective F E (AlgebraicClosure F) T hs).1
  apply (chart F L T (ιP.finite v) hT).injective
  rw [map_zero, map_zero, map_sum, map_sum, ← hn]
  symm
  refine Fintype.sum_equiv (Equiv.ofBijective _ (quotRes_bijective ιP E v)) _ _ fun a => ?_
  have ha : quotRes ιP E v a = completedRes ιP E v (Quotient.out a) := by
    rw [← quotRes_mk]
    exact congrArg (quotRes ιP E v) (QuotientGroup.out_eq' a).symm
  rw [Equiv.ofBijective_apply, ha, ← finite_restrict ιP E v (Quotient.out a), ← hlam]
  exact (chart_extension_galois T L E (ιP.finite v) hT hs (Quotient.out a) x).symm

omit [FiniteDimensional F E] in
/-- A representative of the arithmetic fundamental class for the completed extension. -/
theorem exists_completion_fundamental :
    ∃ z : CompletionUnitCocycle v q, IsFundamentalClass (padicField v).Carrier ((q).adicCompletion E)
      ((arithmeticFamily v).relative (padicField v) ((q).adicCompletion E)) z.cohomologyClass := by
  have hf : (arithmeticFamily v).FundamentalClasses :=
    (localRelativeClassFormation.{0} (residuePrime v)).choose_spec.2.2.2.2.1
  obtain ⟨b, hb, _⟩ := (hf (padicField v) ((q).adicCompletion E)).1
  obtain ⟨z, hz⟩ := CompletionUnitCocycle.cohomologyClass_surjective v q b
  exact ⟨z, hz.symm ▸ hb⟩

end Level

end Langlands.Stabilization.Elliptic.TorusTransfer
