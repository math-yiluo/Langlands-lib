import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Langlands.Algebra.FiniteSimpleQuotientNilpotenceProof
import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremStatement
import Langlands.Representation.RealReductive.CompactEnvelopingInductionCompatibleProof
import Langlands.Representation.RealReductive.CompactEnvelopingInductionProjectiveProof
import Langlands.Representation.RealReductive.CompactEnvelopingCoinvariantCenterFiniteProof
import Langlands.Representation.RealReductive.NilradicalQuotientAction
import Langlands.Representation.RealReductive.MinimalParabolicZeroLeviCompact
import Langlands.Representation.RealReductive.CompactFiniteDimensionalUnitary
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFrobeniusProof
import Langlands.Representation.RealReductive.TensoringCenterImage
import Langlands.Algebra.SchurProof
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction

/-! # The algebraic subquotient theorem for a minimal parabolic -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean (GKStableSubspaces IsGKSubmodule)
open Langlands.Archimedean.HarishChandraPair
open CompactEnvelopingInduction
open MeasureTheory

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w' w''

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

private theorem coinvariantEndomorphism_apply_injective (P : ParabolicPair R)
    (hP : P.IsMinimal) (E : ModuleRep.{v, u, w} R.compactPair) :
    Function.Injective (coinvariantEndomorphism P E) := by
  intro f g hfg
  apply sub_eq_zero.mp
  have hf : coinvariantEndomorphism P E (f - g) = 0 := by
    exact ((coinvariantEndomorphism P E).toLinearMap.map_sub f g).trans (sub_eq_zero.mpr hfg)
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (f - g).val x = 0
  apply compactEnvelopingNilradicalDetection 𝔸 G R P hP E
  intro k
  have h : (nilradicalImage P E).mkQ (groupAction E k ((f - g).val x)) = 0 := by
    rw [← ((mem_endomorphismAlgebra_iff E (f - g).val).mp (f - g).property).1 k x,
      ← coinvariantEndomorphism_mkQ, hf, LinearMap.zero_apply]
  rw [← nilradicalCoordinates_mkQ, h, map_zero]

private theorem centerLinearCoinvariantEndomorphism_injective (hR : R.IsInnerType)
    (P : ParabolicPair R) (hP : P.IsMinimal) (E : ModuleRep.{v, u, w} R.compactPair) :
    Function.Injective (centerLinearCoinvariantEndomorphism P E hR) := by
  intro f g h
  apply coinvariantEndomorphism_apply_injective P hP E
  exact LinearMap.ext fun x => DFunLike.congr_fun h x

private theorem rank_le_aleph0_of_compactInduction (E : ModuleRep.{v, u, w} R.compactPair)
    [Module.Finite ℂ E.Space] (X : GKModule.{u, v, w'} R)
    (p : Space E →ₗ[ℂ] X.Space) (hp : Function.Surjective p) :
    Module.rank ℂ X.Space ≤ Cardinal.aleph0 := by
  let mk := (InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)).mkQ
  let b := (pbwMonomialBasis (Module.finBasis ℂ R.complexLieAlgebra)).tensorProduct
    (Module.finBasis ℂ E.Space)
  have hB : Cardinal.mk ((Fin (Module.finrank ℂ R.complexLieAlgebra) →₀ ℕ) ×
      Fin (Module.finrank ℂ E.Space)) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hT : Module.rank ℂ (U ⊗[ℂ] E.Space) ≤ Cardinal.aleph0 := by
    apply Cardinal.lift_le.mp
    rw [← b.mk_eq_rank, Cardinal.lift_aleph0]
    simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hB
  have h := LinearMap.lift_rank_le_of_surjective (p.comp mk)
    (hp.comp (Submodule.mkQ_surjective _))
  apply Cardinal.lift_le.mp
  exact h.trans (by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hT)

private def jointActions (X : GKModule.{u, v, w} R) : Set (Module.End ℂ X.Space) :=
  Set.range X.compactAction ∪ Set.range X.lieAction

private def jointActionAlgebra (X : GKModule.{u, v, w} R) : Subalgebra ℂ (Module.End ℂ X.Space) :=
  Algebra.adjoin ℂ (jointActions X)

private theorem jointActionModule_simple (X : GKModule.{u, v, w} R) (hX : X.IsIrreducible) :
    IsSimpleModule (jointActionAlgebra X) X.Space := by
  let : Nontrivial X.Space := hX.1
  refine { eq_bot_or_eq_top := fun W => ?_ }
  let W₀ := W.restrictScalars ℂ
  have hK (k : R.maximalCompact) (x : X.Space) (hx : x ∈ W₀) :
      X.compactAction k x ∈ W₀ :=
    W.smul_mem ⟨X.compactAction k, Algebra.subset_adjoin (Or.inl ⟨k, rfl⟩)⟩ (x := x) hx
  have hL (Z : R.complexLieAlgebra) (x : X.Space) (hx : x ∈ W₀) :
      X.lieAction Z x ∈ W₀ :=
    W.smul_mem ⟨X.lieAction Z, Algebra.subset_adjoin (Or.inr ⟨Z, rfl⟩)⟩ (x := x) hx
  rcases hX.2 W₀ hK hL with h | h
  · exact Or.inl (Submodule.restrictScalars_injective ℂ _ _ h)
  · exact Or.inr (Submodule.restrictScalars_injective ℂ _ _ h)

private theorem exists_centralCharacter_of_rank_le (hR : R.IsInnerType) (X : GKModule.{u, v, w} R)
    (hX : X.IsIrreducible) (hrank : Module.rank ℂ X.Space ≤ Cardinal.aleph0) :
    ∃ χ : R.envelopingCenter →ₐ[ℂ] ℂ, ∀ (z : R.envelopingCenter) (x : X.Space),
      UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val x = χ z • x := by
  let ρ := UniversalEnvelopingAlgebra.lift ℂ X.lieAction
  have hc (z : R.envelopingCenter) :
      jointActionAlgebra X ≤ Subalgebra.centralizer ℂ {ρ z.val} := by
    apply Algebra.adjoin_le
    rintro _ (⟨k, rfl⟩ | ⟨Z, rfl⟩) <;>
      apply (Subalgebra.mem_centralizer_iff ℂ).mpr <;> rintro _ rfl
    · apply LinearMap.ext
      intro x
      change ρ z.val (X.compactAction k x) = X.compactAction k (ρ z.val x)
      dsimp only [ρ]
      rw [IsGKModule.envelopingAction_equivariant X.compatible,
        innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z.val z.property]
    · have h := congrArg ρ (Subalgebra.mem_center_iff.mp z.property
        (UniversalEnvelopingAlgebra.ι ℂ Z))
      simpa only [ρ, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using h.symm
  let C : R.envelopingCenter →ₐ[ℂ] Module.End (jointActionAlgebra X) X.Space :=
    { toFun := fun z =>
        { (ρ z.val).toAddHom with
          map_smul' := fun a x =>
            LinearMap.congr_fun ((Subalgebra.mem_centralizer_iff ℂ).mp (hc z a.property)
              _ (Set.mem_singleton _)) x }
      map_one' := LinearMap.ext fun x => LinearMap.congr_fun (map_one ρ) x
      map_mul' := fun z z' => LinearMap.ext fun x => LinearMap.congr_fun (map_mul ρ z.val z'.val) x
      map_zero' := LinearMap.ext fun x => LinearMap.congr_fun (map_zero ρ) x
      map_add' := fun z z' => LinearMap.ext fun x => LinearMap.congr_fun (map_add ρ z.val z'.val) x
      commutes' := fun c => LinearMap.ext fun x => LinearMap.congr_fun (ρ.commutes c) x }
  let e := AlgEquiv.ofBijective
    (Algebra.ofId ℂ (Module.End (jointActionAlgebra X) X.Space))
    (Langlands.Renard.schurScalarOfModuleRankCountable (jointActionAlgebra X) X.Space
      (jointActionModule_simple X hX) hrank)
  refine ⟨e.symm.toAlgHom.comp C, fun z x => ?_⟩
  exact (LinearMap.congr_fun (e.apply_symm_apply (C z)) x).symm

section Specialization

variable {C J : Type*} [CommRing C] [Algebra ℂ C] [AddCommGroup J]
  [Module C J] [Module ℂ J] [IsScalarTower ℂ C J]

private abbrev specializationSubmodule (I : Ideal C) : Submodule C J := I • ⊤

private def specializationProjection (I : Ideal C) :
    J →ₗ[ℂ] J ⧸ specializationSubmodule (J := J) I :=
  (specializationSubmodule I).mkQ.restrictScalars ℂ

private theorem specializationProjection_surjective (I : Ideal C) :
    Function.Surjective (specializationProjection (J := J) I) :=
  Submodule.mkQ_surjective (specializationSubmodule (J := J) I)

private theorem finite_specialization [Module.Finite C J] (χ : C →ₐ[ℂ] ℂ) :
    Module.Finite ℂ (J ⧸ (RingHom.ker χ.toRingHom • ⊤ : Submodule C J)) := by
  let S : Submodule C J := RingHom.ker χ.toRingHom • ⊤
  let : Algebra C ℂ := χ.toRingHom.toAlgebra
  have : IsScalarTower C ℂ (J ⧸ S) := IsScalarTower.of_algebraMap_smul fun c q => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
    change χ c • S.mkQ x = c • S.mkQ x
    rw [← algebraMap_smul C (χ c), ← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub,
      ← sub_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul
      (show algebraMap ℂ C (χ c) - c ∈ RingHom.ker χ.toRingHom by
        change χ (algebraMap ℂ C (χ c) - c) = 0
        rw [map_sub, χ.commutes, Algebra.algebraMap_self_apply, sub_self])
      (Submodule.mem_top : x ∈ (⊤ : Submodule C J))
  exact Module.Finite.of_restrictScalars_finite C ℂ (J ⧸ S)

private def specializationEnd (I : Ideal C) :
    Module.End C J →+* Module.End ℂ (J ⧸ (I • ⊤ : Submodule C J)) := by
  let S : Submodule C J := I • ⊤
  let descend (f : Module.End C J) : Module.End ℂ (J ⧸ S) :=
    (S.mapQ S f (by simpa only [Submodule.comap_top] using
      Submodule.smul_comap_le_comap_smul f (⊤ : Submodule C J) I)).restrictScalars ℂ
  refine { toFun := descend, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
    rfl
  · intro f g
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
    rfl
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
    exact S.mkQ.map_zero
  · intro f g
    apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective S q
    exact S.mkQ.map_add _ _

private theorem specializationEnd_mkQ (I : Ideal C) (f : Module.End C J) (x : J) :
    specializationEnd I f ((I • ⊤ : Submodule C J).mkQ x) =
      (I • ⊤ : Submodule C J).mkQ (f x) :=
  rfl

private theorem range_pow_le_of_specialization (I : Ideal C) (f : Module.End C J)
    {n : ℕ} (h : specializationEnd I f ^ n = 0) : LinearMap.range (f ^ n) ≤ I • ⊤ := by
  rintro _ ⟨x, rfl⟩
  rw [← map_pow] at h
  have hx := DFunLike.congr_fun h ((I • ⊤ : Submodule C J).mkQ x)
  rw [specializationEnd_mkQ, LinearMap.zero_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero] at hx
  exact hx

omit [Module ℂ J] [IsScalarTower ℂ C J] in
private theorem specialization_eq_zero_of_fixed [Module.Finite C J]
    {A V : Type*} [Ring A] [Algebra C A] [AddCommGroup V] [Module ℂ V]
    (χ : C →ₐ[ℂ] ℂ) (j : A →ₐ[C] Module.End C J) (hj : Function.Injective j)
    (a : A) (n : ℕ) (hn : LinearMap.range (j a ^ n) ≤ RingHom.ker χ.toRingHom • ⊤)
    (e : A →+ V) (he₁ : ∀ c b, e (c • b) = χ c • e b) (he₂ : ∀ b, e (a * b) = e b) :
    e 1 = 0 := by
  let I := RingHom.ker χ.toRingHom
  obtain ⟨r, hr, -, hcoeff, hz⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero C
      (j a ^ n) I hn
  have hr₀ : Polynomial.aeval (a ^ n) r = 0 := by
    apply hj
    rw [← Polynomial.aeval_algHom_apply j, map_pow, hz, map_zero]
  have he := (congrArg e hr₀).trans (map_zero e)
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, map_add, map_sum,
    hr.coeff_natDegree, one_smul] at he
  have hsum : ∑ k ∈ Finset.range r.natDegree, e (r.coeff k • ((a ^ n) ^ k)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hc : r.coeff k ∈ I :=
      I.pow_le_self (Nat.ne_of_gt (Nat.sub_pos_of_lt (Finset.mem_range.mp hk))) (hcoeff k)
    rw [he₁, show χ (r.coeff k) = 0 from hc, zero_smul]
  have hp (m : ℕ) : e (a ^ m) = e 1 := by
    induction m with
    | zero => rw [pow_zero]
    | succ m hm => rw [pow_succ', he₂, hm]
  rwa [hsum, zero_add, ← pow_mul, hp] at he

end Specialization

private theorem compactInduction_intertwiner_central (hR : R.IsInnerType)
    (E : ModuleRep.{v, u, w} R.compactPair) (X : GKModule.{u, v, w'} R)
    (p : Space E →ₗ[ℂ] X.Space) (hp : CompactEnvelopingInduction.IsIntertwiner E X p)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : R.envelopingCenter) (x : X.Space),
      UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val x = χ z • x)
    (z : R.envelopingCenter) (x : Space E) :
    p ((centerEndomorphism E hR z).val x) = χ z • p x := by
  have h : envelopingAction E = UniversalEnvelopingAlgebra.lift ℂ (lieAction E) :=
    (UniversalEnvelopingAlgebra.lift_unique ℂ (lieAction E) _).mp rfl
  rw [centerEndomorphism_coe, h]
  exact (Langlands.Archimedean.envelopingAction_intertwine
    (lieAction E) X.lieAction p hp.2 z.val x).trans (hχ z _)

private abbrev SpecializedCoinvariants (P : ParabolicPair R)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :=
  letI := coinvariantCenterModule P E hR
  NilradicalCoinvariants P E ⧸
    specializationSubmodule (J := NilradicalCoinvariants P E) (RingHom.ker χ.toRingHom)

local instance specializedCoinvariantsModule (P : ParabolicPair R)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
    Module ℂ (SpecializedCoinvariants P E hR χ) :=
  letI := coinvariantCenterModule P E hR
  letI := coinvariantCenter_isScalarTower P E hR
  Submodule.Quotient.module' (specializationSubmodule (J := NilradicalCoinvariants P E)
    (RingHom.ker χ.toRingHom))

private def specializedQuotient (P : ParabolicPair R)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
    Space E →ₗ[ℂ] SpecializedCoinvariants P E hR χ := by
  letI := coinvariantCenterModule P E hR
  letI := coinvariantCenter_isScalarTower P E hR
  exact (specializationProjection (RingHom.ker χ.toRingHom)).comp (nilradicalImage P E).mkQ

private theorem specializedQuotient_surjective (P : ParabolicPair R)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
    Function.Surjective (specializedQuotient P E hR χ) :=
  let := coinvariantCenterModule P E hR
  let := coinvariantCenter_isScalarTower P E hR
  (specializationProjection_surjective (J := NilradicalCoinvariants P E)
    (RingHom.ker χ.toRingHom)).comp (Submodule.mkQ_surjective (nilradicalImage P E))

private theorem specializedQuotient_eq_zero (P : ParabolicPair R)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    {x : Space E} (hx : x ∈ nilradicalImage P E) : specializedQuotient P E hR χ x = 0 := by
  unfold specializedQuotient
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]

private theorem specializedCoinvariants_finite (P : ParabolicPair R) (hP : P.IsMinimal)
    (E : ModuleRep.{v, u, w} R.compactPair) [Module.Finite ℂ E.Space]
    (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
    Module.Finite ℂ (SpecializedCoinvariants P E hR χ) :=
  let := coinvariantCenterModule P E hR
  let := coinvariantCenter_isScalarTower P E hR
  let := compactEnvelopingCoinvariantCenterFinite 𝔸 G R hR P hP E
  finite_specialization (J := NilradicalCoinvariants P E) χ

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 160000 in
private def specializedEndomorphism (P : ParabolicPair R)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
    endomorphismAlgebra E →+* Module.End ℂ (SpecializedCoinvariants P E hR χ) :=
  letI := coinvariantCenterModule P E hR
  letI := coinvariantCenter_isScalarTower P E hR
  letI := endomorphismCenterAlgebra E hR
  (specializationEnd (RingHom.ker χ.toRingHom)).comp
    (centerLinearCoinvariantEndomorphism P E hR).toRingHom

private theorem specializedEndomorphism_apply (P : ParabolicPair R)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (a : endomorphismAlgebra E) (x : Space E) :
    specializedEndomorphism P E hR χ a (specializedQuotient P E hR χ x) =
      specializedQuotient P E hR χ (a.val x) :=
  rfl

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem compactInduction_intertwiner_eq_zero_of_specialization
    (hR : R.IsInnerType) (P : ParabolicPair R) (hP : P.IsMinimal)
    (E : ModuleRep.{v, u, w} R.compactPair) [Module.Finite ℂ E.Space]
    (X : GKModule.{u, v, w'} R) (p : Space E →ₗ[ℂ] X.Space)
    (hp : CompactEnvelopingInduction.IsIntertwiner E X p)
    (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (hχ : ∀ (z : R.envelopingCenter) (x : X.Space),
      UniversalEnvelopingAlgebra.lift ℂ X.lieAction z.val x = χ z • x)
    (a : endomorphismAlgebra E) (ha : p.comp a.val = p)
    (haNil : IsNilpotent (specializedEndomorphism P E hR χ a)) : p = 0 := by
  let centerModule : Module R.envelopingCenter (NilradicalCoinvariants P E) :=
    coinvariantCenterModule P E hR
  let : IsScalarTower ℂ R.envelopingCenter (NilradicalCoinvariants P E) :=
    coinvariantCenter_isScalarTower P E hR
  let centerAlgebra : Algebra R.envelopingCenter (endomorphismAlgebra E) :=
    endomorphismCenterAlgebra E hR
  let centerFinite : Module.Finite R.envelopingCenter (NilradicalCoinvariants P E) :=
    compactEnvelopingCoinvariantCenterFinite 𝔸 G R hR P hP E
  let j : endomorphismAlgebra E →ₐ[R.envelopingCenter]
      Module.End R.envelopingCenter (NilradicalCoinvariants P E) :=
    centerLinearCoinvariantEndomorphism P E hR
  let I := RingHom.ker χ.toRingHom
  have hj : Function.Injective j := centerLinearCoinvariantEndomorphism_injective hR P hP E
  obtain ⟨n, hn⟩ := haNil
  change specializationEnd I (j a) ^ n = 0 at hn
  have hrange : LinearMap.range (j a ^ n) ≤ I • ⊤ :=
    range_pow_le_of_specialization I (j a) hn
  apply LinearMap.ext
  intro x
  let eval : endomorphismAlgebra E →+ X.Space :=
    { toFun := fun b => p (b.val x)
      map_zero' := map_zero p
      map_add' := fun b c => p.map_add (b.val x) (c.val x) }
  have hscalar (c : R.envelopingCenter) (b : endomorphismAlgebra E) :
      eval (c • b) = χ c • eval b :=
    compactInduction_intertwiner_central hR E X p hp χ hχ c (b.val x)
  have hfix (b : endomorphismAlgebra E) : eval (a * b) = eval b :=
    DFunLike.congr_fun ha (b.val x)
  have hstep := @specialization_eq_zero_of_fixed
    R.envelopingCenter (NilradicalCoinvariants P E)
    (inferInstanceAs (CommRing R.envelopingCenter))
    (inferInstanceAs (Algebra ℂ R.envelopingCenter))
    (inferInstanceAs (AddCommGroup (NilradicalCoinvariants P E))) centerModule centerFinite
    (endomorphismAlgebra E) X.Space (inferInstanceAs (Ring (endomorphismAlgebra E)))
    centerAlgebra X.addCommGroup X.complexModule χ j hj a n hrange
  exact hstep eval hscalar hfix

private theorem commute_descended {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (q : V →ₗ[ℂ] W) (hq : Function.Surjective q)
    {a b : Module.End ℂ V} {a' b' : Module.End ℂ W}
    (ha : ∀ x, a' (q x) = q (a x)) (hb : ∀ x, b' (q x) = q (b x)) (h : Commute a b) :
    Commute a' b' := by
  apply LinearMap.ext
  intro y
  obtain ⟨x, rfl⟩ := hq y
  simp only [Module.End.mul_apply, ha, hb]
  exact congrArg q (DFunLike.congr_fun h.eq x)

private theorem nilradicalImage_eq_nilradicalPower (P : ParabolicPair R)
    (E : ModuleRep.{v, u, w} R.compactPair) :
    nilradicalImage P E = (inducedModule R E).nilradicalPower P 1 := by
  rw [GKModule.nilradicalPower_succ, GKModule.nilradicalPower_zero, nilradicalImage]
  congr 1
  ext x
  exact ⟨fun ⟨Y, y, h⟩ => ⟨Y, Y.property, y, Submodule.mem_top, h⟩,
    fun ⟨Y, hY, y, _, h⟩ => ⟨⟨Y, hY⟩, y, h⟩⟩

private def zeroLeviInclusion (P : ParabolicPair R) (hP : P.IsMinimal) :
    P.zeroLeviSubgroup →* R.maximalCompact :=
  Subgroup.inclusion fun _ hm => P.mem_maximalCompact_of_mem_zeroLeviSubgroup hP hm

private def splitPartComplexInclusion (P : ParabolicPair R) :
    P.splitPart →ₗ[ℝ] R.complexLieAlgebra :=
  (TensorProduct.mk ℝ ℂ R.lieAlgebra 1).comp (Submodule.inclusion P.splitPart_le)

private def centerLinearDescend (P : ParabolicPair R) (E : ModuleRep.{v, u, w} R.compactPair)
    (hR : R.IsInnerType) (T : Module.End ℂ (Space E))
    (hT : nilradicalImage P E ≤ (nilradicalImage P E).comap T)
    (hc : ∀ c x, T ((centerEndomorphism E hR c).val x) = (centerEndomorphism E hR c).val (T x)) :
    letI := coinvariantCenterModule P E hR
    Module.End R.envelopingCenter (NilradicalCoinvariants P E) := by
  letI := coinvariantCenterModule P E hR
  let N := nilradicalImage P E
  exact { (N.mapQ N T hT).toAddHom with
    map_smul' := fun c q => by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective N q
      exact congrArg N.mkQ (hc c x) }

section OperatorDescent

variable {V Q M L : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
  [Monoid M] [AddCommGroup L] [Module ℝ L]

private def descendedRepresentation (π : V →ₗ[ℂ] Q) (hπ : Function.Surjective π)
    (B₀ : Representation ℂ M V) (b : M → Module.End ℂ Q)
    (hb : ∀ m x, b m (π x) = π (B₀ m x)) : Representation ℂ M Q where
  toFun := b
  map_one' := LinearMap.ext fun q => by
    obtain ⟨x, rfl⟩ := hπ q
    rw [hb, map_one, Module.End.one_apply, Module.End.one_apply]
  map_mul' m m' := LinearMap.ext fun q => by
    obtain ⟨x, rfl⟩ := hπ q
    rw [hb, map_mul, Module.End.mul_apply, Module.End.mul_apply, hb, hb]

private def descendedLinearOperators (π : V →ₗ[ℂ] Q) (hπ : Function.Surjective π)
    (D₀ : L →ₗ[ℝ] Module.End ℂ V) (d : L → Module.End ℂ Q)
    (hd : ∀ H x, d H (π x) = π (D₀ H x)) : L →ₗ[ℝ] Module.End ℂ Q where
  toFun := d
  map_add' H H' := LinearMap.ext fun q => by
    obtain ⟨x, rfl⟩ := hπ q
    rw [hd, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hd, hd]
  map_smul' r H := LinearMap.ext fun q => by
    obtain ⟨x, rfl⟩ := hπ q
    rw [RingHom.id_apply, hd, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hd]
    exact (π.restrictScalars ℝ).map_smul r (D₀ H x)

end OperatorDescent

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem exists_specialized_actions (P : ParabolicPair R) (hP : P.IsMinimal)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
    ∃ (B : Representation ℂ P.zeroLeviSubgroup (SpecializedCoinvariants P E hR χ))
      (D : P.splitPart →ₗ[ℝ] Module.End ℂ (SpecializedCoinvariants P E hR χ)),
      (∀ (m : P.zeroLeviSubgroup) (x : Space E), B m (specializedQuotient P E hR χ x) =
        specializedQuotient P E hR χ (groupAction E (zeroLeviInclusion P hP m) x)) ∧
      (∀ (H : P.splitPart) (x : Space E), D H (specializedQuotient P E hR χ x) =
        specializedQuotient P E hR χ (lieAction E (splitPartComplexInclusion P H) x)) := by
  let := coinvariantCenterModule P E hR
  let := coinvariantCenter_isScalarTower P E hR
  let Q := SpecializedCoinvariants P E hR χ
  let π : Space E →ₗ[ℂ] Q := specializedQuotient P E hR χ
  let I := RingHom.ker χ.toRingHom
  have hπ : Function.Surjective π := specializedQuotient_surjective P E hR χ
  let B₀ : Representation ℂ P.zeroLeviSubgroup (Space E) :=
    (groupAction E).comp (zeroLeviInclusion P hP)
  let D₀ : P.splitPart →ₗ[ℝ] Module.End ℂ (Space E) :=
    ((lieAction E).toLinearMap.restrictScalars ℝ).comp (splitPartComplexInclusion P)
  have hB₀ (m : P.zeroLeviSubgroup) (x : Space E) (hx : x ∈ nilradicalImage P E) :
      B₀ m x ∈ nilradicalImage P E := by
    rw [nilradicalImage_eq_nilradicalPower P E] at hx ⊢
    exact (inducedModule R E).compactAction_mem_nilradicalPower_one P m.2.1 hx
  have hD₀ (H : P.splitPart) (x : Space E) (hx : x ∈ nilradicalImage P E) :
      D₀ H x ∈ nilradicalImage P E := by
    rw [nilradicalImage_eq_nilradicalPower P E] at hx ⊢
    exact (inducedModule R E).lieAction_splitPart_mem_nilradicalPower_one P H hx
  let b (m : P.zeroLeviSubgroup) : Module.End ℂ Q :=
    specializationEnd I (centerLinearDescend P E hR (B₀ m) (fun x hx => hB₀ m x hx)
      fun c x => (((mem_endomorphismAlgebra_iff E (centerEndomorphism E hR c).val).mp
        (centerEndomorphism E hR c).property).1 (zeroLeviInclusion P hP m) x).symm)
  let d (H : P.splitPart) : Module.End ℂ Q :=
    specializationEnd I (centerLinearDescend P E hR (D₀ H) (fun x hx => hD₀ H x hx)
      fun c x => (((mem_endomorphismAlgebra_iff E (centerEndomorphism E hR c).val).mp
        (centerEndomorphism E hR c).property).2 (splitPartComplexInclusion P H) x).symm)
  have hb (m : P.zeroLeviSubgroup) (x : Space E) : b m (π x) = π (B₀ m x) := rfl
  have hd (H : P.splitPart) (x : Space E) : d H (π x) = π (D₀ H x) := rfl
  exact ⟨descendedRepresentation π hπ B₀ b hb, descendedLinearOperators π hπ D₀ d hd, hb, hd⟩

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 160000 in
private theorem specializedActions_commute (P : ParabolicPair R) (hP : P.IsMinimal)
    (E : ModuleRep.{v, u, w} R.compactPair) (hR : R.IsInnerType) (χ : R.envelopingCenter →ₐ[ℂ] ℂ)
    (B : Representation ℂ P.zeroLeviSubgroup (SpecializedCoinvariants P E hR χ))
    (D : P.splitPart →ₗ[ℝ] Module.End ℂ (SpecializedCoinvariants P E hR χ))
    (hb : ∀ m x, B m (specializedQuotient P E hR χ x) =
      specializedQuotient P E hR χ (groupAction E (zeroLeviInclusion P hP m) x))
    (hd : ∀ H x, D H (specializedQuotient P E hR χ x) =
      specializedQuotient P E hR χ (lieAction E (splitPartComplexInclusion P H) x)) :
    (∀ H m, Commute (D H) (B m)) ∧ (∀ H H', Commute (D H) (D H')) ∧
      ∀ a : endomorphismAlgebra E, (∀ m, Commute (specializedEndomorphism P E hR χ a) (B m)) ∧
        ∀ H, Commute (specializedEndomorphism P E hR χ a) (D H) := by
  let π := specializedQuotient P E hR χ
  have hπ : Function.Surjective π := specializedQuotient_surjective P E hR χ
  refine ⟨fun H m => ?_, fun H H' => ?_, fun a => ⟨fun m => ?_, fun H => ?_⟩⟩
  · refine commute_descended π hπ (hd H) (hb m) (LinearMap.ext fun x => ?_)
    exact ((inducedModule R E).compactAction_lieAction_splitPart P
      (k := zeroLeviInclusion P hP m) m.2.1 H x).symm
  · refine commute_descended π hπ (hd H) (hd H') (LinearMap.ext fun x => ?_)
    exact (inducedModule R E).lieAction_splitPart_comm P H H' x
  · refine commute_descended π hπ (specializedEndomorphism_apply P E hR χ a) (hb m)
      (LinearMap.ext fun x => ?_)
    exact ((mem_endomorphismAlgebra_iff E a.val).mp a.property).1 (zeroLeviInclusion P hP m) x
  · refine commute_descended π hπ (specializedEndomorphism_apply P E hR χ a) (hd H)
      (LinearMap.ext fun x => ?_)
    exact ((mem_endomorphismAlgebra_iff E a.val).mp a.property).2 (splitPartComplexInclusion P H) x

section JointQuotients

variable {M L Q : Type*} [Monoid M] [AddCommGroup L] [Module ℝ L]
  [AddCommGroup Q] [Module ℂ Q]

private abbrev jointOperatorAlgebra (B : Representation ℂ M Q)
    (D : L →ₗ[ℝ] Module.End ℂ Q) : Subalgebra ℂ (Module.End ℂ Q) :=
  Algebra.adjoin ℂ (Set.range B ∪ Set.range D)

private theorem jointOperatorAlgebra_le_centralizer (B : Representation ℂ M Q)
    (D : L →ₗ[ℝ] Module.End ℂ Q) (T : Module.End ℂ Q)
    (hB : ∀ m : M, Commute T (B m)) (hD : ∀ H : L, Commute T (D H)) :
    jointOperatorAlgebra B D ≤ Subalgebra.centralizer ℂ {T} := by
  apply Algebra.adjoin_le
  rintro _ (⟨m, rfl⟩ | ⟨H, rfl⟩) <;>
    apply (Subalgebra.mem_centralizer_iff ℂ).mpr <;> rintro _ rfl
  · exact hB m
  · exact hD H

private def asJointLinear (B : Representation ℂ M Q)
    (D : L →ₗ[ℝ] Module.End ℂ Q) (T : Module.End ℂ Q)
    (hB : ∀ m : M, Commute T (B m)) (hD : ∀ H : L, Commute T (D H)) :
    Module.End (jointOperatorAlgebra B D) Q :=
  { T.toAddHom with
    map_smul' := fun a x => DFunLike.congr_fun
      ((Subalgebra.mem_centralizer_iff ℂ).mp
        (jointOperatorAlgebra_le_centralizer B D T hB hD a.property) T (Set.mem_singleton _)) x }

private theorem jointNilpotenceTest [Module.Finite ℂ Q] (B : Representation ℂ M Q)
    (D : L →ₗ[ℝ] Module.End ℂ Q) :
    ∃ s : Finset {S : Submodule (jointOperatorAlgebra B D) Q // IsCoatom S},
      ∀ (T : Module.End ℂ Q) (_ : ∀ m, Commute T (B m)) (_ : ∀ H, Commute T (D H)),
        (∀ S ∈ s, ∀ x, T x ∈ S.val) → IsNilpotent T := by
  let A := jointOperatorAlgebra B D
  let : IsArtinian A Q := isArtinian_of_tower ℂ inferInstance
  let : IsNoetherian A Q := isNoetherian_of_tower ℂ inferInstance
  obtain ⟨s, hs⟩ := finiteSimpleQuotientNilpotence A Q
  refine ⟨s, fun T hB hD hT => ?_⟩
  let f := asJointLinear B D T hB hD
  have hf : IsNilpotent f := hs f fun S hS y ⟨x, hx⟩ => hx ▸ hT S hS x
  let forget : Module.End A Q →+* Module.End ℂ Q :=
    { toFun := LinearMap.restrictScalars ℂ
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact hf.map forget

set_option maxHeartbeats 650000 in
private theorem jointSimpleQuotient [Module.Finite ℂ Q]
    (B : Representation ℂ M Q) (D : L →ₗ[ℝ] Module.End ℂ Q)
    (hDB : ∀ H m, Commute (D H) (B m)) (hDD : ∀ H H', Commute (D H) (D H'))
    (S : Submodule (jointOperatorAlgebra B D) Q) (hS : IsCoatom S) :
    ∃ (B' : Representation ℂ M (Q ⧸ S)) (μ : L →ₗ[ℝ] ℂ),
      (∀ m x, B' m (S.mkQ x) = S.mkQ (B m x)) ∧
      (∀ H x, S.mkQ (D H x) = μ H • S.mkQ x) ∧
      ∀ W : Submodule ℂ (Q ⧸ S), (∀ m x, x ∈ W → B' m x ∈ W) → W = ⊥ ∨ W = ⊤ := by
  let A := jointOperatorAlgebra B D
  let Z := Q ⧸ S
  let mk := S.mkQ.restrictScalars ℂ
  have hmk : Function.Surjective mk := Submodule.mkQ_surjective S
  let : Module.Finite ℂ Z := Module.Finite.of_surjective mk hmk
  let hsimple : IsSimpleModule A Z := isSimpleModule_iff_isCoatom.mpr hS
  let BA : M →* A :=
    { toFun := fun m => ⟨B m, Algebra.subset_adjoin (Or.inl ⟨m, rfl⟩)⟩
      map_one' := Subtype.ext (map_one B)
      map_mul' := fun m m' => Subtype.ext (map_mul B m m') }
  let DA : L →ₗ[ℝ] A :=
    { toFun := fun H => ⟨D H, Algebra.subset_adjoin (Or.inr ⟨H, rfl⟩)⟩
      map_add' := fun H H' => Subtype.ext (map_add D H H')
      map_smul' := fun r H => Subtype.ext (map_smul D r H) }
  let B' : Representation ℂ M Z := (Algebra.lsmul ℂ ℂ Z).toMonoidHom.comp BA
  have hB' (m : M) (x : Q) : B' m (mk x) = mk (B m x) := rfl
  have hcentral (H : L) (a : A) : DA H * a = a * DA H :=
    Subtype.ext ((Subalgebra.mem_centralizer_iff ℂ).mp
      (jointOperatorAlgebra_le_centralizer B D (D H) (hDB H) (hDD H) a.property)
      (D H) (Set.mem_singleton _))
  let DZ : L →ₗ[ℝ] Module.End A Z :=
    { toFun := fun H =>
        { toFun := fun z => DA H • z
          map_add' := smul_add _
          map_smul' := fun a z => by
            rw [RingHom.id_apply, ← mul_smul, ← mul_smul, hcentral] }
      map_add' := fun H H' => LinearMap.ext fun z => by
        change DA (H + H') • z = DA H • z + DA H' • z
        rw [map_add, add_smul]
      map_smul' := fun r H => LinearMap.ext fun z => by
        change DA (r • H) • z = r • (DA H • z)
        rw [map_smul, smul_assoc] }
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (Module.End A Z))
    (Langlands.Renard.schurScalarOfModuleRankCountable A Z hsimple (Module.rank_lt_aleph0 ℂ Z).le)
  let μ : L →ₗ[ℝ] ℂ := (e.symm.toLinearMap.restrictScalars ℝ).comp DZ
  have hμ (H : L) (z : Z) : DA H • z = μ H • z :=
    (DFunLike.congr_fun (e.apply_symm_apply (DZ H)) z).symm
  refine ⟨B', μ, hB', fun H x => hμ H (mk x), ?_⟩
  intro W hW
  have hstable (a : A) (z : Z) (hz : z ∈ W) : a • z ∈ W := by
    rcases a with ⟨a, ha⟩
    revert z
    induction ha using Algebra.adjoin_induction with
    | mem a ha =>
      intro z hz
      rcases ha with ⟨m, rfl⟩ | ⟨H, rfl⟩
      · exact hW m z hz
      · change DA H • z ∈ W
        rw [hμ]
        exact W.smul_mem _ hz
    | algebraMap c =>
      intro z hz
      change algebraMap ℂ A c • z ∈ W
      rw [algebraMap_smul A]
      exact W.smul_mem c hz
    | add a b ha₀ hb₀ ha hb =>
      intro z hz
      change ((⟨a, ha₀⟩ : A) + ⟨b, hb₀⟩) • z ∈ W
      rw [add_smul]
      exact W.add_mem (ha z hz) (hb z hz)
    | mul a b ha₀ hb₀ ha hb =>
      intro z hz
      change ((⟨a, ha₀⟩ : A) * ⟨b, hb₀⟩) • z ∈ W
      rw [mul_smul]
      exact ha _ (hb z hz)
  let W₀ : Submodule A Z :=
    { carrier := W
      zero_mem' := W.zero_mem
      add_mem' := W.add_mem
      smul_mem' := hstable }
  rcases hsimple.eq_bot_or_eq_top W₀ with h | h
  · exact Or.inl (congrArg (Submodule.restrictScalars ℂ) h)
  · exact Or.inr (congrArg (Submodule.restrictScalars ℂ) h)

end JointQuotients

private theorem continuous_of_continuous_coefficients {T V : Type*} [TopologicalSpace T]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {f : T → V}
    (hf : ∀ ℓ : V →ₗ[ℂ] ℂ, Continuous fun t => ℓ (f t)) : Continuous f := by
  let b := Module.finBasis ℂ V
  have h : (fun t => b.equivFunL.symm (fun i => b.coord i (f t))) = f :=
    funext fun t => b.equivFunL.symm_apply_apply (f t)
  rw [← h]
  exact b.equivFunL.symm.continuous.comp (continuous_pi fun i => hf (b.coord i))

set_option maxHeartbeats 650000 in
private theorem principalSeriesMap_of_quotient (P : ParabolicPair R) (hP : P.IsMinimal)
    (F : GKModule.{u, v, w} R) {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
    [FiniteDimensional ℂ Z] [Nontrivial Z]
    (B : Representation ℂ P.zeroLeviSubgroup Z) (μ : P.ComplexDual)
    (π : F.Space →ₗ[ℂ] Z) (hπ : Function.Surjective π)
    (hb : ∀ m x, B m (π x) = π (F.compactAction (zeroLeviInclusion P hP m) x))
    (hirr : ∀ W : Submodule ℂ Z, (∀ m x, x ∈ W → B m x ∈ W) → W = ⊥ ∨ W = ⊤)
    (hn : ∀ Y : R.lieAlgebra, (Y : 𝔸) ∈ P.nilradical →
      ∀ x, π (F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = 0)
    (ha : ∀ H x, π (F.lieAction (splitPartComplexInclusion P H) x) = μ H • π x) :
    ∃ (d : MinimalPrincipalSeriesData.{u, v, w'} P) (Y : d.HarishChandraModule)
      (T : F.Space →ₗ[ℂ] Y.toGKModule.Space),
      F.IsIntertwiner Y.toGKModule T ∧ LinearMap.ker T ≤ LinearMap.ker π := by
  have : CompactSpace P.zeroLeviSubgroup := P.compactSpace_zeroLeviSubgroup hP
  have hinc : Continuous (zeroLeviInclusion P hP) :=
    continuous_subtype_val.subtype_mk _
  have hBc (z : Z) (ℓ : Z →ₗ[ℂ] ℂ) : Continuous fun m => ℓ (B m z) := by
    obtain ⟨x, rfl⟩ := hπ z
    simp only [hb]
    exact (F.compatible.2.1 x (ℓ.comp π)).comp hinc
  obtain ⟨σ, e, hfd, hunit, hσ⟩ :=
    exists_unitary_hilbertRepresentation_of_compact.{v, _, w'} B hBc
  have hσirr : σ.IsIrreducible := by
    refine ⟨e.symm.surjective.nontrivial, fun W _ hW => ?_⟩
    let W₀ := W.comap e.toLinearMap
    have hW₀ (m : P.zeroLeviSubgroup) (x : Z) (hx : x ∈ W₀) : B m x ∈ W₀ := by
      change e (B m x) ∈ W
      rw [← hσ]
      exact hW m (e x) hx
    rcases hirr W₀ hW₀ with h | h
    · left
      apply Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
      rw [Submodule.comap_bot, LinearMap.ker_eq_bot.mpr e.injective]
      exact h
    · right
      apply Submodule.comap_injective_of_surjective (f := e.toLinearMap) e.surjective
      rw [Submodule.comap_top]
      exact h
  let ν : P.ComplexDual := μ - ParabolicPair.ComplexDual.ofReal P P.rho
  let d : MinimalPrincipalSeriesData.{u, v, w'} P := ⟨σ, ν, hσirr, hunit, hfd⟩
  let Y : d.HarishChandraModule :=
    ⟨harishChandraKAction R _, harishChandraLieAction R _, isHarishChandraModuleOf_harishChandra R _⟩
  let S : F.Space →ₗ[ℂ] σ.Space := e.toLinearMap.comp π
  have h1 (Z₀ : R.lieAlgebra) (hZ₀ : (Z₀ : 𝔸) ∈ P.nilradical) (x : F.Space) :
      S (F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z₀) x) = 0 := by
    change e (π (F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z₀) x)) = 0
    rw [hn Z₀ hZ₀, map_zero]
  have h2 (m : P.zeroLeviSubgroup) (hm : (m : G) ∈ R.maximalCompact) (x : F.Space) :
      S (F.compactAction ⟨m, hm⟩ x) = d.inducing.action m (S x) := by
    change e (π (F.compactAction (zeroLeviInclusion P hP m) x)) = σ.action m (e (π x))
    rw [hσ, hb]
  have h3 (H : P.splitPart) (x : F.Space) :
      S (F.lieAction (splitPartComplexInclusion P H) x) =
        (d.exponent H + (P.rho H : ℂ)) • S x := by
    have hν : d.exponent H + (P.rho H : ℂ) = μ H := by
      change ((show P.splitPart →ₗ[ℝ] ℂ from μ) - Complex.ofRealCLM.toLinearMap ∘ₗ P.rho) H +
        (P.rho H : ℂ) = μ H
      rw [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Complex.ofRealCLM_apply, sub_add_cancel]
      rfl
    change e (π (F.lieAction (splitPartComplexInclusion P H) x)) =
      (d.exponent H + (P.rho H : ℂ)) • e (π x)
    rw [hν, ha, map_smul]
  obtain ⟨T, hT, hTae⟩ := minimalPrincipalSeriesFrobenius 𝔸 G R P hP d F S h1 h2 h3 Y
  refine ⟨d, Y, T, hT, fun x hx => ?_⟩
  have hTx : T x = 0 := LinearMap.mem_ker.mp hx
  have hae := hTae x
  rw [hTx] at hae
  have h0 : (((0 : Y.toGKModule.Space).1.1 : Lp d.inducing.Space 2 R.maximalCompactHaar) :
      R.maximalCompact → d.inducing.Space) =ᵐ[R.maximalCompactHaar] 0 :=
    Lp.coeFn_zero _ _ _
  have hf : (fun k : R.maximalCompact => S (F.compactAction k⁻¹ x)) =ᵐ[R.maximalCompactHaar]
      fun _ => 0 := hae.symm.trans h0
  have hcont : Continuous fun k : R.maximalCompact => S (F.compactAction k⁻¹ x) :=
    continuous_of_continuous_coefficients fun ℓ =>
      (F.compatible.2.1 x (ℓ.comp S)).comp continuous_inv
  have hSx := congrFun ((hcont.ae_eq_iff_eq R.maximalCompactHaar continuous_const).mp hf) 1
  simp only [inv_one, map_one, Module.End.one_apply] at hSx
  exact LinearMap.mem_ker.mpr (e.injective (hSx.trans e.map_zero.symm))

set_option maxHeartbeats 650000 in
private theorem principalSeriesMap_of_jointQuotient (P : ParabolicPair R)
    (hP : P.IsMinimal) (F : GKModule.{u, v, w} R)
    {Q : Type*} [AddCommGroup Q] [Module ℂ Q] [Module.Finite ℂ Q]
    (B : Representation ℂ P.zeroLeviSubgroup Q) (D : P.splitPart →ₗ[ℝ] Module.End ℂ Q)
    (π : F.Space →ₗ[ℂ] Q) (hπ : Function.Surjective π)
    (hb : ∀ m x, B m (π x) = π (F.compactAction (zeroLeviInclusion P hP m) x))
    (hd : ∀ H x, D H (π x) = π (F.lieAction (splitPartComplexInclusion P H) x))
    (hDB : ∀ H m, Commute (D H) (B m)) (hDD : ∀ H H', Commute (D H) (D H'))
    (hn : ∀ Y : R.lieAlgebra, (Y : 𝔸) ∈ P.nilradical →
      ∀ x, π (F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Y) x) = 0)
    (S : Submodule (jointOperatorAlgebra B D) Q) (hS : IsCoatom S) :
    ∃ (d : MinimalPrincipalSeriesData.{u, v, w'} P) (Y : d.HarishChandraModule)
      (T : F.Space →ₗ[ℂ] Y.toGKModule.Space),
      F.IsIntertwiner Y.toGKModule T ∧ ∀ x, T x = 0 → π x ∈ S := by
  let Z := Q ⧸ S
  let mk : Q →ₗ[ℂ] Z := S.mkQ.restrictScalars ℂ
  let π₀ : F.Space →ₗ[ℂ] Z := mk.comp π
  have hmk : Function.Surjective mk := Submodule.mkQ_surjective S
  have hπ₀ : Function.Surjective π₀ := hmk.comp hπ
  let : Module.Finite ℂ Z := Module.Finite.of_surjective mk hmk
  let : Nontrivial Z := Submodule.Quotient.nontrivial_iff.mpr hS.ne_top
  obtain ⟨B', μ, hB', hμ, hi⟩ := jointSimpleQuotient B D hDB hDD S hS
  have hb₀ (m : P.zeroLeviSubgroup) (x : F.Space) :
      B' m (π₀ x) = π₀ (F.compactAction (zeroLeviInclusion P hP m) x) := by
    have h := hB' m (π x)
    rw [hb m x] at h
    exact h
  have hn₀ (Z : R.lieAlgebra) (hZ : (Z : 𝔸) ∈ P.nilradical) (x : F.Space) :
      π₀ (F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x) = 0 := by
    change mk (π (F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x)) = 0
    rw [hn Z hZ, map_zero]
  have ha₀ (H : P.splitPart) (x : F.Space) :
      π₀ (F.lieAction (splitPartComplexInclusion P H) x) = μ H • π₀ x := by
    have h := hμ H (π x)
    rw [hd H x] at h
    exact h
  obtain ⟨d, Y, T, hT, hker⟩ :=
    principalSeriesMap_of_quotient P hP F B' μ π₀ hπ₀ hb₀ hi hn₀ ha₀
  refine ⟨d, Y, T, hT, fun x hx => ?_⟩
  exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.mem_ker.mp (hker (LinearMap.mem_ker.mpr hx)))

private def stableImage {F : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
    (T : F.Space →ₗ[ℂ] Y.Space) (hT : F.IsIntertwiner Y T)
    (N : GKStableSubspaces F.compactAction F.lieAction) :
    GKStableSubspaces Y.compactAction Y.lieAction :=
  ⟨N.val.map T, by
    constructor
    · rintro k _ ⟨x, hx, rfl⟩
      rw [← hT.1]
      exact Submodule.mem_map_of_mem (N.property.1 k x hx)
    · rintro Z _ ⟨x, hx, rfl⟩
      rw [← hT.2]
      exact Submodule.mem_map_of_mem (N.property.2 Z x hx)⟩

private def kernelIntersection {I : Type*} {F : GKModule.{u, v, w} R}
    (Y : I → GKModule.{u, v, w'} R) (T : ∀ i, F.Space →ₗ[ℂ] (Y i).Space)
    (hT : ∀ i, F.IsIntertwiner (Y i) (T i)) (s : Finset I) :
    GKStableSubspaces F.compactAction F.lieAction :=
  ⟨s.inf (fun i => LinearMap.ker (T i)), by
    constructor
    · intro k x hx
      simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
      intro i hi
      rw [(hT i).1, hx i hi, map_zero]
    · intro Z x hx
      simp only [Finset.inf_eq_iInf, Submodule.mem_iInf, LinearMap.mem_ker] at hx ⊢
      intro i hi
      rw [(hT i).2, hx i hi, map_zero]⟩

private theorem exists_subquotient_of_finite_intersection {I : Type*}
    {F : GKModule.{u, v, w} R} {X : GKModule.{u, v, w'} R} (hX : X.IsIrreducible)
    (p : F.Space →ₗ[ℂ] X.Space) (hp : F.IsIntertwiner X p) (hp₀ : p ≠ 0)
    (Y : I → GKModule.{u, v, w''} R) (T : ∀ i, F.Space →ₗ[ℂ] (Y i).Space)
    (hT : ∀ i, F.IsIntertwiner (Y i) (T i)) (s : Finset I)
    (hN : (kernelIntersection Y T hT s).val ≤ LinearMap.ker p) :
    ∃ (i : I) (W : GKModule.{u, v, w''} R) (j : W.Space →ₗ[ℂ] (Y i).Space)
      (q : W.Space →ₗ[ℂ] X.Space),
      W.IsIntertwiner (Y i) j ∧ Function.Injective j ∧ W.IsIntertwiner X q ∧
        Function.Surjective q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (hp₀ (LinearMap.ker_eq_top.mp (top_le_iff.mp
      (by simpa only [kernelIntersection, Finset.inf_empty] using hN)))).elim
  | insert i s hi ih =>
    let N := kernelIntersection Y T hT s
    let J := stableImage p hp N
    rcases hX.2 J.val J.property.1 J.property.2 with hbot | htop
    · apply ih
      intro x hx
      have himg : p x ∈ J.val := Submodule.mem_map_of_mem (f := p) hx
      rw [hbot, Submodule.mem_bot] at himg
      exact LinearMap.mem_ker.mpr himg
    · let F₀ := F.ofStable N
      let p₀ : F₀.Space →ₗ[ℂ] X.Space := p.comp N.val.subtype
      have hp₀surj : Function.Surjective p₀ := by
        intro y
        have hy : y ∈ J.val := htop ▸ Submodule.mem_top
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨⟨x, hx⟩, hxy⟩
      have hp₀int : F₀.IsIntertwiner X p₀ :=
        ⟨fun k x => hp.1 k (show N.val from x).val, fun Z x => hp.2 Z (show N.val from x).val⟩
      let L := stableImage (T i) (hT i) N
      let W := (Y i).ofStable L
      let j : W.Space →ₗ[ℂ] (Y i).Space := L.val.subtype
      let T₀ : F₀.Space →ₗ[ℂ] W.Space :=
        ((T i).comp N.val.subtype).codRestrict L.val
          (fun x => Submodule.mem_map_of_mem (f := T i) x.property)
      have hT₀surj : Function.Surjective T₀ := by
        rintro ⟨y, hy⟩
        obtain ⟨x, hx, hxy⟩ := hy
        exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
      have hT₀int : F₀.IsIntertwiner W T₀ :=
        ⟨fun k x => Subtype.ext ((hT i).1 k (show N.val from x).val),
          fun Z x => Subtype.ext ((hT i).2 Z (show N.val from x).val)⟩
      have hker : LinearMap.ker T₀ ≤ LinearMap.ker p₀ := by
        intro x hx
        apply hN
        change x.val ∈ (insert i s).inf (fun j => LinearMap.ker (T j))
        rw [Finset.inf_insert]
        have hTx : T₀ x = 0 := LinearMap.mem_ker.mp hx
        have hval : T i x.val = 0 :=
          congrArg (fun y : W.Space => (show L.val from y).val) hTx
        exact ⟨LinearMap.mem_ker.mpr hval, x.property⟩
      let q := T₀.liftOfSurjective hT₀surj ⟨p₀, hker⟩
      have hq (x : F₀.Space) : q (T₀ x) = p₀ x :=
        LinearMap.equivOfSurjective_apply hT₀surj hker
      refine ⟨i, W, j, q, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, Subtype.val_injective, ⟨?_, ?_⟩, ?_⟩
      · intro k y
        obtain ⟨x, rfl⟩ := hT₀surj y
        rw [← hT₀int.1, hq, hp₀int.1, hq]
      · intro Z y
        obtain ⟨x, rfl⟩ := hT₀surj y
        rw [← hT₀int.2, hq, hp₀int.2, hq]
      · intro y
        obtain ⟨x, rfl⟩ := hp₀surj y
        exact ⟨T₀ x, hq x⟩

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 160000 in
/-- Every irreducible algebraic `(𝔤, K)`-module for an inner-type group is a
subquotient of a minimal principal series. -/
theorem algebraicSubquotientTheorem : AlgebraicSubquotientTheoremStatement.{u, v, w, w'} := by
  classical
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR P hP X hX
  have hProjective := compactEnvelopingInductionProjective.{u, v, w, max u w, w} R
  obtain ⟨E, hEf, p, hp, hpsurj⟩ := hProjective.2 X hX
  let : Module.Finite ℂ E.Space := hEf
  let F := inducedModule R E
  have hpF : F.IsIntertwiner X p := hp
  have hpne : p ≠ 0 := by
    intro hp₀
    let : Nontrivial X.Space := hX.1
    obtain ⟨x, hx⟩ := exists_ne (0 : X.Space)
    obtain ⟨y, rfl⟩ := hpsurj x
    exact hx (DFunLike.congr_fun hp₀ y)
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_rank_le hR X hX
    (rank_le_aleph0_of_compactInduction E X p hpsurj)
  let Q := SpecializedCoinvariants P E hR χ
  let : Module.Finite ℂ Q := specializedCoinvariants_finite P hP E hR χ
  obtain ⟨B, D, hb, hd⟩ := exists_specialized_actions P hP E hR χ
  obtain ⟨hDB, hDD, hc⟩ := specializedActions_commute P hP E hR χ B D hb hd
  obtain ⟨s, htest⟩ := jointNilpotenceTest B D
  let I := {S : Submodule (jointOperatorAlgebra B D) Q // IsCoatom S}
  let π : F.Space →ₗ[ℂ] Q := specializedQuotient P E hR χ
  have hπ : Function.Surjective π := specializedQuotient_surjective P E hR χ
  have hn₀ (Z : R.lieAlgebra) (hZ : (Z : 𝔸) ∈ P.nilradical) (x : F.Space) :
      π (F.lieAction ((1 : ℂ) ⊗ₜ[ℝ] Z) x) = 0 :=
    specializedQuotient_eq_zero P E hR χ
      (Submodule.subset_span ⟨⟨_, P.one_tmul_mem_complexNilradical hZ⟩, x, rfl⟩)
  have hmaps (i : I) :
      ∃ (d : MinimalPrincipalSeriesData.{u, v, w'} P) (Y : d.HarishChandraModule)
        (T : F.Space →ₗ[ℂ] Y.toGKModule.Space),
        F.IsIntertwiner Y.toGKModule T ∧ ∀ x, T x = 0 → specializedQuotient P E hR χ x ∈ i.val :=
    principalSeriesMap_of_jointQuotient P hP F B D π hπ hb hd hDB hDD hn₀ i.val i.property
  choose d Y T hT hker using hmaps
  let Z (i : I) := (Y i).toGKModule
  let N := kernelIntersection Z T hT s
  have hN : N.val ≤ LinearMap.ker p := by
    by_contra hn
    let J := stableImage p hpF N
    have hJ : J.val = ⊤ := by
      rcases hX.2 J.val J.property.1 J.property.2 with hbot | htop
      · exfalso
        apply hn
        intro x hx
        have himg : p x ∈ J.val := Submodule.mem_map_of_mem (f := p) hx
        rw [hbot, Submodule.mem_bot] at himg
        change p x = 0
        exact himg
      · exact htop
    let F₀ := F.ofStable N
    let q : F₀.Space →ₗ[ℂ] X.Space := p.comp N.val.subtype
    have hq : F₀.IsIntertwiner X q :=
      ⟨fun k x => hpF.1 k (show N.val from x).val, fun Z x => hpF.2 Z (show N.val from x).val⟩
    have hqsurj : Function.Surjective q := by
      intro y
      have hy : y ∈ J.val := hJ ▸ Submodule.mem_top
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨⟨x, hx⟩, hxy⟩
    obtain ⟨g, hg, hpg⟩ := hProjective.1 E F₀ X q hq hqsurj p hp
    let a₀ : Module.End ℂ (Space E) := N.val.subtype.comp g
    let a : endomorphismAlgebra E := ⟨a₀, (mem_endomorphismAlgebra_iff E a₀).mpr
      ⟨fun k x => congrArg Subtype.val (hg.1 k x), fun Z x => congrArg Subtype.val (hg.2 Z x)⟩⟩
    have ha : p.comp a.val = p := hpg
    have hnil : IsNilpotent (specializedEndomorphism P E hR χ a) := by
      apply htest _ (hc a).1 (hc a).2
      intro i hi y
      obtain ⟨x, rfl⟩ := specializedQuotient_surjective P E hR χ y
      rw [specializedEndomorphism_apply]
      have hNx : a.val x ∈ N.val := (g x).property
      have hle : N.val ≤ LinearMap.ker (T i) := Finset.inf_le hi
      exact hker i _ (LinearMap.mem_ker.mp (hle hNx))
    exact hpne (compactInduction_intertwiner_eq_zero_of_specialization hR P hP E X p hp χ hχ a ha hnil)
  obtain ⟨i, W, j, q, hj, hjinj, hq, hqsurj⟩ :=
    exists_subquotient_of_finite_intersection hX p hpF hpne Z T hT s hN
  exact ⟨d i, Y i, W, j, q, hj, hjinj, hq, hqsurj⟩

end Langlands.RealReductive
