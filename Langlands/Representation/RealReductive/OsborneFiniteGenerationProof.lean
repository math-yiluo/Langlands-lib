import Langlands.Representation.RealReductive.OsborneFiniteGenerationStatement
import Langlands.Representation.RealReductive.CentralCharacterAdmissibilityProof
import Langlands.Representation.RealReductive.AdmissibleCenterFinite
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.MinimalIwasawaCurve
import Langlands.Representation.RealReductive.ParabolicIwasawa
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Algebra.EnvelopingModuleSymbolQuotient
import Langlands.Algebra.RankOneMatrixPositiveCoinvariants

/-! # Osborne's finite generation over the nilradical of a minimal parabolic -/

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping Langlands.Representation
  Langlands.Archimedean
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

local notation "𝔘" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "𝕊" => SymmetricAlgebra ℂ R.complexLieAlgebra
local notation "ιS" => SymmetricAlgebra.ι ℂ R.complexLieAlgebra

namespace ParabolicPair

/-- The split part `𝔞` as a real subspace of `𝔤`. -/
def splitPartInclusion (P : ParabolicPair R) : P.splitPart →ₗ[ℝ] R.lieAlgebra where
  toFun x := ⟨x, P.splitPart_le x.prop⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Iwasawa projection to `𝔞`, real vectors.** Let `a` be the basis of `𝔞` dual to a basis
`h` for the trace form. For `X ∈ 𝔤`, the vector `X - ∑ᵢ ⟨hᵢ, X⟩ aᵢ` lies in `𝔨_ℂ + 𝔫_ℂ`. -/
theorem tmul_sub_sum_mem (P : ParabolicPair R) (hP : P.IsMinimal) {r : ℕ}
    (h a : Module.Basis (Fin r) ℝ P.splitPart)
    (ha : ∀ (x : P.splitPart) i, a.repr x i = involutionTraceForm R.dagger x (h i))
    (X : R.lieAlgebra) :
    (1 : ℂ) ⊗ₜ[ℝ] X - ∑ i, R.complexTraceFunctional (P.splitPartInclusion (h i))
        ((1 : ℂ) ⊗ₜ[ℝ] X) • ((1 : ℂ) ⊗ₜ[ℝ] P.splitPartInclusion (a i)) ∈
      R.kAlgebra.toSubmodule ⊔ P.complexNilradical.toSubmodule := by
  obtain ⟨Zk, hZk, A, hA, Nn, hNn, hX⟩ := P.exists_eq_add_add hP X
  rw [R.compactLieAlgebra_eq_map_realKAlgebra] at hZk
  obtain ⟨Zk', hZk', rfl⟩ := hZk
  have hNl : Nn ∈ R.lieAlgebra.toSubmodule := by
    have he : Nn = (X : 𝔸) - Zk' - A := by rw [hX]; simp only [Submodule.subtype_apply]; abel
    rw [he]
    exact sub_mem (sub_mem X.prop Zk'.prop) (P.splitPart_le hA)
  have hcoef : ∀ i, R.complexTraceFunctional (P.splitPartInclusion (h i)) ((1 : ℂ) ⊗ₜ[ℝ] X) =
      ((a.repr ⟨A, hA⟩ i : ℝ) : ℂ) := by
    intro i
    rw [R.complexTraceFunctional_tmul, one_mul, ha]
    congr 1
    change involutionTraceForm R.dagger (h i) X = involutionTraceForm R.dagger A (h i)
    rw [hX, map_add, map_add]
    have h1 : involutionTraceForm R.dagger (h i) (R.lieAlgebra.toSubmodule.subtype Zk') = 0 := by
      have := R.lieTraceForm_eq_zero_of_mem (Z := P.splitPartInclusion (h i)) hZk'
        (P.dagger_eq _ (h i).prop)
      rw [involutionTraceForm_comm]
      exact this
    have h3 : involutionTraceForm R.dagger (h i) Nn = 0 := by
      rw [involutionTraceForm_comm]
      exact P.involutionTraceForm_nilradical_leviLie hNn (P.splitPart_le_leviLie (h i).prop)
    rw [h1, h3, zero_add, add_zero, involutionTraceForm_comm]
  have hsm : ∀ (c : ℝ) (y : R.lieAlgebra),
      (c : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] y) = (1 : ℂ) ⊗ₜ[ℝ] (c • y) := fun c y => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
      Complex.real_smul, mul_one]
  have hsum : ∑ i, a.repr ⟨A, hA⟩ i • P.splitPartInclusion (a i) =
      P.splitPartInclusion ⟨A, hA⟩ := by
    simp only [← map_smul, ← map_sum, a.sum_repr]
  have hXe : X - P.splitPartInclusion ⟨A, hA⟩ = Zk' + ⟨Nn, hNl⟩ := by
    ext
    change (X : 𝔸) - A = (Zk' : 𝔸) + Nn
    rw [hX]
    simp only [Submodule.subtype_apply]
    abel
  simp only [hcoef, hsm]
  rw [← TensorProduct.tmul_sum, hsum, ← TensorProduct.tmul_sub, hXe, TensorProduct.tmul_add]
  refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · exact Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) hZk'
  · exact Submodule.tmul_mem_baseChange_of_mem (1 : ℂ) (show (⟨Nn, hNl⟩ : R.lieAlgebra) ∈
      P.nilradical.comap R.lieAlgebra.incl.toLinearMap from hNn)

/-- **Iwasawa projection to `𝔞`.** For `x ∈ 𝔤_ℂ`, the vector `x - ∑ᵢ ⟨hᵢ, x⟩ aᵢ` lies in
`𝔨_ℂ + 𝔫_ℂ`. -/
theorem sub_sum_mem (P : ParabolicPair R) (hP : P.IsMinimal) {r : ℕ}
    (h a : Module.Basis (Fin r) ℝ P.splitPart)
    (ha : ∀ (x : P.splitPart) i, a.repr x i = involutionTraceForm R.dagger x (h i))
    (x : R.complexLieAlgebra) :
    x - ∑ i, R.complexTraceFunctional (P.splitPartInclusion (h i)) x •
        ((1 : ℂ) ⊗ₜ[ℝ] P.splitPartInclusion (a i)) ∈
      R.kAlgebra.toSubmodule ⊔ P.complexNilradical.toSubmodule := by
  induction x using TensorProduct.inductionOn with
  | tmul c X =>
    have he : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [he]
    simp only [map_smul, smul_eq_mul, mul_smul, ← Finset.smul_sum, ← smul_sub]
    exact Submodule.smul_mem _ c (P.tmul_sub_sum_mem hP h a ha X)
  | add x y hx hy =>
    simp only [map_add, add_smul, Finset.sum_add_distrib]
    rw [add_sub_add_comm]
    exact add_mem hx hy

end ParabolicPair

private theorem symbolTracePower_eq_zero_of_center_stable
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (W : Submodule ℂ V)
    (hW : ∀ z ∈ R.envelopingCenter, ∀ w ∈ W,
      UniversalEnvelopingAlgebra.lift ℂ π z w ∈ W)
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (hY : InfinitesimalBound.IsAdapted Y s) (m : ℕ) :
    moduleSymmetricAction (L := R.complexLieAlgebra)
      (UniversalEnvelopingAlgebra.lift ℂ π) W
      (RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1)) = 0 := by
  have hz := RealReductiveGroup.tracePowerElement_mem_envelopingCenter hY (m + 1)
  refine moduleSymmetricAction_trace_pow_eq_zero_of_mem _ W
    (RealReductiveGroup.generatorTraceMatrix (Y : Fin N → R.lieAlgebra) s)
    (Nat.le_add_left 1 m) fun n v hv => ?_
  rw [← RealReductiveGroup.envelopingTraceMatrix_eq_map]
  exact central_mem_moduleFiltration _ W
    (fun a => (Subalgebra.mem_center_iff.mp hz a).symm) (hW _ hz) n hv

namespace GKModule

/-- When the generating subspace is stable under the centre `Z(𝔤_ℂ)`, the symbols `tr(Ω̂ᵐ)`,
`m ≥ 1`, act by zero on the associated graded. -/
theorem moduleSymmetricAction_symbolTracePower_eq_zero_of_stable (X : GKModule.{u, v, w} R)
    (W : Subrepresentation X.compactAction)
    (hW : ∀ z ∈ R.envelopingCenter, ∀ w ∈ W.toSubmodule,
      UniversalEnvelopingAlgebra.lift ℂ X.lieAction z w ∈ W.toSubmodule)
    {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra} {s : Fin N → ℝ}
    (hY : InfinitesimalBound.IsAdapted Y s) (m : ℕ) :
    moduleSymmetricAction (L := R.complexLieAlgebra)
      (UniversalEnvelopingAlgebra.lift ℂ X.lieAction) W.toSubmodule
      (RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1)) = 0 :=
  symbolTracePower_eq_zero_of_center_stable X.lieAction W.toSubmodule hW hY m

/-- In inner type, an admissible finitely generated `(𝔤_ℂ, K)`-module is generated over
`U(𝔤_ℂ)` by a finite-dimensional subspace stable under `K` and under `Z(𝔤_ℂ)`. -/
theorem exists_center_stable_generates (hR : R.IsInnerType) (X : GKModule.{u, v, w} R)
    (hadm : X.IsAdmissible) (hX : X.IsFinitelyGenerated) :
    ∃ W : Subrepresentation X.compactAction, FiniteDimensional ℂ W.toSubmodule ∧
      (∀ z ∈ R.envelopingCenter, ∀ w ∈ W.toSubmodule,
        UniversalEnvelopingAlgebra.lift ℂ X.lieAction z w ∈ W.toSubmodule) ∧
      (letI : Module 𝔘 X.Space :=
        Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
       Submodule.span 𝔘 (W.toSubmodule : Set X.Space) = ⊤) := by
  obtain ⟨W₀, hW₀, hgen⟩ := X.exists_subrepresentation_generates hX
  let ρ := UniversalEnvelopingAlgebra.lift ℂ X.lieAction
  let S : Submodule ℂ X.Space := Submodule.span ℂ
    {v | ∃ z ∈ R.envelopingCenter, ∃ w ∈ W₀.toSubmodule, v = ρ z w}
  have hZ : ∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter,
      R.envelopingAdjoint (k : G) z = z :=
    fun k z hz => innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z hz
  have hW₀S : W₀.toSubmodule ≤ S := fun w hw =>
    Submodule.subset_span ⟨1, Subalgebra.one_mem _, w, hw, by rw [map_one, Module.End.one_apply]⟩
  refine ⟨{ toSubmodule := S, apply_mem_toSubmodule := fun k v hv => ?_ }, ?_, ?_, ?_⟩
  · induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨z, hz, w, hw, rfl⟩ := hv
      refine Submodule.subset_span ⟨z, hz, X.compactAction k w, W₀.apply_mem_toSubmodule k hw, ?_⟩
      rw [rep_lift_eq R X.compatible k z w, hZ k z hz]
    | zero => rw [map_zero]; exact zero_mem _
    | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'
    | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv
  · let b := Module.finBasis ℂ W₀.toSubmodule
    have hfin : ∀ j, FiniteDimensional ℂ (Submodule.span ℂ
        (Set.range fun z : R.envelopingCenter => ρ (z : 𝔘) (b j))) :=
      fun j => isEnvelopingCenterFinite_of_admissible R X.compatible hadm hZ (b j)
    have hle : S ≤ ⨆ j, Submodule.span ℂ
        (Set.range fun z : R.envelopingCenter => ρ (z : 𝔘) (b j)) := by
      rw [Submodule.span_le]
      rintro _ ⟨z, hz, w, hw, rfl⟩
      have hw' : w = ∑ j, b.repr ⟨w, hw⟩ j • (b j : X.Space) := by
        have := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
        rw [Submodule.coe_sum] at this
        simpa only [Submodule.coe_smul] using this.symm
      rw [SetLike.mem_coe, hw', map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _
        (Submodule.mem_iSup_of_mem j (Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩))
    exact Submodule.finiteDimensional_of_le hle
  · intro z hz v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨z', hz', w, hw, rfl⟩ := hv
      exact Submodule.subset_span ⟨z * z', mul_mem hz hz', w, hw, by
        rw [map_mul, Module.End.mul_apply]⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add v v' _ _ hv hv' => rw [map_add]; exact add_mem hv hv'
    | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ c hv
  · let : Module 𝔘 X.Space :=
      Module.compHom X.Space (UniversalEnvelopingAlgebra.lift ℂ X.lieAction).toRingHom
    rw [eq_top_iff, ← hgen]
    exact Submodule.span_mono hW₀S

end GKModule

namespace ParabolicPair

/-- The subspace `𝔫_ℂ V` of a Lie algebra module for a parabolic pair. -/
noncomputable def nilradicalActionSpan (P : ParabolicPair R)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) : Submodule ℂ V :=
  lieActionSpan (π.comp P.complexNilradical.incl)

set_option maxHeartbeats 600000 in
/-- The degree filtration from finite-dimensional stable vectors is eventually generated
from each preceding piece by the minimal nilradical. -/
theorem exists_moduleFiltration_succ_le_of_stable_submodule (P : ParabolicPair R) (hP : P.IsMinimal)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (W : Submodule ℂ V)
    [FiniteDimensional ℂ W]
    (hZW : ∀ z ∈ R.envelopingCenter, ∀ w ∈ W,
      UniversalEnvelopingAlgebra.lift ℂ π z w ∈ W)
    (hKW : ∀ x ∈ R.kAlgebra, ∀ w ∈ W, π x w ∈ W) :
    let F := moduleFiltration R.complexLieAlgebra (UniversalEnvelopingAlgebra.lift ℂ π) W
    ∃ d, ∀ m, d ≤ m → F (m + 1) ≤ F m ⊔
      Submodule.span ℂ {v | ∃ y ∈ P.complexNilradical, ∃ u ∈ F m, v = π y u} := by
  classical
  obtain ⟨N, Y, s, hY⟩ := InfinitesimalBound.IsAdapted.exists (R := R)
  let ρ := UniversalEnvelopingAlgebra.lift ℂ π
  let Vgr := FilteredModule.Graded (moduleFiltration R.complexLieAlgebra ρ W)
  let : AddCommGroup Vgr := inferInstanceAs
    (AddCommGroup (FilteredModule.Graded (moduleFiltration R.complexLieAlgebra ρ W)))
  let : Module ℂ Vgr := inferInstanceAs
    (Module ℂ (FilteredModule.Graded (moduleFiltration R.complexLieAlgebra ρ W)))
  let Φ := moduleSymmetricAction (L := R.complexLieAlgebra) ρ W
  let 𝔫 := P.complexNilradical.toSubmodule
  have hker (x : R.complexLieAlgebra) (hx : x ∈ R.kAlgebra) : Φ (ιS x) = 0 := by
    refine moduleSymmetricAction_ι_eq_zero_of_stable ρ W fun w hw => ?_
    rw [UniversalEnvelopingAlgebra.lift_ι_apply]
    exact hKW x hx w hw
  have hz : ∀ m, Φ (RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1)) =
      0 := symbolTracePower_eq_zero_of_center_stable π W hZW hY
  let : Module 𝕊 Vgr := Module.compHom _ Φ.toRingHom
  have : IsScalarTower ℂ 𝕊 Vgr := ⟨fun c a g => by
    change Φ (c • a) g = c • Φ a g
    rw [map_smul]
    rfl⟩
  have : Module.Finite 𝕊 Vgr := finite_moduleSymmetricModule (L := R.complexLieAlgebra) ρ W
  let NS : Submodule 𝕊 Vgr :=
    { carrier := {g : Vgr | g ∈ symbolSpan ρ W 𝔫}
      add_mem' := fun hg hg' => (symbolSpan ρ W 𝔫).add_mem hg hg'
      zero_mem' := (symbolSpan ρ W 𝔫).zero_mem
      smul_mem' := fun b _ hg => moduleSymmetricAction_mem_symbolSpan ρ W 𝔫 b hg }
  let Q := Vgr ⧸ NS
  have : Algebra.FiniteType ℂ 𝕊 := Algebra.FiniteType.equiv inferInstance
    (SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℂ R.complexLieAlgebra)).symm
  have hQ0 : ∀ b : 𝕊, (∀ g : Vgr, Φ b g ∈ symbolSpan ρ W 𝔫) →
      Algebra.lsmul ℂ ℂ Q b = 0 := by
    intro b hb
    refine LinearMap.ext fun q => ?_
    induction q using Submodule.Quotient.induction_on with
    | H g =>
      change b • Submodule.Quotient.mk (p := NS) g = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hb g
  have hQk : ∀ u ∈ R.kAlgebra, Algebra.lsmul ℂ ℂ Q (ιS u) = 0 := fun u hu =>
    hQ0 _ fun g => by rw [hker u hu, LinearMap.zero_apply]; exact zero_mem _
  have hQn : ∀ u ∈ 𝔫, Algebra.lsmul ℂ ℂ Q (ιS u) = 0 := fun u hu =>
    hQ0 _ fun g => Submodule.subset_span ⟨u, hu, g, rfl⟩
  have hzQ : ∀ m, Algebra.lsmul ℂ ℂ Q
      (RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1)) = 0 :=
    fun m => hQ0 _ fun g => by rw [hz m, LinearMap.zero_apply]; exact zero_mem _
  -- the basis of `𝔞` dual to `h` for the trace form
  let r := Module.finrank ℝ P.splitPart
  let h : Module.Basis (Fin r) ℝ P.splitPart := Module.finBasis ℝ P.splitPart
  let B := (involutionTraceForm R.dagger).restrict P.splitPart
  have hB : B.Nondegenerate := by
    refine LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft fun x hx => ?_
    by_contra hne
    have hpos := involutionTraceForm_self_pos R.dagger_isPositive (x := (x : 𝔸))
      fun h0 => hne (Subtype.ext h0)
    have h0 : involutionTraceForm R.dagger x x = 0 := hx x
    linarith
  let a := B.dualBasis hB h
  have ha : ∀ (x : P.splitPart) i, a.repr x i = involutionTraceForm R.dagger x (h i) :=
    fun x i => B.dualBasis_repr_apply hB h x i
  let σ : MvPolynomial (Fin r) ℂ →ₐ[ℂ] 𝕊 :=
    MvPolynomial.aeval fun i => ιS ((1 : ℂ) ⊗ₜ[ℝ] P.splitPartInclusion (a i))
  have hι : ∀ x, Algebra.lsmul ℂ ℂ Q
      (σ (R.symbolRestrict (fun i => P.splitPartInclusion (h i)) (ιS x))) =
      Algebra.lsmul ℂ ℂ Q (ιS x) := by
    intro x
    obtain ⟨u₁, hu₁, u₂, hu₂, hu⟩ := Submodule.mem_sup.mp (P.sub_sum_mem hP h a ha x)
    have hx : x = ∑ i, R.complexTraceFunctional (P.splitPartInclusion (h i)) x •
        ((1 : ℂ) ⊗ₜ[ℝ] P.splitPartInclusion (a i)) + u₁ + u₂ := by
      rw [add_assoc, hu, add_sub_cancel]
    conv_rhs => rw [hx]
    simp only [RealReductiveGroup.symbolRestrict, SymmetricAlgebra.lift_ι_apply,
      LinearMap.sum_apply, LinearMap.smulRight_apply, map_add, map_sum, map_smul,
      MvPolynomial.aeval_X, σ, hQk u₁ hu₁, hQn u₂ hu₂, add_zero]
  have heq : ∀ f : 𝕊, Algebra.lsmul ℂ ℂ Q
      (σ (R.symbolRestrict (fun i => P.splitPartInclusion (h i)) f)) =
      Algebra.lsmul ℂ ℂ Q f := by
    intro f
    induction f using SymmetricAlgebra.induction with
    | algebraMap c => rw [AlgHom.commutes, AlgHom.commutes]
    | ι x => exact hι x
    | mul f g hf hg => rw [map_mul, map_mul, map_mul, hf, hg, map_mul]
    | add f g hf hg => rw [map_add, map_add, map_add, hf, hg, map_add]
  have hint : ∀ f : 𝕊, IsIntegral ℂ (Algebra.lsmul ℂ ℂ Q f) := fun f => by
    obtain ⟨n, c, hrel⟩ := RealReductiveGroup.exists_restrictedRelation P hY h f
    refine isIntegral_of_monicRelation (Algebra.lsmul ℂ ℂ Q)
      (fun m => RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1)) hzQ
      f n c ?_
    have hrel' : R.symbolRestrict (fun i => P.splitPartInclusion (h i))
        (f ^ n + ∑ i, MvPolynomial.aeval
          (fun m => RealReductiveGroup.symbolTracePower (Y : Fin N → R.lieAlgebra) s (m + 1))
          (c i) * f ^ (i : ℕ)) = 0 := hrel
    rw [← heq, hrel', map_zero, map_zero]
  have : FiniteDimensional ℂ Q := finiteDimensional_of_isIntegral_lsmul hint
  simpa only [ρ, 𝔫, UniversalEnvelopingAlgebra.lift_ι_apply, LieSubalgebra.mem_toSubmodule] using
    exists_moduleFiltration_succ_le ρ W 𝔫 (NS.mkQ.restrictScalars ℂ)
      (fun g hg => (Submodule.Quotient.mk_eq_zero NS).mp hg)

/-- A finite-dimensional generating subspace stable under `𝔨_ℂ` and `Z(𝔤_ℂ)` gives finite
generation over `U(𝔫_ℂ)` for a minimal parabolic pair. -/
theorem finite_nilradicalEnveloping_of_stable_generators (P : ParabolicPair R) (hP : P.IsMinimal)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (W : Submodule ℂ V)
    [FiniteDimensional ℂ W]
    (hZW : ∀ z ∈ R.envelopingCenter, ∀ w ∈ W,
      UniversalEnvelopingAlgebra.lift ℂ π z w ∈ W)
    (hKW : ∀ x ∈ R.kAlgebra, ∀ w ∈ W, π x w ∈ W)
    (hgen : letI : Module 𝔘 V := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ π).toRingHom
      Submodule.span 𝔘 (W : Set V) = ⊤) :
    letI : Module (UniversalEnvelopingAlgebra ℂ P.complexNilradical) V :=
      Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ (π.comp P.complexNilradical.incl)).toRingHom
    Module.Finite (UniversalEnvelopingAlgebra ℂ P.complexNilradical) V := by
  obtain ⟨d, hd⟩ := P.exists_moduleFiltration_succ_le_of_stable_submodule hP π W hZW hKW
  refine finite_of_moduleFiltration_succ_le W π P.complexNilradical (d := d) hgen ?_
  simpa only [UniversalEnvelopingAlgebra.lift_ι_apply, LieSubalgebra.mem_toSubmodule] using hd

/-- The minimal nilradical coinvariant space of a Lie algebra module with stable
finite-dimensional generators is finite-dimensional. -/
theorem finiteDimensional_nilradicalCoinvariants_of_stable_generators
    (P : ParabolicPair R) (hP : P.IsMinimal)
    {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (W : Submodule ℂ V)
    [FiniteDimensional ℂ W]
    (hZW : ∀ z ∈ R.envelopingCenter, ∀ w ∈ W,
      UniversalEnvelopingAlgebra.lift ℂ π z w ∈ W)
    (hKW : ∀ x ∈ R.kAlgebra, ∀ w ∈ W, π x w ∈ W)
    (hgen : letI : Module 𝔘 V := Module.compHom V (UniversalEnvelopingAlgebra.lift ℂ π).toRingHom
      Submodule.span 𝔘 (W : Set V) = ⊤) :
    FiniteDimensional ℂ (V ⧸ P.nilradicalActionSpan π) :=
  finite_lieCoinvariants (π.comp P.complexNilradical.incl)
    (P.finite_nilradicalEnveloping_of_stable_generators hP π W hZW hKW hgen)

end ParabolicPair

namespace GKModule

/-- **Osborne's finite generation** for an admissible finitely generated `(𝔤_ℂ, K)`-module of a
group of inner type and a minimal parabolic pair. -/
theorem isNilradicalFinitelyGenerated (hR : R.IsInnerType) (P : ParabolicPair R)
    (hP : P.IsMinimal) (X : GKModule.{u, v, w} R) (hadm : X.IsAdmissible)
    (hX : X.IsFinitelyGenerated) : X.IsNilradicalFinitelyGenerated P := by
  obtain ⟨W, hW, hZW, hgen⟩ := X.exists_center_stable_generates hR hadm hX
  let : FiniteDimensional ℂ W.toSubmodule := hW
  exact P.finite_nilradicalEnveloping_of_stable_generators hP X.lieAction W.toSubmodule hZW
    (fun _ hx _ hw => X.lieAction_mem_of_mem_kAlgebra W hx hw) hgen

end GKModule

/-- **Osborne's finite generation** (Wallach 1988, Corollary 3.7.2, printed p. 96), in inner
type. -/
theorem osborneFiniteGeneration : OsborneFiniteGenerationStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR P hP X hadm hX
  exact X.isNilradicalFinitelyGenerated hR P hP hadm hX

end Langlands.RealReductive
