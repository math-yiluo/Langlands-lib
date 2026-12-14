import Langlands.Representation.Archimedean.CoverIwasawa
import Langlands.Representation.CompactMaschke
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.GlobalCharacterProof
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.IrreducibleTraceClassStatement
import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.SubquotientTheoremProof
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Trace class for irreducible admissible Hilbert representations -/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace Langlands.RealReductive

open Langlands.Archimedean
open scoped Matrix

universe u v w w'

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem finrank_intertwiners_le_dim_source
    {H : Type v} [Group H] [TopologicalSpace H] (σ : HilbertRepresentation.{v,w} H)
    (hirr : σ.IsIrreducible) {M : Subgroup H} (hM : M = ⊤)
    (d : ℕ) (τ : M →* Matrix (Fin d) (Fin d) ℂ) :
    FiniteDimensional ℂ (intertwiners σ.action M d τ) ∧
      Module.finrank ℂ (intertwiners σ.action M d τ) ≤ d := by
  have : Nontrivial σ.Space := hirr.1
  obtain ⟨y, hy⟩ := exists_ne (0 : σ.Space)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_ne_zero ℂ hy
  let T := intertwiners σ.action M d τ
  let F : T →ₗ[ℂ] Module.Dual ℂ (Fin d → ℂ) :=
    (LinearMap.llcomp ℂ (Fin d → ℂ) σ.Space ℂ ℓ).comp T.subtype
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun f hf => by
    let W := LinearMap.range f.val
    have hW (g : H) (z : σ.Space) (hz : z ∈ W) : σ.action g z ∈ W := by
      obtain ⟨x, rfl⟩ := hz
      let m : M := ⟨g, by simp [hM]⟩
      exact ⟨τ m *ᵥ x, f.property m x⟩
    rcases hirr.2 W W.closed_of_finiteDimensional hW with hbot | htop
    · exact Subtype.ext (LinearMap.range_eq_bot.mp hbot)
    · obtain ⟨x, hx⟩ : y ∈ W := htop ▸ Submodule.mem_top
      exact False.elim (hℓ (hx ▸ LinearMap.congr_fun hf x))
  refine ⟨FiniteDimensional.of_injective F hF, ?_⟩
  simpa using LinearMap.finrank_le_finrank_of_injective hF

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

private theorem finrank_intertwiners_le_of_subquotient
    (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G)
    (ι : HilbertRepresentation.{v,w'} G)
    (hadm : Langlands.Archimedean.IsAdmissible π.action R.maximalCompact)
    {ρV : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
    {dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
    {ρI : Representation ℂ R.maximalCompact (harishChandraSpace R ι.toFrechet)}
    {dI : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R ι.toFrechet)}
    (hV : IsHarishChandraModuleOf R π.toFrechet ρV dV)
    (hI : IsHarishChandraModuleOf R ι.toFrechet ρI dI)
    {W : Submodule ℂ (harishChandraSpace R ι.toFrechet)} (hW : IsGKSubmodule ρI dI W)
    (q : W →ₗ[ℂ] harishChandraSpace R π.toFrechet) (hq : IsGKSubquotientMap ρV dV hW q)
    (d : ℕ) (τ : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ)
    [FiniteDimensional ℂ (intertwiners ι.action R.maximalCompact d τ)] :
    Module.finrank ℂ (intertwiners π.action R.maximalCompact d τ) ≤
      Module.finrank ℂ (intertwiners ι.action R.maximalCompact d τ) := by
  let V := harishChandraSpace R π.toFrechet
  let I := harishChandraSpace R ι.toFrechet
  let ρW := Subrepresentation.toRepresentation (⟨W, hW.1⟩ : Subrepresentation ρI)
  let incl := W.subtype.intertwiningMap_of_isIntertwiningMap ρW ρI fun _ _ => rfl
  let A : Submodule ℂ ((Fin d → ℂ) →ₗ[ℂ] W) := gkIntertwiners ρW d τ
  let : AddCommGroup A := Submodule.addCommGroup (R := ℂ) (M := (Fin d → ℂ) →ₗ[ℂ] W) A
  let : Module ℂ A := Submodule.module (R := ℂ) (M := (Fin d → ℂ) →ₗ[ℂ] W) A
  let B := intertwiners π.action R.maximalCompact d τ
  let C := intertwiners ι.action R.maximalCompact d τ
  let j₀ : W →ₗ[ℂ] ι.Space := I.subtype.comp W.subtype
  let j : A →ₗ[ℂ] C :=
    LinearMap.codRestrict C ((LinearMap.llcomp ℂ _ _ _ j₀).comp A.subtype) fun f k x => by
      change j₀ (f.val (τ k *ᵥ x)) = ι.action (k : G) (j₀ (f.val x))
      rw [f.property k x]
      exact hI.1 k (f.val x)
  have hj : Function.Injective j := by
    intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Subtype.ext (congrArg (fun z : C => z.val x) h))
  let p₀ : W →ₗ[ℂ] π.Space := V.subtype.comp q
  let p : A →ₗ[ℂ] B :=
    LinearMap.codRestrict B ((LinearMap.llcomp ℂ _ _ _ p₀).comp A.subtype) fun f k x => by
      change p₀ (f.val (τ k *ᵥ x)) = π.action (k : G) (p₀ (f.val x))
      rw [f.property k x]
      change (q (ρW k (f.val x))).val = π.action (k : G) (q (f.val x)).val
      rw [show q (ρW k (f.val x)) = ρV k (q (f.val x)) from hq.2.1 k (f.val x)]
      exact hV.1 k (q (f.val x))
  have hp : Function.Surjective p := by
    intro f
    let ρ₀ := π.toFrechet.linearRepresentation.comp R.maximalCompact.subtype
    let F : Subrepresentation ρ₀ :=
      ⟨LinearMap.range f.val, fun k _ ⟨x, hx⟩ => ⟨τ k *ᵥ x, (f.property k x).trans
        (congrArg (π.action (k : G)) hx)⟩⟩
    have : FiniteDimensional ℂ F.toSubmodule :=
      LinearMap.finiteDimensional_range f.val
    have hadmF : IsAdmissibleLC π.toFrechet.action R.maximalCompact := hadm
    let ψ : (Fin d → ℂ) →ₗ[ℂ] V := f.val.codRestrict V fun x => by
      change f.val x ∈ harishChandraSpace R π.toFrechet
      rw [harishChandraSpace_eq_kFiniteVectors R π.toFrechet hadmF]
      exact FiniteVectors.isFiniteVector_of_mem ρ₀ F ⟨x, rfl⟩
    have hψ (k : R.maximalCompact) (x : Fin d → ℂ) :
        ψ (τ k *ᵥ x) = ρV k (ψ x) :=
      Subtype.ext ((f.property k x).trans (hV.1 k (ψ x)).symm)
    have hfin (x : W) : FiniteVectors.IsFiniteVector ρW x :=
      (FiniteVectors.isFiniteVector_map_iff incl W.injective_subtype x).mp (hI.2.2.1 x)
    have hweak (ℓ : W →ₗ[ℂ] ℂ) (x : W) : Continuous fun k => ℓ (ρW k x) := by
      obtain ⟨ℓ', hℓ'⟩ := LinearMap.exists_extend ℓ
      rw [← hℓ']
      exact hI.2.2.2.1 x ℓ'
    obtain ⟨f', hf', hqf'⟩ := Langlands.CompactMaschke.exists_lift_intertwiner ρW ρV
      (fun x => ⟨FiniteVectors.orbitSpan ρW x, hfin x, FiniteVectors.self_mem_orbitSpan ρW x,
        fun k _ hy => (FiniteVectors.orbitSubrepresentation ρW x).apply_mem_toSubmodule k hy⟩)
      hweak q hq.2.1 τ ψ hψ (fun x => hq.1 (ψ x))
    refine ⟨⟨f', hf'⟩, Subtype.ext (LinearMap.ext fun x => ?_)⟩
    exact congrArg Subtype.val (LinearMap.congr_fun hqf' x)
  let : FiniteDimensional ℂ A := FiniteDimensional.of_injective j hj
  exact (LinearMap.finrank_le_finrank_of_surjective hp).trans
    (LinearMap.finrank_le_finrank_of_injective hj)

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem minimalInduction_hasKTypeMultiplicityBound
    (hP : IsMinimalParabolicPair P) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
    (hσ : σ.IsIrreducible) (ν : P.ComplexDual) :
    HasKTypeMultiplicityBound R (P.normalizedInduction σ ν) 1 := by
  have hM : P.zeroLevi.maximalCompact = ⊤ := by
    apply eq_top_iff.mpr
    intro m _
    rw [P.zeroLevi_maximalCompact]
    exact P.zeroLeviSubgroup_le_maximalCompact_of_minimal hP m.2
  apply P.hasKTypeMultiplicityBound_normalizedInduction σ ν
  intro d τ _ _
  obtain ⟨hfd, hbound⟩ := finrank_intertwiners_le_dim_source σ hσ hM d τ
  refine ⟨hfd, ?_⟩
  rw [one_mul]
  exact_mod_cast hbound

theorem irreducibleTraceClass :
    IrreducibleTraceClassStatement.{u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R π hR hirr hadm
  obtain ⟨P, σ, ν, hP, hσ, _, ρV, dV, ρI, dI, hV, hI, W, hW, q, hq⟩ :=
    subquotientTheorem 𝔸 G R π hR hirr hadm
  have hb := minimalInduction_hasKTypeMultiplicityBound P hP σ hσ ν
  have hC : HasKTypeMultiplicityBound R π 1 := by
    intro d τ hτ hτirr
    obtain ⟨hfd, hbound⟩ := hb d τ hτ hτirr
    have hle := finrank_intertwiners_le_of_subquotient R π (P.normalizedInduction σ ν)
      hadm hV hI hW q hq d τ
    exact ⟨hadm d τ hτ, (by exact_mod_cast hle : (_ : ℝ) ≤ _).trans hbound⟩
  have := R.locallyCompactSpace
  have := R.locallyCompactSpace_zeroGroup
  refine ⟨hC, ?_, ?_⟩
  · intro μG _
    let : MeasurableSpace R.zeroGroup := borel R.zeroGroup
    have : BorelSpace R.zeroGroup := ⟨rfl⟩
    exact (globalCharacter 𝔸 G R hR π 1 hadm hC μG Measure.haar).1
  · intro _ _ μ₀ _ χ hχ f
    exact ⟨_, ((globalCharacter 𝔸 G R hR π 1 hadm hC Measure.haar μ₀).2 χ f).2 hχ⟩

end Langlands.RealReductive
