import Langlands.Representation.RealReductive.JacquetModuleExactnessStatement
import Langlands.Representation.RealReductive.ComplexNilradicalNilpotent
import Langlands.Algebra.NilpotentArtinReesProof

/-! # Proof of the exactness of the contravariant Jacquet module

`jacquetModuleExactness` proves `JacquetModuleExactnessStatement` by Wallach's argument
(1988, Theorem 4.1.5, printed p. 111): the Artin–Rees property of `𝔫_ℂ U(𝔫_ℂ)` gives `p`
with `𝔫^{p+j} Y ∩ f(X) ⊆ f(𝔫^j X)`, and a linear form on `X` vanishing on `𝔫^j X` then
extends to a form on `Y` vanishing on `𝔫^{p+j} Y`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.UniversalEnveloping

universe u v w w'

section LieModules

variable {k : Type*} [Field k] {L : Type*} [LieRing L] [LieAlgebra k L]
  {M : Type*} [AddCommGroup M] [Module k M] [LieRingModule L M] [LieModule k L M]
  {M' : Type*} [AddCommGroup M'] [Module k M'] [LieRingModule L M'] [LieModule k L M']

omit [LieModule k L M] in
/-- The terms of the lower central series are monotone in the Lie submodule. -/
theorem lcs_mono {N N' : LieSubmodule k L M} (h : N ≤ N') : ∀ j : ℕ, N.lcs j ≤ N'.lcs j
  | 0 => by simpa only [LieSubmodule.lcs_zero] using h
  | j + 1 => by
    rw [LieSubmodule.lcs_succ, LieSubmodule.lcs_succ]
    exact LieSubmodule.mono_lie_right ⊤ (lcs_mono h j)

omit [LieModule k L M] [LieModule k L M'] in
/-- The lower central series of the image `f(M)` of a morphism of Lie modules lies in the
image of the lower central series of `M`. -/
theorem lcs_map_top_le (f : M →ₗ⁅k, L⁆ M') : ∀ j : ℕ,
    ((⊤ : LieSubmodule k L M).map f).lcs j ≤ ((⊤ : LieSubmodule k L M).lcs j).map f
  | 0 => by rw [LieSubmodule.lcs_zero, LieSubmodule.lcs_zero]
  | j + 1 => by
    rw [LieSubmodule.lcs_succ, LieSubmodule.lie_le_iff]
    intro x _ m hm
    obtain ⟨m₀, hm₀, rfl⟩ := (LieSubmodule.mem_map m).mp (lcs_map_top_le f j hm)
    rw [← LieModuleHom.map_lie]
    refine (LieSubmodule.mem_map _).mpr ⟨⁅x, m₀⁆, ?_, rfl⟩
    rw [LieSubmodule.lcs_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) hm₀

omit [LieModule k L M] in
/-- **Extension of linear forms by Artin–Rees.** Let `L` be a finite-dimensional nilpotent Lie
algebra, `f : M → M'` an injective morphism of `L`-modules, and `M'` the Lie span of a finite
set. A linear form `l` on `M` vanishing on `𝔫^j M` is `μ ∘ f` for a linear form `μ` on `M'`
vanishing on `𝔫^{p+j} M'`, for some `p`. -/
theorem exists_dual_extension [FiniteDimensional k L] [LieRing.IsNilpotent L]
    (hfg : ∃ S : Finset M', LieSubmodule.lieSpan k L (S : Set M') = ⊤)
    (f : M →ₗ⁅k, L⁆ M') (hf : Function.Injective f) (l : Module.Dual k M) (j : ℕ)
    (hl : ∀ m ∈ (⊤ : LieSubmodule k L M).lcs j, l m = 0) :
    ∃ p : ℕ, ∃ μ : Module.Dual k M',
      (∀ m ∈ (⊤ : LieSubmodule k L M').lcs (p + j), μ m = 0) ∧
        μ ∘ₗ (f : M →ₗ[k] M') = l := by
  obtain ⟨p, hp⟩ := nilpotentArtinRees k L M' hfg ((⊤ : LieSubmodule k L M).map f)
  let A : Submodule k M' := ((⊤ : LieSubmodule k L M').lcs (p + j)).toSubmodule
  let g : M →ₗ[k] M' ⧸ A := A.mkQ ∘ₗ (f : M →ₗ[k] M')
  let K : Submodule k M := LinearMap.ker g
  have hK : K ≤ LinearMap.ker l := by
    intro x hx
    have hfx : f x ∈ A := (Submodule.Quotient.mk_eq_zero A).mp hx
    have h1 : f x ∈ (⊤ : LieSubmodule k L M').lcs (p + j) ⊓ (⊤ : LieSubmodule k L M).map f :=
      (LieSubmodule.mem_inf _ _ _).mpr
        ⟨hfx, (LieSubmodule.mem_map _).mpr ⟨x, LieSubmodule.mem_top x, rfl⟩⟩
    rw [hp j] at h1
    have h2 := lcs_map_top_le f j (lcs_mono inf_le_right j h1)
    obtain ⟨x₀, hx₀, hfx₀⟩ := (LieSubmodule.mem_map _).mp h2
    rw [LinearMap.mem_ker, ← hf hfx₀]
    exact hl x₀ hx₀
  let gbar : (M ⧸ K) →ₗ[k] M' ⧸ A := K.liftQ g le_rfl
  obtain ⟨h, hh⟩ := LinearMap.exists_leftInverse_of_injective gbar
    (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl)
  let lbar : (M ⧸ K) →ₗ[k] k := K.liftQ l hK
  refine ⟨p, lbar ∘ₗ h ∘ₗ A.mkQ, fun m hm => ?_, LinearMap.ext fun x => ?_⟩
  · simp only [LinearMap.comp_apply]
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero A).mpr hm, map_zero, map_zero]
  · have h3 : h (g x) = K.mkQ x := by
      have h4 := LinearMap.congr_fun hh (K.mkQ x)
      rwa [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.liftQ_apply,
        LinearMap.id_apply] at h4
    have h5 : (lbar ∘ₗ h ∘ₗ A.mkQ) (f x) = lbar (h (g x)) := rfl
    rw [LinearMap.comp_apply, LieModuleHom.coe_toLinearMap, h5, h3, Submodule.mkQ_apply,
      Submodule.liftQ_apply]

end LieModules

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace GKModule

/-- The action of `𝔫_ℂ` on a `(𝔤_ℂ, K)`-module, restricted from that of `𝔤_ℂ`. -/
@[reducible]
def nilradicalLieRingModule (P : ParabolicPair R) (Z : GKModule.{u, v, w} R) :
    LieRingModule P.complexNilradical Z.Space :=
  LieRingModule.compLieHom Z.Space (Z.lieAction.comp P.complexNilradical.incl)

attribute [local instance] nilradicalLieRingModule

theorem nilradicalLieModule (P : ParabolicPair R) (Z : GKModule.{u, v, w} R) :
    LieModule ℂ P.complexNilradical Z.Space :=
  LieModule.compLieHom Z.Space (Z.lieAction.comp P.complexNilradical.incl)

attribute [local instance] nilradicalLieModule

theorem nilradical_bracket (P : ParabolicPair R) (Z : GKModule.{u, v, w} R)
    (y : P.complexNilradical) (z : Z.Space) : ⁅y, z⁆ = Z.lieAction y z :=
  rfl

/-- The subspaces `𝔫^k Z` are the terms of the lower central series of `Z` as an
`𝔫_ℂ`-module. -/
theorem nilradicalPower_eq_lcs (P : ParabolicPair R) (Z : GKModule.{u, v, w} R) :
    ∀ k : ℕ, Z.nilradicalPower P k =
      ((⊤ : LieSubmodule ℂ P.complexNilradical Z.Space).lcs k).toSubmodule
  | 0 => by rw [nilradicalPower_zero, LieSubmodule.lcs_zero, LieSubmodule.top_toSubmodule]
  | k + 1 => by
    rw [nilradicalPower_succ, nilradicalPower_eq_lcs P Z k, LieSubmodule.lcs_succ,
      LieSubmodule.lieIdeal_oper_eq_linear_span']
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      exact ⟨⟨y, hy⟩, LieSubmodule.mem_top _, z, hz, rfl⟩
    · rintro ⟨y, -, z, hz, rfl⟩
      exact ⟨y, y.2, z, hz, rfl⟩

/-- Finite generation over `U(𝔫_ℂ)` is finite generation as an `𝔫_ℂ`-module: the module is
the Lie span of a finite set. -/
theorem exists_lieSpan_eq_top (P : ParabolicPair R) (Z : GKModule.{u, v, w} R)
    (hZ : Z.IsNilradicalFinitelyGenerated P) :
    ∃ S : Finset Z.Space,
      LieSubmodule.lieSpan ℂ P.complexNilradical (S : Set Z.Space) = ⊤ := by
  let _inst : Module (UniversalEnvelopingAlgebra ℂ P.complexNilradical) Z.Space :=
    Module.compHom Z.Space
      (UniversalEnvelopingAlgebra.lift ℂ (Z.lieAction.comp P.complexNilradical.incl)).toRingHom
  have hfin : Module.Finite (UniversalEnvelopingAlgebra ℂ P.complexNilradical) Z.Space := hZ
  obtain ⟨S, hS⟩ := hfin.fg_top
  have hEnd : LieModule.toEnd ℂ P.complexNilradical Z.Space =
      Z.lieAction.comp P.complexNilradical.incl := by
    ext y w
    rfl
  have key : ∀ z ∈ Submodule.span (UniversalEnvelopingAlgebra ℂ P.complexNilradical)
      (S : Set Z.Space), z ∈ LieSubmodule.lieSpan ℂ P.complexNilradical (S : Set Z.Space) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem s hs => exact LieSubmodule.subset_lieSpan hs
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul a b _ hb =>
      have h := lift_toEnd_mem (LieSubmodule.lieSpan ℂ P.complexNilradical (S : Set Z.Space)) a hb
      rw [hEnd] at h
      exact h
  exact ⟨S, eq_top_iff.mpr fun z _ => key z (hS ▸ Submodule.mem_top)⟩

/-- An intertwiner of `(𝔤_ℂ, K)`-modules is a morphism of `𝔫_ℂ`-modules. -/
def nilradicalLieModuleHom (P : ParabolicPair R) {X : GKModule.{u, v, w} R}
    {Y : GKModule.{u, v, w'} R} (f : X.Space →ₗ[ℂ] Y.Space) (hf : X.IsIntertwiner Y f) :
    X.Space →ₗ⁅ℂ, P.complexNilradical⁆ Y.Space :=
  { f with map_lie' := fun {y z} => hf.2 y z }

end GKModule

attribute [local instance] GKModule.nilradicalLieRingModule GKModule.nilradicalLieModule

/-- **Exactness of the contravariant Jacquet module** (Wallach 1988, Theorem 4.1.5 (2)). -/
theorem jacquetModuleExactness : JacquetModuleExactnessStatement.{u, v, w, w'} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P X Y hY f hf hinj l hl
  have : LieRing.IsNilpotent P.complexNilradical := P.isNilpotent_complexNilradical
  have : FiniteDimensional ℂ P.complexNilradical := by
    show FiniteDimensional ℂ P.complexNilradical.toSubmodule
    infer_instance
  -- `l` vanishes on some `𝔫^j X`.
  have hmono (Z : GKModule.{u, v, w} R) : Monotone fun k : ℕ =>
      (Z.nilradicalPower P k).dualAnnihilator := by
    intro k k' hkk'
    apply Submodule.dualAnnihilator_anti
    rw [GKModule.nilradicalPower_eq_lcs, GKModule.nilradicalPower_eq_lcs]
    exact fun x hx => LieModule.antitone_lowerCentralSeries ℂ P.complexNilradical Z.Space hkk' hx
  obtain ⟨j, hj⟩ := (Submodule.mem_iSup_of_directed _ (hmono X).directed_le).mp hl
  have hlj : ∀ m ∈ (⊤ : LieSubmodule ℂ P.complexNilradical X.Space).lcs j, l m = 0 := by
    intro m hm
    have hm' : m ∈ X.nilradicalPower P j := by
      rw [GKModule.nilradicalPower_eq_lcs]
      exact hm
    exact (Submodule.mem_dualAnnihilator _).mp hj m hm'
  obtain ⟨p, μ, hμ, hμl⟩ := exists_dual_extension (GKModule.exists_lieSpan_eq_top P Y hY)
    (GKModule.nilradicalLieModuleHom P f hf) hinj l j hlj
  refine ⟨μ, Submodule.mem_iSup_of_mem (p + j) ?_, hμl⟩
  rw [Submodule.mem_dualAnnihilator]
  intro m hm
  rw [GKModule.nilradicalPower_eq_lcs] at hm
  exact hμ m hm

end Langlands.RealReductive
