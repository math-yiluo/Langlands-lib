import Langlands.Covering.KazhdanPatterson.EqualBlockCuspidalJacquet
import Langlands.Covering.KazhdanPatterson.KPBalancedTwistGrowth

/-! # The Weyl action on the balanced determinant family -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Shahidi Aubert.General CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} (hr : 0 < r)
  (σ : CentralTwoCocycle (GeneralLinear (r + r) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => (twoBlocks r r hr hr)
local notation "L" => (leviPreimage B σ)
local notation "χ" s:max => (coveredLeviBlockRealPowerCharacter B σ (kpBalancedExponents hr s))
local notation "W" => (kpEqualBlockWeylConjugate σ D hn hr)

set_option linter.style.haveILetI false in
/-- The nontrivial Weyl element takes the balanced exponent pair at `s` to the
pair at `-s`. -/
theorem kpBalancedCharacter_weyl (s : ℝ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ x : L, (χ s) (conjugationEquiv (kpSignedBlockWeyl σ hn hr)
      (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr)) x) = (χ (-s)) x := by
  letI := D.topology
  letI := D.isTopologicalGroup
  intro x
  let e := conjugationEquiv (kpSignedBlockWeyl σ hn hr)
    (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr))
  let α := kpSignedBlockConjugation σ hn hr
  have he : α (e x) = x := by
    apply Subtype.ext
    change kpSignedBlockWeyl σ hn hr *
      ((kpSignedBlockWeyl σ hn hr)⁻¹ * x.val * kpSignedBlockWeyl σ hn hr) *
      (kpSignedBlockWeyl σ hn hr)⁻¹ = x.val
    group
  have h₀ : coveredLeviBlockProjection B σ (e x) 0 = coveredLeviBlockProjection B σ x 1 := by
    rw [← kpSignedBlockConjugation_blockProjection_one σ hn hr (e x), he]
  have h₁ : coveredLeviBlockProjection B σ (e x) 1 = coveredLeviBlockProjection B σ x 0 := by
    rw [← kpSignedBlockConjugation_blockProjection_zero σ hn hr (e x), he]
  change (χ s) (e x) = (χ (-s)) x
  apply Units.ext
  rw [coe_coveredLeviBlockRealPowerCharacter, coe_coveredLeviBlockRealPowerCharacter,
    Fin.prod_univ_two, Fin.prod_univ_two]
  change ((LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (coveredLeviBlockProjection B σ (e x) 0) : F) ^ (-s / 2) *
      LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (coveredLeviBlockProjection B σ (e x) 1) : F) ^ (s / 2) : ℝ) : ℂ) =
    ((LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (coveredLeviBlockProjection B σ x 0) : F) ^ (-(-s) / 2) *
      LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (coveredLeviBlockProjection B σ x 1) : F) ^ (-s / 2) : ℝ) : ℂ)
  rw [h₀, h₁, neg_neg]
  exact congrArg (fun t : ℝ => (t : ℂ)) (mul_comm _ _)

/-- Conjugation transports a character twist to the twist by the transported character. -/
private theorem conjugation_twist_representation {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) {M : Subgroup G} (hM : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ M)
    (χ₁ χ₂ : M →* ℂˣ) (h : χ₁.comp (conjugationEquiv g hM).toMulEquiv.toMonoidHom = χ₂)
    (h₁ : IsOpen (χ₁.ker : Set M)) (h₂ : IsOpen (χ₂.ker : Set M))
    (A : SmoothRep.{0, u, u} ℂ M) :
    ((conjugationFunctor g hM).obj (A.twist χ₁ h₁)).representation =
      (((conjugationFunctor g hM).obj A).twist χ₂ h₂).representation := by
  subst h
  rfl

/-- The conjugate of a twist is the transported twist of any object isomorphic to the
conjugate. -/
private def conjugationTwistIso {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (g : G) {M : Subgroup G} (hM : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ M)
    (χ₁ χ₂ : M →* ℂˣ) (h : χ₁.comp (conjugationEquiv g hM).toMulEquiv.toMonoidHom = χ₂)
    (h₁ : IsOpen (χ₁.ker : Set M)) (h₂ : IsOpen (χ₂.ker : Set M))
    {A A' : SmoothRep.{0, u, u} ℂ M} (e₀ : (conjugationFunctor g hM).obj A ≅ A') :
    (conjugationFunctor g hM).obj (A.twist χ₁ h₁) ≅ A'.twist χ₂ h₂ :=
  (SmoothRep.mkIso (equivOfRepresentationEq
      (conjugation_twist_representation g hM χ₁ χ₂ h h₁ h₂ A)) :
    (conjugationFunctor g hM).obj (A.twist χ₁ h₁) ≅ ((conjugationFunctor g hM).obj A).twist χ₂ h₂).trans
  ((SmoothRep.twistFunctor χ₂ h₂).mapIso e₀)

set_option linter.style.haveILetI false in
/-- The balanced character at `s` composed with Weyl conjugation is the character at `-s`. -/
theorem kpBalancedCharacter_comp_weyl (s : ℝ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    (χ s).comp (conjugationEquiv (kpSignedBlockWeyl σ hn hr)
        (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr))).toMulEquiv.toMonoidHom =
      χ (-s) := by
  exact MonoidHom.ext (kpBalancedCharacter_weyl hr σ D hn s)

set_option linter.style.haveILetI false in
private theorem kpBalancedTwist_obj_eq :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) (s : ℝ),
      ((coveredLeviBlockRealPowerTwist B σ D ε (kpBalancedExponents hr s)).obj A).obj =
        A.obj.twist (χ s) (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D (kpBalancedExponents hr s)) := by
  intro ε A s
  rfl

set_option linter.style.haveILetI false in
private theorem kpEqualBlockWeylConjugate_obj_eq :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ X : SmoothRep.{0, u, u} ℂ L,
      (W).obj X = (conjugationFunctor (kpSignedBlockWeyl σ hn hr)
        (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr))).obj X := by
  intro X
  rfl

/-- The opposite balanced twists are Weyl conjugate if the untwisted datum
is isomorphic to its Weyl conjugate. -/
def kpBalancedWeylIso :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (A : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B),
      ((W).obj A.obj ≅ A.obj) → ∀ s : ℝ,
      (W).obj (((coveredLeviBlockRealPowerTwist B σ D ε (kpBalancedExponents hr s)).obj A).obj) ≅
        ((coveredLeviBlockRealPowerTwist B σ D ε (kpBalancedExponents hr (-s))).obj A).obj :=
  letI := D.topology
  letI := D.isTopologicalGroup
  fun ε A e₀ s =>
    eqToIso (kpEqualBlockWeylConjugate_obj_eq hr σ D hn _) ≪≫
      (conjugationFunctor (kpSignedBlockWeyl σ hn hr)
        (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr))).mapIso
        (eqToIso (kpBalancedTwist_obj_eq hr σ D ε A s)) ≪≫
      conjugationTwistIso (kpSignedBlockWeyl σ hn hr)
        (Subgroup.mem_normalizer_iff''.mp (kpSignedBlockWeyl_mem_normalizer σ hn hr)) (χ s) (χ (-s))
        (kpBalancedCharacter_comp_weyl hr σ D hn s)
        (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D (kpBalancedExponents hr s))
        (isOpen_ker_coveredLeviBlockRealPowerCharacter B σ D (kpBalancedExponents hr (-s)))
        (eqToIso (kpEqualBlockWeylConjugate_obj_eq hr σ D hn A.obj).symm ≪≫ e₀) ≪≫
      eqToIso (kpBalancedTwist_obj_eq hr σ D ε A (-s)).symm

end Langlands.KazhdanPatterson
