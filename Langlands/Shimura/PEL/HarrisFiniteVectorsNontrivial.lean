import Langlands.Shimura.PEL.HarrisArchimedeanCentralizerCompact
import Langlands.Representation.Unitary.CompactGroupFiniteType

/-! # Nonzero `K_∞`-finite vectors

A Hilbert realization of the Harris similitude group that is unitary on the slice `|ν| = 1`
and has a central character has a nonzero `K_∞`-finite vector: the compact group
`K_∞ ∩ {|ν| = 1}` has a nonzero finite-dimensional invariant subspace, and every element of
`K_∞` is a central scalar times an element of `K_∞ ∩ {|ν| = 1}`. -/

noncomputable section

open Algebra NumberField

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "K∞" => D.archimedeanCentralizer C

/-- The centre of `G(ℝ)` lies in `K_∞`. -/
theorem mem_archimedeanCentralizer_of_mem_center (z : G) (hz : z ∈ Subgroup.center G) :
    z ∈ K∞ := by
  rw [D.archimedeanCentralizer_eq_centralizer C]
  exact Subgroup.center_le_centralizer _ hz

/-- The normalization of an element of `K_∞` to the slice `|ν| = 1` stays in `K_∞`. -/
theorem normalized_mem_archimedeanCentralizer (g : G) (hg : g ∈ K∞) :
    ((normalized σ g : normOne σ) : G) ∈ K∞ := by
  change (scalarPoint σ (scale σ g))⁻¹ * g ∈ K∞
  exact (K∞).mul_mem ((K∞).inv_mem
    (mem_archimedeanCentralizer_of_mem_center D C _ (scalarCentral σ (scale σ g)).2)) hg

namespace RealRepresentation

/-- **Nonzero `K_∞`-finite vectors.** A representation unitary on `|ν| = 1` with a central
character has a nonzero `K_∞`-finite vector. -/
theorem nontrivial_finitePart (P : RealRepresentation.{u,v,w,h} D C)
    (hP : P.IsUnitaryOnNormOne) (χ : Subgroup.center G →* ℂˣ)
    (hχ : HasCentralCharacter σ P.linearAction χ) :
    Nontrivial P.finitePart.toSubmodule := by
  have : Nontrivial P.Space := P.irreducible.1
  have : Module.Finite ℚ A := D.finite_rat
  let K₁ : Subgroup G := K∞ ⊓ normOne σ
  have : CompactSpace K₁ :=
    isCompact_iff_compactSpace.mp (isCompact_archimedeanCentralizer_inf_normOne D C)
  let : MeasurableSpace K₁ := borel K₁
  have : BorelSpace K₁ := ⟨rfl⟩
  let π₁ : K₁ →* (P.Space →L[ℂ] P.Space) := P.action.comp K₁.subtype
  have hinner : ∀ (k : K₁) (x y : P.Space), inner ℂ (π₁ k x) (π₁ k y) = inner ℂ x y :=
    fun k x y => hP ⟨k, k.2.2⟩ x y
  have hcont : ∀ x, Continuous fun k : K₁ => π₁ k x := fun x =>
    P.continuous_action.comp (show Continuous fun k : K₁ => ((k : G), x) from
      continuous_subtype_val.prodMk continuous_const)
  obtain ⟨V, hV0, hVf, hVi⟩ := CompactUnitary.exists_finiteDimensional_invariant π₁ hinner hcont
  have hVK : ∀ g : K∞, ∀ x ∈ V, P.action g x ∈ V := by
    intro g x hx
    have hn : ((normalized σ g : normOne σ) : G) ∈ K₁ :=
      ⟨normalized_mem_archimedeanCentralizer D C g g.2, (normalized σ g).2⟩
    have hg : (g : G) = ((scalarCentral σ (scale σ g) : Subgroup.center G) : G) *
        ((normalized σ g : normOne σ) : G) := (scalarPoint_mul_normalized σ g).symm
    rw [hg, map_mul]
    change P.action _ (P.action _ x) ∈ V
    have hz := hχ (scalarCentral σ (scale σ g)) (P.action (normalized σ g : G) x)
    change P.action _ _ = _ at hz
    rw [hz]
    exact V.smul_mem _ (hVi ⟨_, hn⟩ x hx)
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV0
  let ρK : Representation ℂ K∞ P.Space := P.linearAction.comp (K∞).subtype
  let S : Subrepresentation ρK := ⟨V, fun g x hx => hVK g x hx⟩
  have hfin : FiniteVectors.IsFiniteVector ρK v := by
    have : Module.Finite ℂ S.toSubmodule := hVf
    exact FiniteVectors.isFiniteVector_of_mem ρK S hvV
  exact ⟨⟨⟨v, hfin⟩, 0, fun h => hv0 (congrArg Subtype.val h)⟩⟩

end RealRepresentation

end Langlands.Shimura.KottwitzReal
