import Langlands.Global.AdelicAutomorphicConstantTermStatements
import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicRelativeCuspidalConstantTerm
import Langlands.Global.AdelicStandardTopAutomorphy
import Langlands.Global.AdelicWeakConstantTermHalfModulusProof

/-! # Maximal parabolic vanishing and proper weak constant terms -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} {N d : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "Id" => StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom

/-- Vanishing at the standard maximal parabolics implies vanishing at every proper
standard parabolic when finite automorphic exponent decompositions are available. -/
def ProperWeakTermVanishingStatement : Prop :=
  AdelicAutomorphicExponentDecompositionStatement →
  IsMaximalCompactSubgroup F G K → IsClosedSubgroup rho → IsIwasawaCompact (fam.p fam.bot) K →
  ∀ f : A → ℂ, fam.IsAutomorphicOn hsmooth Kinf rho fam.top f →
    (∀ α ∈ Δ, fam.IsWeakConstantTerm hsmooth Kinf rho (fam.removeSimpleRoot fam.top α) f 0) →
    ∀ Q : Id, Q ≠ fam.top → fam.IsWeakConstantTerm hsmooth Kinf rho Q f 0

set_option maxHeartbeats 2400000 in
theorem properWeakTermVanishing : fam.ProperWeakTermVanishingStatement rho hsmooth (K := K) := by
  classical
  intro hDec hMax hrho hK f hf hMaximal Q hQ
  obtain ⟨α, hα, hαQ⟩ : ∃ α ∈ Δ, α ∉ Q.val := by
    by_contra! hAll
    exact hQ (Subtype.ext (le_antisymm Q.property hAll))
  let P := fam.removeSimpleRoot fam.top α
  have hQP : Q ≤ P := by
    intro β hβ
    have hβΔ : β ∈ Δ := Q.property hβ
    exact ⟨hβΔ, hβΔ, fun h => hαQ ((Set.mem_singleton_iff.mp h) ▸ hβ)⟩
  have hRat : IsLeftInvariantUnder F G (rationalSubgroup F G) f := by
    rw [← fam.parabolicQuotientSubgroup_top]
    exact hf.1
  have hDQ (J : Id) (hQJ : Q ≤ J) (g : A → ℂ)
      (hg : fam.IsAutomorphicOn hsmooth Kinf rho J g) :
      ∃ s c, fam.IsAutomorphicExponentDecomposition hsmooth Kinf rho Q (fam.constantTerm Q g) s c :=
    hDec F G fam.connectedReductive K rho hsmooth hMax hrho fam hK Q (fam.constantTerm Q g)
      (constantTermAutomorphy F G fam Kinf rho hsmooth hrho J Q hQJ g hg)
  obtain ⟨t, v, hv⟩ := hDQ fam.top (fam.le_top Q) f hf
  let χ := fam.unitaryExponentSum Q t v
  have hχ : fam.IsWeakConstantTerm hsmooth Kinf rho Q f χ := ⟨t, v, hv, rfl⟩
  obtain ⟨s, c, hs, hsum⟩ := hMaximal α hα
  have hχ₀ : fam.IsWeakConstantTerm hsmooth Kinf rho Q 0 χ :=
    fam.isWeakConstantTerm_of_nested_decompositions hsmooth Kinf rho hQP
      standardNestedHalfModulusCompatibility hf.2.1.1 hRat hs hsum hχ
      (fun lam hlam => hDQ P hQP (c lam) (hs.automorphic lam hlam))
  have h₀ : fam.IsWeakConstantTerm hsmooth Kinf rho Q 0 0 := by
    refine ⟨∅, fun _ => 0, ⟨?_, ?_, ?_⟩, ?_⟩
    · funext x
      simp [constantTerm, subgroupConstantTerm]
    · simp
    · simp
    · simp [unitaryExponentSum]
  rw [← hχ₀.unique h₀]
  exact hχ

end Langlands.Global.StandardParabolicFamily
