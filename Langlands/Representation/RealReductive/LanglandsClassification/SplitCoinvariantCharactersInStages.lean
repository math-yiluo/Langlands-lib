import Langlands.Representation.RealReductive.LanglandsClassification.StandardFaceRhoInStages

/-! # Split characters of ordinary coinvariants in stages -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct
open Langlands.Algebra.LieCentralRadical (baseChangeHom)

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.RealReductive

universe u v w x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

namespace ParabolicPair

/-- Assemble normalized exponents on the split component of a standard
parabolic and on the complementary split component of its zero Levi. -/
def StandardFace.joinExponents (hFace : P₀.StandardFace P) (hMin : P₀.IsMinimal)
    (ν : P.ComplexDual)
    (μ : (P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le).ComplexDual) :
    P₀.ComplexDual :=
  (show P.splitPart →ₗ[ℝ] ℂ from ν).comp hFace.splitProjection +
    (show _ →ₗ[ℝ] ℂ from μ).comp (P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le)

theorem StandardFace.joinExponents_add_rho (hFace : P₀.StandardFace P) (hMin : P₀.IsMinimal)
    (ν : P.ComplexDual)
    (μ : (P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le).ComplexDual)
    (H : P₀.splitPart) :
    let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
    let A := hFace.splitProjection H
    let B := P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le H
    hFace.joinExponents hMin ν μ H + (P₀.rho H : ℂ) =
      (ν A + (P.rho A : ℂ)) + (μ B + (L.rho B : ℂ)) := by
  intro L A B
  change ν A + μ B + (P₀.rho H : ℂ) = _
  rw [hFace.rhoInStages hMin H, Complex.ofReal_add]
  abel

end ParabolicPair

namespace GKModule

variable (X : GKModule.{u, v, w} R) (W : Type x) [AddCommGroup W] [Module ℂ W]

/-- The complexified zero Levi acts on ordinary parabolic coinvariants. -/
def nilradicalQuotientZeroLeviLie (P : ParabolicPair R) :
    P.zeroLevi.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (X.Space ⧸ X.nilradicalPower P 1) :=
  (X.nilradicalQuotientLevi P).comp
    (baseChangeHom (K := ℂ) (P.zeroLeviToLevi Langlands.RealReductive.zeroLeviLieAlgebra))

/-- A map on standard-parabolic coinvariants factors through a prescribed
normalized split character on minimal coinvariants exactly when it kills
the zero Levi nilradical images and intertwines the two split actions. -/
def SplitCoinvariantCharactersInStagesStatement : Prop :=
  ∀ (P₀ P : ParabolicPair R) (hMin : P₀.IsMinimal) (hFace : P₀.StandardFace P),
    let L := P₀.zeroLeviMinimalPair P hMin hFace.splitPart_le
    let U := X.nilradicalPower P 1
    let V := X.nilradicalPower P₀ 1
    ∀ (ν : P.ComplexDual) (μ : L.ComplexDual) (S : (X.Space ⧸ U) →ₗ[ℂ] W),
      (∃ f : (X.Space ⧸ V) →ₗ[ℂ] W,
        (∀ x, f (V.mkQ x) = S (U.mkQ x)) ∧
        ∀ H q, f (X.nilradicalQuotientSplit P₀ H q) =
          (hFace.joinExponents hMin ν μ H + (P₀.rho H : ℂ)) • f q) ↔
      (∀ (Z : P.zeroLevi.lieAlgebra), (Z : 𝔸) ∈ L.nilradical → ∀ q,
        S (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] Z) q) = 0) ∧
      (∀ A q, S (X.nilradicalQuotientSplit P A q) = (ν A + (P.rho A : ℂ)) • S q) ∧
      (∀ B q, S (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] L.splitLieMap B) q) =
        (μ B + (L.rho B : ℂ)) • S q)

set_option maxHeartbeats 600000 in
theorem splitCoinvariantCharactersInStages : X.SplitCoinvariantCharactersInStagesStatement W := by
  intro P₀ P hMin hFace L U V ν μ S
  obtain ⟨p, hpSurj, hp, hpKer⟩ := X.parabolicCoinvariantsInStages P₀ P hMin hFace
  let j : L.splitPart → P₀.splitPart := fun B => ⟨B, B.prop.1⟩
  let π := P₀.zeroLeviSplitProjection P hMin hFace.splitPart_le
  let χ (H : P₀.splitPart) := hFace.joinExponents hMin ν μ H + (P₀.rho H : ℂ)
  let χP (A : P.splitPart) := ν A + (P.rho A : ℂ)
  let χL (B : L.splitPart) := μ B + (L.rho B : ℂ)
  have hχ (H : P₀.splitPart) : χ H = χP (hFace.splitProjection H) + χL (π H) :=
    hFace.joinExponents_add_rho hMin ν μ H
  have hχP (A : P.splitPart) : χ (hFace.inclusion A) = χP A := by
    have hπ : π (hFace.inclusion A) = 0 := by
      apply Subtype.ext
      change (A : 𝔸) - P.splitProj A = 0
      rw [P.splitProj_of_mem A.prop, sub_self]
    rw [hχ, hFace.splitProjection_inclusion, hπ]
    simp [χL]
  have hχL (B : L.splitPart) : χ (j B) = χL B := by
    have hProj : P.splitProj (B : 𝔸) = 0 := LinearMap.mem_ker.mp B.prop.2
    have hA : hFace.splitProjection (j B) = 0 := Subtype.ext hProj
    have hB : π (j B) = B := by
      apply Subtype.ext
      change (B : 𝔸) - P.splitProj B = B
      rw [hProj, sub_zero]
    rw [hχ, hA, hB]
    simp [χP]
  have hSplitP (A : P.splitPart) (x : X.Space) :
      p (X.nilradicalQuotientSplit P A (U.mkQ x)) =
        X.nilradicalQuotientSplit P₀ (hFace.inclusion A) (V.mkQ x) := hp _
  have hSplitL (B : L.splitPart) (x : X.Space) :
      p (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] L.splitLieMap B) (U.mkQ x)) =
        X.nilradicalQuotientSplit P₀ (j B) (V.mkQ x) := hp _
  constructor
  · rintro ⟨f, hf, hWeight⟩
    have hComp (q : X.Space ⧸ U) : S q = f (p q) := by
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
      rw [hp, hf]
    refine ⟨?_, ?_, ?_⟩
    · intro Z hZ q
      have hZero : p (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] Z) q) = 0 := by
        apply LinearMap.mem_ker.mp
        rw [hpKer]
        exact Submodule.subset_span ⟨Z, hZ, q, rfl⟩
      rw [hComp, hZero, map_zero]
    · intro A q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
      rw [hComp (X.nilradicalQuotientSplit P A (U.mkQ x)), hSplitP, hWeight]
      change χ (hFace.inclusion A) • f (V.mkQ x) = χP A • S (U.mkQ x)
      rw [hχP, hf]
    · intro B q
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective U q
      rw [hComp (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] L.splitLieMap B) (U.mkQ x)),
        hSplitL, hWeight]
      change χ (j B) • f (V.mkQ x) = χL B • S (U.mkQ x)
      rw [hχL, hf]
  · rintro ⟨hNil, hWeightP, hWeightL⟩
    have hKer : LinearMap.ker p ≤ LinearMap.ker S := by
      rw [hpKer]
      apply Submodule.span_le.mpr
      rintro _ ⟨Z, hZ, q, rfl⟩
      exact LinearMap.mem_ker.mpr (hNil Z hZ q)
    let f := p.liftOfSurjective hpSurj ⟨S, hKer⟩
    have hComp (q : X.Space ⧸ U) : f (p q) = S q :=
      LinearMap.equivOfSurjective_apply hpSurj hKer
    refine ⟨f, fun x => (congrArg f (hp x)).symm.trans (hComp _), ?_⟩
    intro H q
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective V q
    let A := hFace.splitProjection H
    let B := π H
    have hH : H = hFace.inclusion A + j B := by
      apply Subtype.ext
      change (H : 𝔸) = P.splitProj H + ((H : 𝔸) - P.splitProj H)
      abel
    calc
      f (X.nilradicalQuotientSplit P₀ H (V.mkQ x)) =
          S (X.nilradicalQuotientSplit P A (U.mkQ x)) +
          S (X.nilradicalQuotientZeroLeviLie P ((1 : ℂ) ⊗ₜ[ℝ] L.splitLieMap B) (U.mkQ x)) := by
        rw [hH, X.nilradicalQuotientSplit_add, LinearMap.add_apply, map_add,
          ← hSplitP, ← hSplitL, hComp, hComp]
      _ = χ H • f (V.mkQ x) := by
        rw [hWeightP, hWeightL, ← add_smul, ← hχ H, ← hComp (U.mkQ x), hp]

end GKModule

end Langlands.RealReductive
