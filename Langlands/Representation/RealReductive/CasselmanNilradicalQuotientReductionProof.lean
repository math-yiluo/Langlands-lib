import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientReductionStatement
import Langlands.Representation.RealReductive.GKModuleMaximalQuotient
import Langlands.Representation.RealReductive.HilbertNilradicalVanishing
import Langlands.Representation.RealReductive.NormalizedInductionAdmissibleProof
import Langlands.Representation.RealReductive.LanglandsClassification.NormalizedInductionCompactUnitary

/-! # Proof of the reduction of the nilradical quotient theorem -/

noncomputable section

set_option autoImplicit false

open scoped InnerProductSpace TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

namespace NilradicalQuotientReduction

/-- The parabolic pair with the same split part and the regular element `-H₀`: its positive
roots are the negative roots of `P`. -/
def oppositeRegular (P : ParabolicPair R) : ParabolicPair R :=
  { P with
    regular := -P.regular
    regular_mem := P.splitPart.neg_mem P.regular_mem
    regular_spec := fun Y hY h => P.regular_spec Y hY (by simpa using h) }

theorem isMinimal_oppositeRegular {P : ParabolicPair R} (hP : P.IsMinimal) :
    (oppositeRegular P).IsMinimal :=
  hP

/-- The negative of a positive root of `P` is a positive root of the opposite pair. -/
theorem neg_mem_positiveRoots_oppositeRegular {P : ParabolicPair R}
    {α : Module.Dual ℝ P.splitPart} (hα : α ∈ P.positiveRoots) :
    (-α : Module.Dual ℝ P.splitPart) ∈ (oppositeRegular P).positiveRoots := by
  refine ⟨P.isRoot_neg hα.1, ?_⟩
  show 0 < -(α (-P.regularElement))
  rw [map_neg, neg_neg]
  exact hα.2

/-- Equivalent `(𝔤_ℂ, K)`-modules are irreducible together. -/
theorem isIrreducible_of_isEquivalent {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
    (hXY : X.IsEquivalent Y) (hX : X.IsIrreducible) : Y.IsIrreducible := by
  obtain ⟨e, he⟩ := hXY
  have := hX.1
  refine ⟨e.symm.toEquiv.nontrivial, fun V hVK hVL => ?_⟩
  let U : Submodule ℂ X.Space := V.comap e.toLinearMap
  have hUK : ∀ (k : R.maximalCompact), ∀ x ∈ U, X.compactAction k x ∈ U := by
    intro k x hx
    change e.toLinearMap (X.compactAction k x) ∈ V
    rw [he.1]
    exact hVK k _ hx
  have hUL : ∀ (Z : R.complexLieAlgebra), ∀ x ∈ U, X.lieAction Z x ∈ U := by
    intro Z x hx
    change e.toLinearMap (X.lieAction Z x) ∈ V
    rw [he.2]
    exact hVL Z _ hx
  rcases hX.2 U hUK hUL with hU | hU
  · left
    rw [eq_bot_iff]
    intro y hy
    have hx : e.symm y ∈ U := by
      change e (e.symm y) ∈ V
      rwa [LinearEquiv.apply_symm_apply]
    rw [hU, Submodule.mem_bot] at hx
    rw [Submodule.mem_bot, ← e.apply_symm_apply y, hx, map_zero]
  · right
    rw [eq_top_iff]
    intro y _
    have hx : e.symm y ∈ U := by
      rw [hU]
      exact Submodule.mem_top
    have : e (e.symm y) ∈ V := hx
    rwa [LinearEquiv.apply_symm_apply] at this

variable {π : HilbertRepresentation.{v, w} G}
  {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
  {dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}

/-- If `𝔫_ℂ X = X` for the Harish-Chandra module `X` of `π`, every Harish-Chandra vector is
a sum of vectors `dπ(Y) z` with `Y` in the root space of a negative root of the opposite
pair. -/
theorem mem_span_of_nilradicalPower_eq_top (P : ParabolicPair R)
    (h : IsHarishChandraModuleOf R π.toFrechet ρ dπ)
    (htop : (GKModule.ofRepresentation π.toFrechet ρ dπ h).nilradicalPower P 1 = ⊤)
    (w : harishChandraSpace R π.toFrechet) :
    w ∈ Submodule.span ℂ
      {u | ∃ β ∈ (oppositeRegular P).positiveRoots, ∃ Y : R.lieAlgebra,
        (Y : 𝔸) ∈ (oppositeRegular P).rootSpace (-β) ∧
        ∃ z, u = dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) z} := by
  set S := Submodule.span ℂ
    {u | ∃ β ∈ (oppositeRegular P).positiveRoots, ∃ Y : R.lieAlgebra,
      (Y : 𝔸) ∈ (oppositeRegular P).rootSpace (-β) ∧
      ∃ z, u = dπ ((1 : ℂ) ⊗ₜ[ℝ] Y) z} with hS
  -- real nilradical vectors
  have hreal (x : 𝔸) (hx : x ∈ P.nilradical) :
      ∃ hxg : x ∈ R.lieAlgebra, ∀ z, dπ ((1 : ℂ) ⊗ₜ[ℝ] (⟨x, hxg⟩ : R.lieAlgebra)) z ∈ S := by
    refine Submodule.iSup_induction (fun α => ⨆ (_ : α ∈ P.positiveRoots), P.rootSpace α)
      (motive := fun x => ∃ hxg : x ∈ R.lieAlgebra,
        ∀ z, dπ ((1 : ℂ) ⊗ₜ[ℝ] (⟨x, hxg⟩ : R.lieAlgebra)) z ∈ S) hx ?_ ?_ ?_
    · intro α y hy
      refine Submodule.iSup_induction (fun _ : α ∈ P.positiveRoots => P.rootSpace α)
        (motive := fun x => ∃ hxg : x ∈ R.lieAlgebra,
          ∀ z, dπ ((1 : ℂ) ⊗ₜ[ℝ] (⟨x, hxg⟩ : R.lieAlgebra)) z ∈ S) hy ?_ ?_ ?_
      · intro hα y hy
        refine ⟨hy.1, fun z => Submodule.subset_span ⟨-α,
          neg_mem_positiveRoots_oppositeRegular hα, ⟨y, hy.1⟩, ?_, z, rfl⟩⟩
        have e : (oppositeRegular P).rootSpace (- -α) = P.rootSpace α :=
          congrArg P.rootSpace (neg_neg α)
        exact (congrArg (fun s : Submodule ℝ 𝔸 => y ∈ s) e).mpr hy
      · exact ⟨R.lieAlgebra.zero_mem, fun z => by
          rw [show (⟨0, R.lieAlgebra.zero_mem⟩ : R.lieAlgebra) = 0 from rfl,
            TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
          exact S.zero_mem⟩
      · rintro a b ⟨ha, hha⟩ ⟨hb, hhb⟩
        refine ⟨R.lieAlgebra.add_mem ha hb, fun z => ?_⟩
        rw [show (⟨a + b, R.lieAlgebra.add_mem ha hb⟩ : R.lieAlgebra) =
            ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, TensorProduct.tmul_add, map_add, LinearMap.add_apply]
        exact S.add_mem (hha z) (hhb z)
    · exact ⟨R.lieAlgebra.zero_mem, fun z => by
        rw [show (⟨0, R.lieAlgebra.zero_mem⟩ : R.lieAlgebra) = 0 from rfl,
          TensorProduct.tmul_zero, map_zero, LinearMap.zero_apply]
        exact S.zero_mem⟩
    · rintro a b ⟨ha, hha⟩ ⟨hb, hhb⟩
      refine ⟨R.lieAlgebra.add_mem ha hb, fun z => ?_⟩
      rw [show (⟨a + b, R.lieAlgebra.add_mem ha hb⟩ : R.lieAlgebra) =
          ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, TensorProduct.tmul_add, map_add, LinearMap.add_apply]
      exact S.add_mem (hha z) (hhb z)
  -- complex nilradical vectors
  have hcx (Y : R.complexLieAlgebra) (hY : Y ∈ P.complexNilradical) (z) : dπ Y z ∈ S := by
    have hY' : Y ∈ (P.nilradical.comap R.lieAlgebra.incl.toLinearMap).baseChange ℂ := hY
    rw [Submodule.baseChange_eq_span] at hY'
    clear hY
    induction hY' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨Y', hY', rfl⟩ := hy
      obtain ⟨hxg, hx⟩ := hreal (Y' : 𝔸) hY'
      exact hx z
    | zero => rw [map_zero, LinearMap.zero_apply]; exact S.zero_mem
    | add a b _ _ ha hb => rw [map_add, LinearMap.add_apply]; exact S.add_mem ha hb
    | smul c a _ ha => rw [map_smul, LinearMap.smul_apply]; exact S.smul_mem c ha
  have hle : (GKModule.ofRepresentation π.toFrechet ρ dπ h).nilradicalPower P 1 ≤ S := by
    rw [GKModule.nilradicalPower_succ]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨Y, hY, z, -, rfl⟩
    exact hcx Y hY z
  rw [htop] at hle
  exact hle Submodule.mem_top

end NilradicalQuotientReduction

open NilradicalQuotientReduction in
/-- **Reduction of the nilradical quotient theorem.** Osborne's finite generation, the
algebraic subquotient theorem, Hilbert globalization of subquotients, vanishing of chamber
expansions and the asymptotic expansion of matrix coefficients imply that `X ⧸ 𝔫_ℂ X` is
finite-dimensional and nonzero. -/
theorem casselmanNilradicalQuotientReduction :
    CasselmanNilradicalQuotientReductionStatement.{u, v, w} := by
  intro hOsb hASQ hSQG hVan hAsym 𝔸 _ _ _ _ _ G _ _ _ R hR P hmin X hadm hfg hnt
  refine ⟨GKModule.finiteDimensional_quotient_nilradicalPower_one P X
    (hOsb 𝔸 G R hR P hmin X hadm hfg), fun htop => ?_⟩
  -- an irreducible quotient `Q` with `𝔫_ℂ Q = Q`
  obtain ⟨Q, q, hQ, hq, hqs⟩ := X.exists_irreducible_quotient hfg
  have hQtop := GKModule.nilradicalPower_one_eq_top_of_surjective P q hq.2 hqs htop
  -- `Q` is a subquotient of a minimal principal series
  obtain ⟨d, Y, W, i, q', hi, hii, hq', hq's⟩ := hASQ 𝔸 G R hR P hmin Q hQ
  let π : HilbertRepresentation.{v, max v w} G := P.normalizedInduction d.inducing d.exponent
  have hadmπ : Archimedean.IsAdmissible π.action R.maximalCompact :=
    normalizedInductionAdmissible 𝔸 G R P d.inducing d.finiteDimensional d.exponent
  have hKπ : ∀ (k : R.maximalCompact) (x y : π.Space),
      ⟪π.action (k : G) x, π.action (k : G) y⟫_ℂ = ⟪x, y⟫_ℂ :=
    normalizedInductionCompactUnitary (R := R) P d.inducing d.exponent
  -- a Hilbert globalization of `Q`
  obtain ⟨π', ρ', dπ', h', hadm', hK', hQeq⟩ :=
    hSQG 𝔸 G R hR π hadmπ hKπ Y.compactAction Y.lieAction Y.isHarishChandraModule W Q i q'
      hi hii hq' hq's
  have hirr' : Archimedean.IsIrreducibleGKModule ρ' dπ' :=
    isIrreducible_of_isEquivalent hQeq hQ
  obtain ⟨e, he⟩ := hQeq
  have htop' := GKModule.nilradicalPower_one_eq_top_of_surjective P e.toLinearMap he.2
    e.surjective hQtop
  exact NilradicalVanishing.false_of_mem_span_negativeRootVectors hAsym hVan hR
    (oppositeRegular P) (isMinimal_oppositeRegular hmin) h' hadm' hK' hirr'
    (mem_span_of_nilradicalPower_eq_top P h' htop')

end Langlands.RealReductive
