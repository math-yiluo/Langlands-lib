import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRebase
import Langlands.Endoscopy.GenericIntertwining.ClassicalLine

/-! # Multiplication of Whittaker comparisons at regular values -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean GeneralLinear
  InversionProduct ClassicalTable

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}
  {x ν : P.ComplexDual} {U : Subgroup G} {χ : U →* ℂˣ}

namespace WeylLift.MeromorphicFamily

variable {w : WeylLift P Q}

/-- Regularity of the normalized family at `ν` together with the Whittaker
identity after multiplication by the remaining L-value ratio. -/
structure ComparisonAt (N : w.MeromorphicFamily σ x) (ν : P.ComplexDual) (c : ℂ)
    (Ω : Whittaker.functionals U χ (Ind P σ ν))
    (Ω' : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))) : Prop where
  regular : N.RegularAt ν
  equation : w.WhittakerEquation σ ν (c • N.op ν) Ω Ω'

namespace ComparisonAt

variable {N N' : w.MeromorphicFamily σ x} {c : ℂ}
    {Ω : Whittaker.functionals U χ (Ind P σ ν)}
    {Ω' : Whittaker.functionals U χ (Ind Q (w.act σ) (w.parameter ν))}

theorem eval (h : N.ComparisonAt ν c Ω Ω') (F : P.normalizedInductionSmooth σ ν) :
    c * Ω'.val (N.op ν F) = Ω.val F := by
  have e := DFunLike.congr_fun h.equation F
  rwa [LinearMap.comp_apply, Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.smul_apply, map_smul, smul_eq_mul] at e

theorem transfer (h : N.ComparisonAt ν c Ω Ω') (hσ : σ.IsUnitary)
    (he : N.Agrees N') (hr : N'.RegularAt ν) : N'.ComparisonAt ν c Ω Ω' := by
  refine ⟨hr, ?_⟩
  rw [← he.specialize hσ h.regular hr]
  exact h.equation

theorem rebase (h : N.ComparisonAt ν c Ω Ω') (y : P.ComplexDual) :
    (N.rebase y).ComparisonAt ν c Ω Ω' := ⟨h.regular.rebase y, h.equation⟩

/-- Translation carries no local factor. -/
theorem left (x : P.ComplexDual) (hσ : σ.IsUnitary) (hw : w.Carries)
    (hk : w.rep ∈ R.maximalCompact) (Ω' : Whittaker.functionals U χ
      (Ind Q (w.act σ) (w.parameter ν))) :
    (w.leftFamily σ x hw hk).ComparisonAt ν 1
      (Whittaker.functionalsComap (w.left σ ν hw) Ω') Ω' := by
  refine ⟨w.regularAt_leftFamily σ ν x hσ hw hk, ?_⟩
  rw [one_smul]
  rfl

/-- A scalar one leaves the literal smooth functional equation. -/
theorem whittaker (h : N.ComparisonAt ν c Ω Ω') (hc : c = 1) :
    w.WhittakerEquation σ ν (N.op ν) Ω Ω' := by
  simpa only [hc, one_smul] using h.equation

variable {m : ℕ}

/-- Cancellation along the inversions of a signed permutation. -/
theorem classical {T : ClassicalTable m} {τ : SignedPermutation m} {l : List (Root m)}
    (h : N.ComparisonAt ν c Ω Ω') (ht : T.Stable τ)
    (hl : l.Nodup) (he : l.toFinset = ClassicalTable.inversions τ) (hc : c = (↑(l.map T.weight).prod : ℂ)) :
    w.WhittakerEquation σ ν (N.op ν) Ω Ω' := by
  obtain ⟨hp, hs⟩ := SignedPermutation.stable ht.pairs ht.dual ht.residual
  apply h.whittaker
  rw [hc, ← List.prod_toFinset _ hl, he, T.prod_weight, hp, hs, mul_one, Units.val_one]

/-- Keep the translated source functional in the determinant-minus-one case. -/
theorem exceptional {T : ClassicalTable m} {τ : SignedPermutation m} {l : List (Root m)}
    {ε : WeylLift P S} {hε : ε.Carries}
    {Ωε : Whittaker.functionals U χ (Ind S (ε.act σ) (ε.parameter ν))}
    (h : N.ComparisonAt ν c (Whittaker.functionalsComap (ε.left σ ν hε) Ωε) Ω')
    (ht : T.Stable τ) (hl : l.Nodup) (he : l.toFinset = ClassicalTable.inversions τ)
    (hc : c = (↑(l.map T.weight).prod : ℂ)) :
    w.ExceptionalEquation σ ν ε hε (N.op ν) Ωε Ω' :=
  h.classical ht hl he hc

/-- A contragredient reversal of the ordered pair weights gives the twisted
GL cancellation. -/
theorem twisted {W : Fin m → Fin m → ℂˣ} {τ : Equiv.Perm (Fin m)}
    {l : List (Fin m × Fin m)} (h : N.ComparisonAt ν c Ω Ω')
    (ht : ∀ i j, i ≠ j → W (τ j).rev (τ i).rev = W i j) (hl : l.Nodup)
    (he : l.toFinset = permutationInversions m τ)
    (hc : c = (↑(l.map fun p => W p.2 p.1 / W p.1 p.2).prod : ℂ)) :
    w.WhittakerEquation σ ν (N.op ν) Ω Ω' := by
  apply h.whittaker
  rw [hc, ← List.prod_toFinset _ hl, he]
  exact congrArg (fun a : ℂˣ => (a : ℂ)) (InversionProduct.twisted τ W ht)

end ComparisonAt
end WeylLift.MeromorphicFamily

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)
  {A : a.MeromorphicFamily σ x} {B : b.MeromorphicFamily (a.act σ) (a.parameter x)}
  {N : w.MeromorphicFamily σ x}
  (had : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
  (hbd : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)
  {c e : ℂ} {Ω : Whittaker.functionals U χ (Ind P σ ν)}
  {Ω₁ : Whittaker.functionals U χ (Ind Q (a.act σ) (a.parameter ν))}
  {Ω₂ : Whittaker.functionals U χ (Ind S (w.act σ) (w.parameter ν))}

/-- Compose the two regular comparisons in order. The right target functional
is pulled back through the alignment of the two Weyl representatives. -/
theorem comparison_join (hσ : σ.IsUnitary) (hA : A.ComparisonAt ν c Ω Ω₁)
    (hB : B.ComparisonAt (a.parameter ν) e Ω₁ (Whittaker.functionalsComap (p.align σ ν) Ω₂)) :
    (p.joinFamily A B had hbd).ComparisonAt ν (c * e) Ω Ω₂ := by
  refine ⟨p.regularAt_joinFamily had hbd hσ hA.regular hB.regular, ?_⟩
  change w.WhittakerEquation σ ν ((c * e) • p.join (A.op ν) (B.op (a.parameter ν))) Ω Ω₂
  rw [← p.join_smul]
  apply LinearMap.ext
  intro F
  exact (DFunLike.congr_fun hB.equation ((c • A.op ν) F)).trans (DFunLike.congr_fun hA.equation F)

/-- Use agreement on the regular domain to pass from the product to a
designated regular family. -/
theorem comparison_of_agrees (hσ : σ.IsUnitary) (hA : A.ComparisonAt ν c Ω Ω₁)
    (hB : B.ComparisonAt (a.parameter ν) e Ω₁ (Whittaker.functionalsComap (p.align σ ν) Ω₂))
    (he : N.Agrees (p.joinFamily A B had hbd)) (hr : N.RegularAt ν) :
    N.ComparisonAt ν (c * e) Ω Ω₂ :=
  (p.comparison_join had hbd hσ hA hB).transfer hσ he.symm hr

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
