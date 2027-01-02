import Langlands.Global.Factors.CuspidalPairPolePureSpan
import Langlands.Global.Factors.CuspidalPairEisensteinJointRealization
import Langlands.Global.GeneralLinearResidualBlockSwapDatumSection

/-! # Pure product expansions on the repeated-block Levi -/

noncomputable section
open scoped TensorProduct Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

namespace Langlands.Global.GeneralLinearResidual
open NumberField Automorphic InfinitePlaceFamily CuspidalPairEisenstein CuspidalPairPoles
  AdelicBlockParabolic AdelicBlockDeterminantCharacter
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)

attribute [local instance] polePureSpanRationalGroup polePureSpanContinuousGroup
  polePureSpanFiniteSmoothGroup polePureSpanAutomorphicGroup polePureSpanStableGroup polePureSpanSpaceGroup

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r : ℕ} {T : CuspidalOperatorRealization F r}
  (D : CuspidalSpectralPresentation.{0,0} T) (hD : HasIrreducibleAdmissibleComponents D)
  {S U : Finset (FinitePlace F)}

local notation "B" => blockShape r r
local notation "N" => r + r + 2

/-- The two cusp forms evaluated on their respective Levi entries. -/
def leviCuspProduct (T₀ T₁ : CuspidalOperatorRealization F r) (x : T₀.Space) (y : T₁.Space)
    (z : FullLevi F B) : ℂ :=
  realizationEval T₀.realization (z (0 : Fin 2)) x * realizationEval T₁.realization (z (1 : Fin 2)) y

/-- Inputs to the pure-vector map with prescribed reference vectors outside `S`. -/
abbrev PureLeviInput (S : Finset (FinitePlace F)) :=
  (∀ v : S, D.localFactor v) × (∀ i : Index F, T.placeDensityModels.subspace i)

/-- The span on the full Levi with both factors written at the same finite set. -/
def pureLeviSpan (hS : D.exceptional ⊆ S) : Submodule ℂ (FullLevi F B → ℂ) :=
  Submodule.span ℂ (Set.range fun p : PureLeviInput D S × PureLeviInput D S =>
    leviCuspProduct T T (poleEqualPureVector D hD hS p.1.1 p.1.2)
      (poleEqualPureVector D hD hS p.2.1 p.2.2))

theorem leviCuspProduct_mem_pureLeviSpan (hS : D.exceptional ⊆ S) {x y : T.Space}
    (hx : x ∈ poleEqualPureSpan D hD hS) (hy : y ∈ poleEqualPureSpan D hD hS) :
    leviCuspProduct T T x y ∈ pureLeviSpan D hD hS := by
  let W := pureLeviSpan D hD hS
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,b,rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨c,d,rfl⟩ := hy
      exact Submodule.subset_span ⟨((a,b),(c,d)),rfl⟩
    | zero =>
      convert W.zero_mem using 1
      ext m
      simp [leviCuspProduct]
    | add y z _ _ iy iz =>
      convert W.add_mem iy iz using 1
      ext m
      simp [leviCuspProduct, mul_add]
    | smul c y _ iy =>
      convert W.smul_mem c iy using 1
      ext m
      simp [leviCuspProduct, mul_left_comm]
  | zero =>
    convert W.zero_mem using 1
    ext m
    simp [leviCuspProduct]
  | add x z _ _ ix iz =>
    convert W.add_mem ix iz using 1
    ext m
    simp [leviCuspProduct, add_mul]
  | smul c x _ ix =>
    convert W.smul_mem c ix using 1
    ext m
    simp [leviCuspProduct, mul_assoc]

theorem pureLeviSpan_mono (hS : D.exceptional ⊆ S) (hU : D.exceptional ⊆ U) (hSU : S ⊆ U) :
    pureLeviSpan D hD hS ≤ pureLeviSpan D hD hU := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨⟨a,b⟩,⟨c,d⟩⟩,rfl⟩
  exact leviCuspProduct_mem_pureLeviSpan D hD hU
    (poleEqualPureSpan_mono D hD hS hU hSU (Submodule.subset_span ⟨a,b,rfl⟩))
    (poleEqualPureSpan_mono D hD hS hU hSU (Submodule.subset_span ⟨c,d,rfl⟩))

/-- The restriction of a section to the Levi with the modulus removed. -/
def normalizedLeviRestriction (φ : AdelicGL F N → ℂ) (z : FullLevi F B) : ℂ :=
  ((leviHalfCharacter F B z : ℂˣ) : ℂ)⁻¹ * φ ((B).leviEmbedding (Adeles F) z)

/-- The repeated-block section admits a common finite set of places for all
pure factors in its restriction to the Levi. -/
theorem exists_mem_pureLeviSpan {φ : AdelicGL F N → ℂ} (hφ : IsSection T (dualRealization T) φ) :
    ∃ (S : Finset (FinitePlace F)) (hS : D.exceptional ⊆ S),
      normalizedLeviRestriction φ ∈ pureLeviSpan D hD hS := by
  have h : normalizedLeviRestriction φ ∈ Submodule.span ℂ
      (Set.range fun p : T.Space × (dualRealization (dualRealization T)).Space =>
        leviCuspProduct T (dualRealization (dualRealization T)) p.1 p.2) := by
    have e := hφ.2.2.2.2 1
    simp only [Subgroup.coe_one, mul_one] at e
    exact e
  rw [dualRealization_dualRealization F r T] at h
  generalize normalizedLeviRestriction φ = f at *
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨⟨x,y⟩,rfl⟩ := hf
    obtain ⟨S,_,hS,hx⟩ := exists_mem_poleEqualPureSpan D hD ∅ x
    obtain ⟨U,hSU,hU,hy⟩ := exists_mem_poleEqualPureSpan D hD S y
    exact ⟨U,hU,leviCuspProduct_mem_pureLeviSpan D hD hU (poleEqualPureSpan_mono D hD hS hU hSU hx) hy⟩
  | zero => exact ⟨D.exceptional, Finset.Subset.refl _, Submodule.zero_mem _⟩
  | add f g _ _ hf hg =>
    obtain ⟨S,hS,hf⟩ := hf
    obtain ⟨U,hU,hg⟩ := hg
    have h := hS.trans (Finset.subset_union_left (s₂ := U))
    exact ⟨S ∪ U,h,Submodule.add_mem _ (pureLeviSpan_mono D hD hS h Finset.subset_union_left hf)
      (pureLeviSpan_mono D hD hU h Finset.subset_union_right hg)⟩
  | smul c f _ hf =>
    obtain ⟨S,hS,hf⟩ := hf
    exact ⟨S,hS,Submodule.smul_mem _ c hf⟩

/-- Extract a finite sum of pure products at the chosen set. -/
theorem pureLeviSpan_exists_sum (hS : D.exceptional ⊆ S) {f : FullLevi F B → ℂ}
    (hf : f ∈ pureLeviSpan D hD hS) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (p q : J → PureLeviInput D S),
      ∀ z, f z = ∑ j, c j * leviCuspProduct T T
        (poleEqualPureVector D hD hS (p j).1 (p j).2) (poleEqualPureVector D hD hS (q j).1 (q j).2) z := by
  obtain ⟨c,hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp (R := ℂ)).mp hf
  refine ⟨c.support, inferInstance, fun j => c j, fun j => j.1.1, fun j => j.1.2, fun z => ?_⟩
  rw [Finset.sum_coe_sort c.support (fun x => c x * leviCuspProduct T T
    (poleEqualPureVector D hD hS x.1.1 x.1.2) (poleEqualPureVector D hD hS x.2.1 x.2.2) z)]
  simpa only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using (congrFun hc z).symm

end Langlands.Global.GeneralLinearResidual
