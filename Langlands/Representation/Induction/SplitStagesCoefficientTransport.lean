import Langlands.Representation.Induction.CompactIntegralTransport
import Langlands.Representation.Induction.SplitStagesComparison

/-! # Automorphism covariance of the split-stage quotient integral -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Induction

open MeasureTheory MeasureTheory.Measure
open QuotientIntegration HarmonicAnalysis

universe uG uL uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {L : Type uL} [Group L] [TopologicalSpace L]
  (r : G →* L) (s : L →* G) (hrs : ∀ l, r (s l) = l)
  (P H : Subgroup G) (hker : r.ker ≤ P) (hHP : H ≤ P)
  (α : G ≃ₜ* G) (αL : L ≃ₜ* L)
  (hPα : ∀ g, α g ∈ P ↔ g ∈ P) (hHα : ∀ g, α g ∈ H ↔ g ∈ H)
  (hrα : ∀ g, r (α g) = αL (r g))

local notation "HP" => H.subgroupOf P
local notation "φ" => MulEquiv.toMonoidHom (Subgroup.subgroupOfEquivOfLe hHP)
local notation "rP" => splitStagesRetraction r s hrs P hker
local notation "N" => MonoidHom.ker rP
local notation "I" => Subgroup.comap (Subgroup.subtype N) HP
local notation "j" => MonoidHom.subgroupComap (Subgroup.subtype N) HP

/-- The intermediate kernel inherits the split retraction's automorphism. -/
def splitStagesKernelAutomorphism : N ≃ₜ* N :=
  subgroupAutomorphism N (subgroupAutomorphism P α hPα) (fun p => by
    rw [splitStagesRetraction_ker]
    change r (α (p : G)) = 1 ↔ r (p : G) = 1
    rw [hrα]
    calc
      αL (r (p : G)) = 1 ↔ αL (r (p : G)) = αL 1 := by rw [map_one]
      _ ↔ _ := αL.injective.eq_iff)

local notation "αN" => splitStagesKernelAutomorphism r s hrs P hker α αL hPα hrα

@[simp] theorem splitStagesKernelAutomorphism_apply (n : N) :
    ((αN n : P) : G) = α ((n : P) : G) := rfl

include hHα in
/-- The kernel automorphism preserves the inducing subgroup's intersection. -/
theorem splitStagesKernelAutomorphism_mem_iff (n : N) : αN n ∈ I ↔ n ∈ I :=
  hHα ((n : P) : G)

local notation "hIα" => splitStagesKernelAutomorphism_mem_iff r s hrs P H hker
  α αL hPα hHα hrα

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ H V} {τ : Representation ℂ H W}

local notation "σI" => MonoidHom.comp (σ.comp φ) j
local notation "τI" => MonoidHom.comp (τ.comp φ) j

/-- Restricting the given coefficient map to the nested intersection
commutes with the subgroup automorphisms. -/
def splitStagesKernelCoefficientIntertwiner
    (T : σ.IntertwiningMap (automorphismInducing H α hHα τ)) :
    Representation.IntertwiningMap σI (automorphismInducing I αN hIα τI) where
  toLinearMap := T.toLinearMap
  isIntertwining' i := T.isIntertwining' (φ (j i))

local notation "TI" => splitStagesKernelCoefficientIntertwiner r s hrs P H hker hHP
  α αL hPα hHα hrα

/-- The restricted periodic automorphism preserves the compatible kernel quotient measure. -/
theorem splitStagesKernelQuotient_measurePreserving
    [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace I] [BorelSpace I]
    [MeasurableSpace (LeftQuotient I)] [BorelSpace (LeftQuotient I)]
    (hH : IsClosed (H : Set G))
    {μN : Measure N} {μI : Measure I} {ν : Measure (LeftQuotient I)}
    [IsHaarMeasure μN] [μN.Regular] [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
    (hν : IsCompatible I μN μI ν)
    {m : ℕ} (hm : m ≠ 0) (hperiod : ∀ g, (⇑α)^[m] g = g)
    : MeasurePreserving (quotientAutomorphism I αN hIα) ν ν := by
  have hI : IsClosed (I : Set N) :=
    hH.preimage (continuous_subtype_val.comp continuous_subtype_val)
  let : LocallyCompactSpace I := hI.locallyCompactSpace
  let iN : N → G := fun n => ((n : P) : G)
  have hsemi : Function.Semiconj iN (⇑αN) (⇑α) := fun _ => rfl
  have hperiodN (n : N) : (⇑αN)^[m] n = n :=
    Subtype.ext (Subtype.ext ((hsemi.iterate_right m n).trans (hperiod (iN n))))
  exact hν.measurePreserving_quotientAutomorphism_of_periodic I hI αN hIα hm hperiodN

variable [IsTopologicalGroup G] [LocallyCompactSpace G]
  (hr : Continuous r) (hs : Continuous s)
  (hP : IsClosed (P : Set G)) (hH : IsClosed (H : Set G))
  (hsH : ∀ l : P.comap s, s (l : L) ∈ H)
  (hσ : IsSmooth σ) (hτ : IsSmooth τ)

local notation "slice" => splitStagesKernelSlice r s hrs hr hs P H hker hHP hP hH hsH

/-- The transported kernel slice has values obtained by applying the coefficient map. -/
theorem splitStagesKernelSlice_eval_transport
    (hsα : ∀ l, s (αL l) = α (s l))
    (T : σ.IntertwiningMap (automorphismInducing H α hHα τ))
    (f : CompactFunctions H σ) (f' : CompactFunctions H τ)
    (hf : ∀ g, eval H τ f'.val (α g) = T (eval H σ f.val g)) (l : L) (n : N) :
    eval I τI (slice τ hτ f' (αL l)).val (αN n) =
      TI T (eval I σI (slice σ hσ f l).val n) := by
  rw [splitStagesKernelSlice_eval, splitStagesKernelSlice_eval,
    splitStagesKernelAutomorphism_apply, hsα, ← map_mul]
  exact hf _

/-- For a preserved quotient measure, the kernel integral transforms by the
restricted map on coefficient coinvariants. -/
theorem splitStagesKernelSlice_integral_transport
    [MeasurableSpace (LeftQuotient I)] [BorelSpace (LeftQuotient I)]
    (ν : Measure (LeftQuotient I)) [IsFiniteMeasureOnCompacts ν]
    (hν : MeasurePreserving (quotientAutomorphism I αN hIα) ν ν)
    (hsα : ∀ l, s (αL l) = α (s l))
    (T : σ.IntertwiningMap (automorphismInducing H α hHα τ))
    (f : CompactFunctions H σ) (f' : CompactFunctions H τ)
    (hf : ∀ g, eval H τ f'.val (α g) = T (eval H σ f.val g)) (l : L) :
    compactCoinvariantIntegral I τI ν (slice τ hτ f' (αL l)) =
      transportCoefficientCoinvariants I αN hIα (TI T)
        (compactCoinvariantIntegral I σI ν (slice σ hσ f l)) :=
  compactCoinvariantIntegral_transport I αN hIα ν hν (TI T) _ _
    (splitStagesKernelSlice_eval_transport r s hrs P H hker hHP α αL hPα hHα hrα
      hr hs hP hH hsH hσ hτ hsα T f f' hf l)

/-- The assembled quotient comparison commutes pointwise with simultaneous
automorphism transport and coefficient transport on coinvariant classes. -/
theorem splitStagesCompactEquiv_eval_mk_transport
    [T2Space G] [IsTopologicalGroup L]
    [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace I] [BorelSpace I]
    [MeasurableSpace (LeftQuotient I)] [BorelSpace (LeftQuotient I)]
    (ν : Measure (LeftQuotient I)) [IsFiniteMeasureOnCompacts ν]
    (hKernelBasis : ∀ O : Set N, IsOpen O → (1 : N) ∈ O →
      ∃ U : OpenSubgroup N, IsCompact (U : Set N) ∧ (U : Set N) ⊆ O)
    (μN : Measure N) (μI : Measure I)
    [IsHaarMeasure μN] [μN.Regular] [IsMulRightInvariant μN]
    [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
    (hCompatible : IsCompatible I μN μI ν)
    (hN : IsClosed (r.ker : Set G))
    (hBasis : ∀ O : Set G, IsOpen O → (1 : G) ∈ O →
      ∃ U : OpenSubgroup G, IsCompact (U : Set G) ∧ (U : Set G) ⊆ O)
    (hν : MeasurePreserving (quotientAutomorphism I αN hIα) ν ν)
    (hsα : ∀ l, s (αL l) = α (s l))
    (T : σ.IntertwiningMap (automorphismInducing H α hHα τ))
    (f : CompactFunctions H σ) (f' : CompactFunctions H τ)
    (hf : ∀ g, eval H τ f'.val (α g) = T (eval H σ f.val g)) (l : L) :
    eval (P.comap s) _
      (splitStagesCompactEquiv r s hrs hr hs P H hker hHP hP hH hsH τ hτ
        ν hKernelBasis μN μI hCompatible hN hBasis
        (Representation.Coinvariants.mk _ f')).val (αL l) =
      transportCoefficientCoinvariants I αN hIα (TI T)
        (eval (P.comap s) _
          (splitStagesCompactEquiv r s hrs hr hs P H hker hHP hP hH hsH σ hσ
            ν hKernelBasis μN μI hCompatible hN hBasis
            (Representation.Coinvariants.mk _ f)).val l) := by
  rw [splitStagesCompactEquiv_eval_mk_integral, splitStagesCompactEquiv_eval_mk_integral]
  exact splitStagesKernelSlice_integral_transport r s hrs P H hker hHP α αL hPα hHα hrα
    hr hs hP hH hsH hσ hτ ν hν hsα T f f' hf l

end Langlands.Induction
