import Langlands.Representation.NormalizedIntertwining.Archimedean.RealStandardAdjacentHolomorphy

/-! Injectivity of a real adjacent standard-model exchange from its two-block value. -/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean LeviTensor

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false

/-- The normalized intertwining family admits an injective value at a point of holomorphy. -/
def HasInjectiveNormalizedValue {F : Type} [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) {n : ℕ} {C : BlockShape n}
    (a : Fˣ) (τ : Equiv.Perm (Fin C.length)) (π : Blocks F C) (s : Fin C.length → ℂ) : Prop :=
  ∃ A : InducedMap (B := C) (B' := permutedShape C τ) π s
      (permutedBlocks τ π) (permutedParameter τ s),
    IsNormalizedValue S a τ π s A ∧ Function.Injective A.val

namespace AdjacentIntegral

private theorem standard_eq_of_eq_on_compact {n : ℕ} {C : BlockShape n}
    (x : Fin C.length → RealBlock) (hx : ∀ l, (x l).rank = C.size l) (s : Fin C.length → ℂ)
    {f g : inducedKFinite (realStandardSingletonBlocks C x) s}
    (h : ∀ k : unitaryCompact ℝ n, f.val k.val = g.val k.val) : f = g := by
  let V := kFiniteFunctions (realStandardModule n (realTwistedList x s)) (unitaryCompact ℝ n)
  have hV : inducedKFinite (realStandardSingletonBlocks C x) s = V :=
    inducedKFinite_realStandardSingletonBlocks x hx s
  have hf : f.val ∈ V := by rw [← hV]; exact f.2
  have hg : g.val ∈ V := by rw [← hV]; exact g.2
  apply Subtype.ext
  funext u
  obtain ⟨d, v, k, hk, rfl⟩ :=
    PrincipalSeries.exists_diagonalUnits_mul_upperUnipotent_mul_unitaryCompact u
  rw [hf.1.1.2 d v k, hg.1.1.2 d v k, h ⟨k, hk⟩]

private theorem inducedRep_eval {n : ℕ} {C : BlockShape n} (π : Blocks ℝ C)
    (s : Fin C.length → ℂ) (u : Matrix.unitaryGroup (Fin n) ℝ) (f : inducedKFinite π s)
    (v : Langlands.GeneralLinear n ℝ) :
    (inducedRep π s u f).val v = f.val (v * Unitary.toUnits u) :=
  rfl

variable {N : ℕ} {B : BlockShape N} {i j : Fin B.length}

local notation "σ" => Equiv.swap i j
local notation "Q" => pairShape B (i := i) (j := j)
local notation "σ₂" => Equiv.swap (0 : Fin 2) 1
local notation "r" => B.size i + B.size j
local notation "π[" x "]" => realStandardSingletonBlocks B x
local notation "π₂[" x "]" => realStandardSingletonBlocks Q (pairEntries i j x)

/-- An injective regular value for the two-block exchange gives an injective regular value
for the ambient adjacent exchange. -/
theorem exists_injective_normalizedValue_of_pair (hij : i.val + 1 = j.val)
    (hex : UnnormalizedPresentationExistenceFor ℝ) (a : ℝˣ)
    (x : Fin B.length → RealBlock) (hx : ∀ l, (x l).rank = B.size l)
    (hπ : ∀ l, ((π[x]) l).IsIrreducibleAdmissible)
    (hxParam : IsBlockParameters realParameterSystem (π[x]) (fun l => [x l]))
    (s : Fin B.length → ℂ)
    {A₂ : InducedMap (B := Q) (B' := permutedShape Q σ₂) (π₂[x]) (pairEntries i j s)
      (permutedBlocks (B := Q) σ₂ (π₂[x])) (permutedParameter (B := Q) σ₂ (pairEntries i j s))}
    (hpair : IsNormalizedValue (B := Q) realParameterSystem a σ₂ (π₂[x]) (pairEntries i j s) A₂)
    (hinj : Function.Injective A₂.val) :
    HasInjectiveNormalizedValue realParameterSystem a σ (π[x]) s := by
  obtain ⟨A, hA, hslice⟩ := exists_normalizedValue_with_pairSlice hij hex a x hx hπ hxParam s hpair
  refine ⟨A, hA, ?_⟩
  intro f g hfg
  apply standard_eq_of_eq_on_compact x hx s
  intro k
  let C := permutedShape Q σ₂
  let y (l : Fin C.length) := pairEntries i j x (σ₂⁻¹ l)
  have hy (l : Fin C.length) : (y l).rank = C.size l := pairRanks x hx (σ₂⁻¹ l)
  have hK := (HarishChandraPair.mem_coefficientIntertwiners.mp A₂.property).1
  have heq : A₂.val (pairSlice hij x hx s k f) = A₂.val (pairSlice hij x hx s k g) := by
    apply standard_eq_of_eq_on_compact y hy (permutedParameter (B := Q) σ₂ (pairEntries i j s))
    intro u
    let U : Matrix.unitaryGroup (Fin r) ℝ := ⟨u.val.val, u.2⟩
    have hU : Unitary.toUnits U = u.val := Units.ext rfl
    let k' : unitaryCompact ℝ N :=
      ⟨InductionStages.blockEmb (bound B hij) u.val,
        InductionStages.blockEmb_mem_unitaryCompact _ u.2⟩ * k
    have htranslate (w : inducedKFinite (π[x]) s) :
        inducedRep (π₂[x]) (pairEntries i j s) U (pairSlice hij x hx s k w) =
          pairSlice hij x hx s k' w := by
      apply Subtype.ext
      funext v
      rw [inducedRep_eval, hU]
      change InductionStages.slice (bound B hij) k.val w.val (v * u.val) =
        InductionStages.slice (bound B hij) (InductionStages.blockEmb (bound B hij) u.val * k.val)
          w.val v
      rw [InductionStages.slice_mul_apply, InductionStages.sliceFactor_of_mem_unitaryCompact u.2,
        one_mul]
    have htranslateA (w : inducedKFinite (π[x]) s) :
        (A₂.val (pairSlice hij x hx s k' w)).val 1 =
          (A₂.val (pairSlice hij x hx s k w)).val u.val := by
      rw [← htranslate w, hK, inducedRep_eval, one_mul, hU]
    rw [← htranslateA f, ← htranslateA g, ← hslice f k', ← hslice g k', hfg]
  have hs := congrArg (fun w : inducedKFinite (π₂[x]) (pairEntries i j s) => w.val 1) (hinj heq)
  change InductionStages.slice (bound B hij) k.val f.val 1 =
    InductionStages.slice (bound B hij) k.val g.val 1 at hs
  simpa only [InductionStages.slice_apply_one] using hs

end AdjacentIntegral

end Langlands.NormalizedIntertwining.Archimedean
