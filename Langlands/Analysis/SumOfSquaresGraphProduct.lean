import Langlands.Analysis.SumOfSquaresResolvent

/-! # Product rule on a closed joint graph -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis.SumOfSquares

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] {D : Submodule ℂ H} (X : ι → D →ₗ[ℂ] D)

local notation "Field" => PiLp 2 (fun _ : ι => H)
local notation "Ambient" => WithLp 2 (H × Field)

variable (M : H →L[ℂ] H) (C : ι → H →L[ℂ] H)
    (hM : ∀ x : D, M (x : H) ∈ D)
    (hprod : ∀ (x : D) (i : ι),
      (X i ⟨M (x : H), hM x⟩ : H) = M (X i x : H) + C i (x : H))

/-- A bounded multiplier with bounded product-rule terms on the common domain acts on the
closed joint graph by the same product rule. -/
def weightedGraphVector (u : energySpace X) : energySpace X := by
  let F : Ambient → Ambient := fun z =>
    WithLp.toLp 2 (M z.fst, WithLp.toLp 2 (fun i => M (z.snd i) + C i z.fst))
  refine ⟨F u.val, ?_⟩
  let graph : Set Ambient := Set.range (fun x : D => (fromDomain X x).val)
  change F u.val ∈ closure graph
  have hfst : Continuous (fun z : Ambient => z.fst) := (WithLp.fstL 2 ℂ H Field).continuous
  have hsnd : Continuous (fun z : Ambient => z.snd) := (WithLp.sndL 2 ℂ H Field).continuous
  have hF : Continuous F :=
    (WithLp.prod_continuous_toLp 2 H Field).comp
      ((M.continuous.comp hfst).prodMk
        ((PiLp.continuous_toLp 2 (fun _ : ι => H)).comp
          (continuous_pi fun i =>
            (M.continuous.comp ((PiLp.continuous_apply 2 (fun _ : ι => H) i).comp hsnd)).add
              ((C i).continuous.comp hfst))))
  have hmaps : Set.MapsTo F graph graph := by
    rintro z ⟨x, rfl⟩
    refine ⟨⟨M (x : H), hM x⟩, (WithLp.ext_iff 2).mpr ?_⟩
    exact Prod.ext rfl ((WithLp.ext_iff 2).mpr (funext fun i => hprod x i))
  exact hmaps.closure hF u.property

@[simp] theorem inclusion_weightedGraphVector (u : energySpace X) :
    inclusion X (weightedGraphVector X M C hM hprod u) = M (inclusion X u) :=
  rfl

@[simp] theorem weakDerivative_weightedGraphVector (u : energySpace X) (i : ι) :
    weakDerivative X i (weightedGraphVector X M C hM hprod u) =
      M (weakDerivative X i u) + C i (inclusion X u) :=
  rfl

end Langlands.Analysis.SumOfSquares
