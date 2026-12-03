import Langlands.Representation.Induction.SmoothSplitQuotient

/-! # Smooth induction and inflation along an open quotient -/

noncomputable section

namespace Langlands.Induction

universe uR uG uL uV

variable {R : Type uR} [CommRing R] {V : Type uV} [AddCommGroup V] [Module R V]
  {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {L : Type uL} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  (π : L →* G) (hπ : Function.Surjective π) (H : Subgroup G) (σ : Representation R H V)

private def quotientInducedValue
    (f : SmoothFunctions (H.comap π) (σ.comp (π.subgroupComap H))) (g : G) : V :=
  eval _ _ f (hπ g).choose

omit [TopologicalSpace G] [IsTopologicalGroup G] [IsTopologicalGroup L] in
private theorem quotientInducedValue_apply
    (f : SmoothFunctions (H.comap π) (σ.comp (π.subgroupComap H))) (l : L) :
    quotientInducedValue π hπ H σ f (π l) = eval _ _ f l := by
  let x := (hπ (π l)).choose
  have hx : π x = π l := (hπ (π l)).choose_spec
  let a : H.comap π := ⟨x * l⁻¹, by
    change π (x * l⁻¹) ∈ H
    rw [map_mul, map_inv, hx, mul_inv_cancel]
    exact H.one_mem⟩
  have ha : π.subgroupComap H a = 1 := by
    apply Subtype.ext
    change π (x * l⁻¹) = 1
    rw [map_mul, map_inv, hx, mul_inv_cancel]
  have hf := f.1.property a l
  change eval _ _ f (x * l⁻¹ * l) = σ (π.subgroupComap H a) (eval _ _ f l) at hf
  rwa [inv_mul_cancel_right, ha, map_one, Module.End.one_apply] at hf

/-- Descend a smooth induced function along an open surjective homomorphism
when its inducing action is pulled back from the target. -/
def smoothQuotientInductionDescend (ho : IsOpenMap π)
    (f : SmoothFunctions (H.comap π) (σ.comp (π.subgroupComap H))) : SmoothFunctions H σ := by
  let K := Classical.choose f.property
  have hK := Classical.choose_spec f.property
  let K' : OpenSubgroup G := ⟨K.toSubgroup.map π, ho _ K.isOpen⟩
  refine smoothFunctionOf H σ (quotientInducedValue π hπ H σ f) ?_ K' ?_
  · intro p g
    obtain ⟨l, rfl⟩ := hπ g
    obtain ⟨q, hq⟩ := hπ p.val
    let q' : H.comap π := ⟨q, by
      change π q ∈ H
      rw [hq]
      exact p.property⟩
    have hq' : π.subgroupComap H q' = p := Subtype.ext hq
    rw [← hq, ← map_mul, quotientInducedValue_apply, quotientInducedValue_apply]
    exact (f.1.property q' l).trans (congrArg (fun y : H => σ y (eval _ _ f l)) hq')
  · intro y g
    obtain ⟨l, rfl⟩ := hπ g
    obtain ⟨k, hk, hky⟩ := y.property
    rw [← hky, ← map_mul, quotientInducedValue_apply, quotientInducedValue_apply]
    exact congrArg (fun t : EquivariantFunctions (H.comap π) (σ.comp (π.subgroupComap H)) =>
      t.1 l) (hK ⟨k, hk⟩)

omit [IsTopologicalGroup G] [IsTopologicalGroup L] in
@[simp]
theorem smoothQuotientInductionDescend_eval (ho : IsOpenMap π)
    (f : SmoothFunctions (H.comap π) (σ.comp (π.subgroupComap H))) (l : L) :
    eval H σ (smoothQuotientInductionDescend π hπ H σ ho f) (π l) = eval _ _ f l :=
  quotientInducedValue_apply π hπ H σ f l

/-- Pullback identifies inflated smooth induction with smooth induction on
the source from the preimage subgroup. -/
def smoothQuotientInductionEquiv (hc : Continuous π) (ho : IsOpenMap π) :
    Representation.Equiv ((smoothInduced H σ).comp π)
      (smoothInduced (H.comap π) (σ.comp (π.subgroupComap H))) where
  toLinearMap :=
    { toFun := smoothSplitQuotientRestrict π hc H σ
      map_add' f g := by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        rfl
      map_smul' c f := by
        apply Subtype.ext
        apply Subtype.ext
        funext x
        rfl }
  invFun := smoothQuotientInductionDescend π hπ H σ ho
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨l, rfl⟩ := hπ g
    exact smoothQuotientInductionDescend_eval π hπ H σ ho _ l
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    funext l
    exact smoothQuotientInductionDescend_eval π hπ H σ ho _ l
  isIntertwining' l := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply Subtype.ext
    funext x
    change eval H σ f (π x * π l) = eval H σ f (π (x * l))
    rw [map_mul]

@[simp]
theorem smoothQuotientInductionEquiv_eval (hc : Continuous π) (ho : IsOpenMap π)
    (f : SmoothFunctions H σ) (l : L) :
    eval _ _ (smoothQuotientInductionEquiv π hπ H σ hc ho f) l = eval H σ f (π l) :=
  rfl

end Langlands.Induction
