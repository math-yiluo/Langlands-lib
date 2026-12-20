import Langlands.Endoscopy.Classification.MultiplicativeActionStatement

/-!
# Change of the Weyl representative (KMSW, proof of Lemma 2.5.1)

Left translation of a section of the normalized induction by a lifted Levi element acts
on its values through the half character and the inducing representation. Hence
replacing the representative `ẇ` of a Weyl element by `d ẇ` (`d` in the Levi) changes
the unpaired translation part by `δ_P^{1/2}(d)⁻¹ · wπ(d)⁻¹`, the extension by `π(d)`, and
the paired self-intertwiner only by the scalar `δ_P^{1/2}(d)⁻¹`.
-/

namespace Langlands.Endoscopy.Classification

universe g r

namespace ParabolicModel
variable {G M : Type g} [Group G] [TopologicalSpace G]
    [Group M] [TopologicalSpace M] (A : ParabolicModel G M)
    {V : Type r} [AddCommGroup V] [Module ℂ V]

/-- The half character at the lift of a Levi element, as a unit. -/
abbrev halfAt (l : M) : ℂˣ := A.half.toMonoidHom (A.lift l)

/-- Covariance of a section of `I_P(τ)` under a lifted Levi element `l`:
`F(l g) = δ_P^{1/2}(l) τ(l) F(g)`. -/
theorem section_lift_mul {τ : Representation ℂ M V}
    (F : Langlands.Induction.SmoothFunctions A.P
      (Langlands.twist A.half.toMonoidHom (τ.comp A.project)))
    (l : M) (g : G) :
    F.1.1 ((A.lift l : G) * g) = ((A.halfAt l : ℂˣ) : ℂ) • τ l (F.1.1 g) := by
  have h := F.1.property (A.lift l) g
  have hs : A.project (A.lift l) = l := A.section_eq l
  calc F.1.1 ((A.lift l : G) * g)
      = Langlands.twist A.half.toMonoidHom (τ.comp A.project) (A.lift l) (F.1.1 g) := h
    _ = ((A.halfAt l : ℂˣ) : ℂ) • τ (A.project (A.lift l)) (F.1.1 g) := rfl
    _ = ((A.halfAt l : ℂˣ) : ℂ) • τ l (F.1.1 g) := by rw [hs]

/-- Translation by the inverse lift: `F(l⁻¹ g) = δ_P^{1/2}(l)⁻¹ τ(l)⁻¹ F(g)`. -/
theorem section_lift_inv_mul {τ : Representation ℂ M V}
    (F : Langlands.Induction.SmoothFunctions A.P
      (Langlands.twist A.half.toMonoidHom (τ.comp A.project)))
    (l : M) (g : G) :
    F.1.1 ((A.lift l : G)⁻¹ * g) = (((A.halfAt l)⁻¹ : ℂˣ) : ℂ) • τ l⁻¹ (F.1.1 g) := by
  have hl : ((A.lift l : G))⁻¹ = (A.lift l⁻¹ : G) := by
    rw [map_inv, Subgroup.coe_inv]
  have hh : A.halfAt l⁻¹ = (A.halfAt l)⁻¹ := by
    simp only [halfAt, map_inv]
  rw [hl, A.section_lift_mul F l⁻¹ g, hh]

/-- KMSW, change of representative, unpaired part: if `N'` is `N` followed by left
translation by `l⁻¹`, then on values `N'` is `δ_P^{1/2}(l)⁻¹ · τ(l)⁻¹ ∘ N`. -/
theorem translated_apply {X : Type*} {τ τ' : Representation ℂ M V}
    (N : X → Langlands.Induction.SmoothFunctions A.P
      (Langlands.twist A.half.toMonoidHom (τ.comp A.project)))
    (N' : X → Langlands.Induction.SmoothFunctions A.P
      (Langlands.twist A.half.toMonoidHom (τ'.comp A.project)))
    (l : M) (hN : ∀ f g, (N' f).1.1 g = (N f).1.1 ((A.lift l : G)⁻¹ * g)) (f : X) (g : G) :
    (N' f).1.1 g = (((A.halfAt l)⁻¹ : ℂˣ) : ℂ) • τ l⁻¹ ((N f).1.1 g) := by
  rw [hN f g, A.section_lift_inv_mul]

/-- KMSW, change of representative, paired part: composing the translated values with
`σ(l) ∘ E` for an intertwiner `E : τ → σ` gives `δ_P^{1/2}(l)⁻¹ · E`. -/
theorem paired_translate {τ σ : Representation ℂ M V} (E : τ.IntertwiningMap σ)
    (F : Langlands.Induction.SmoothFunctions A.P
      (Langlands.twist A.half.toMonoidHom (τ.comp A.project)))
    (l : M) (g : G) :
    σ l (E (F.1.1 ((A.lift l : G)⁻¹ * g))) = (((A.halfAt l)⁻¹ : ℂˣ) : ℂ) • E (F.1.1 g) := by
  rw [A.section_lift_inv_mul, map_smul, map_smul]
  congr 1
  rw [← Representation.IntertwiningMap.isIntertwining, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply]

variable [IsTopologicalGroup G] {A} {π : Representation ℂ M V}

/-- The paired self-intertwiner of an operator, on values: `E(N f (g))`. -/
theorem Operator.selfMap_apply {w : A.Lift} (T : Operator π w) (f) (g : G) :
    (T.selfMap f).1.1 g = T.extension.toLinearEquiv ((T.normalized f).1.1 g) := rfl

/-- KMSW, proof of Lemma 2.5.1: replacing the representative changes the paired
self-intertwiner by the scalar `δ_P^{1/2}(l)⁻¹`, when the normalized operator is
translated by `l⁻¹` and the extension is multiplied by `π(l)`. -/
theorem Operator.selfMap_change {w w' : A.Lift} (T : Operator π w) (T' : Operator π w')
    (l : M) (hN : ∀ f g, (T'.normalized f).1.1 g = (T.normalized f).1.1 ((A.lift l : G)⁻¹ * g))
    (hE : ∀ v, T'.extension.toLinearEquiv v = π l (T.extension.toLinearEquiv v))
    (f) (g : G) :
    (T'.selfMap f).1.1 g = (((A.halfAt l)⁻¹ : ℂˣ) : ℂ) • (T.selfMap f).1.1 g := by
  rw [T'.selfMap_apply, T.selfMap_apply, hN f g, hE]
  exact A.paired_translate T.extension.toIntertwiningMap (T.normalized f) l g

end ParabolicModel
end Langlands.Endoscopy.Classification
