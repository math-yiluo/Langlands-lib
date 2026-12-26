import Langlands.Endoscopy.GenericIntertwining.ArchimedeanStableCharts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenLeviTempered

/-! # Levi subgroups of the full even orthogonal group and their outer orbits -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.HilbertRepresentation.TensorRealization

open scoped _root_.InnerProductSpace

universe u v w x

variable {ι : Type x} [Fintype ι] {G : ι → Type u} [∀ i, Group (G i)]
  [∀ i, TopologicalSpace (G i)]

/-- Transport of a tensor realization along an isometry onto a second representation that
intertwines it with the first one twisted by an automorphism of each factor. -/
def comapFactors {π π' : HilbertRepresentation.{max u x, w} (∀ i, G i)}
    {τ : ∀ i, HilbertRepresentation.{u, v} (G i)} (R : TensorRealization π τ)
    (γ : ∀ i, G i →* G i) (hγ : ∀ i, Continuous (γ i))
    (U : π.Space →L[ℂ] π'.Space) (hU : ∀ y z, ⟪U y, U z⟫_ℂ = ⟪y, z⟫_ℂ)
    (hs : Function.Surjective U)
    (hint : ∀ (g : ∀ i, G i) (y : π.Space),
      π'.action g (U y) = U (π.action (fun i => γ i (g i)) y)) :
    TensorRealization π' (fun i => (τ i).comap (γ i) (hγ i)) where
  map := U.compContinuousMultilinearMap R.map
  map_action g y := by
    change π'.action g (U (R.map y)) = U (R.map fun i => (τ i).action (γ i (g i)) (y i))
    rw [hint, R.map_action]
  inner_map y z := by
    change ⟪U (R.map y), U (R.map z)⟫_ℂ = _
    rw [hU, R.inner_map]
  dense_span := by
    have hr : Set.range (U.compContinuousMultilinearMap R.map) = U '' Set.range R.map :=
      (Set.range_comp U R.map).symm ▸ rfl
    rw [hr, show (U : π.Space → π'.Space) = (U : π.Space →ₗ[ℂ] π'.Space) from rfl,
      Submodule.span_image, Submodule.map_coe]
    exact hs.denseRange.dense_image U.continuous R.dense_span

end Langlands.RealReductive.HilbertRepresentation.TensorRealization

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive Langlands.Archimedean MeasureTheory
open Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel SplitBC
open Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor SmoothModel
open scoped _root_.InnerProductSpace

section Twist

universe u x uM w v

variable {ι : Type x} (A : ι → Type u) (H : Type u)
  [∀ k, Group (A k)] [Group H] [∀ k, TopologicalSpace (A k)] [TopologicalSpace H]
  {M : Type uM} [Group M] [TopologicalSpace M]

/-- The automorphism of the `Option`-indexed product acting by `β` on the residual factor. -/
def LeviFactor.residualHom (β : H →* H) : ∀ o, LeviFactor A H o →* LeviFactor A H o
  | none => β
  | some k => MonoidHom.id (A k)

theorem LeviFactor.continuous_residualHom (β : H →* H) (hβ : Continuous β) :
    ∀ o, Continuous (LeviFactor.residualHom A H β o)
  | none => hβ
  | some _ => continuous_id

variable {A H}

/-- **Twisting a Hilbert block model.** Suppose that `U` is an isometry of `π` onto `π'` with
`π' g ∘ U = U ∘ π (α g)`, and that along `e` the automorphism `α` acts by `β` on the residual
factor. Then a block model `τ, σ` of `π` gives the block model `τ, σ ∘ β` of `π'`. -/
theorem IsHilbertBlockModel.twist [Fintype ι] {e : ((∀ k, A k) × H) ≃ₜ* M}
    {π π' : HilbertRepresentation.{uM, w} M} {τ : ∀ k, HilbertRepresentation.{u, v} (A k)}
    {σ : HilbertRepresentation.{u, v} H} (hB : IsHilbertBlockModel A H e π τ σ)
    (α : M →* M) (β : H →* H) (hβ : Continuous β) (hαβ : ∀ p, α (e p) = e (p.1, β p.2))
    (U : π.Space →L[ℂ] π'.Space) (hU : ∀ y z, ⟪U y, U z⟫_ℂ = ⟪y, z⟫_ℂ)
    (hs : Function.Surjective U) (hint : ∀ g y, π'.action g (U y) = U (π.action (α g) y)) :
    IsHilbertBlockModel A H e π' τ (σ.comap β hβ) := by
  obtain ⟨R⟩ := hB
  have hρ : (fun o => (LeviFactor.rep A H τ σ o).comap (LeviFactor.residualHom A H β o)
      (LeviFactor.continuous_residualHom A H β hβ o)) = LeviFactor.rep A H τ (σ.comap β hβ) := by
    funext o
    cases o <;> rfl
  refine (congrArg (fun r => HilbertRepresentation.IsTensorProduct (leviPullback A H e π') r) hρ).mp
    ⟨R.comapFactors _ _ U hU hs fun g y => ?_⟩
  change π'.action (e (LeviFactor.optionEquiv A H g)) (U y) =
    U (π.action (e (LeviFactor.optionEquiv A H fun o => LeviFactor.residualHom A H β o (g o))) y)
  exact (hint _ (y : π.Space)).trans (congrArg (fun m => U (π.action m (y : π.Space))) (hαβ _))

end Twist

section Reflection

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

theorem middlePos_resCoord_mid :
    middlePos .sp c.widen (resCoord c (mid (m - c.last))) = mid m := by
  have := SplitBC.last_le c
  apply Fin.ext
  rw [LeviBlocks.middlePos_val, resCoord_val, val_mid, val_mid, EvenOrthogonal.Cuts.last_widen]
  omega

theorem middlePos_resCoord_mid' :
    middlePos .sp c.widen (resCoord c (mid' (m - c.last))) = mid' m := by
  have := SplitBC.last_le c
  apply Fin.ext
  rw [LeviBlocks.middlePos_val, resCoord_val, val_mid', val_mid', EvenOrthogonal.Cuts.last_widen]
  omega

theorem middlePos_resCoord_inj {y y' : Coord (m - c.last)} :
    middlePos .sp c.widen (resCoord c y) = middlePos .sp c.widen (resCoord c y') ↔ y = y' :=
  ⟨fun h => (resCoord c).injective (LeviBlocks.middlePos_injective c.widen h), fun h => h ▸ rfl⟩

/-- Both middle coordinates belong to the residual block of the widened cuts. -/
theorem cutLabel_mid_eq : cutLabel .sp c.widen (mid m) = cutLabel .sp c.widen (mid' m) := by
  rw [← middlePos_resCoord_mid c, ← middlePos_resCoord_mid' c, LeviBlocks.cutLabel_middlePos,
    LeviBlocks.cutLabel_middlePos]

variable (m) in
/-- The permutation of the middle reflection: the exchange of the two middle coordinates in the
split case, the identity in the definite case. -/
def midPerm (split : Bool) : Equiv.Perm (Coord m) :=
  if split then Equiv.swap (mid m) (mid' m) else 1

variable (m) in
/-- The signs of the middle reflection: trivial in the split case, `-1` on the second middle
coordinate in the definite case. -/
def midSign (K : Type*) [RCLike K] (split : Bool) : Coord m → Kˣ :=
  if split then 1 else fun y => if y = mid' m then -1 else 1

theorem reflection_eq_monomial (k : ℕ) (split : Bool) (K : Type*) [RCLike K] :
    reflection k split K = monomial (midPerm k split) (midSign k K split) := by
  cases split <;> rfl

theorem midPerm_of_ne (split : Bool) {p : Coord m} (h1 : p ≠ mid m) (h2 : p ≠ mid' m) :
    midPerm m split p = p := by
  cases split
  · rfl
  · exact Equiv.swap_apply_of_ne_of_ne h1 h2

theorem midSign_of_ne (K : Type*) [RCLike K] (split : Bool) {p : Coord m} (h2 : p ≠ mid' m) :
    midSign m K split p = 1 := by
  cases split
  · simp [midSign, h2]
  · rfl

theorem midPerm_cellPos (split : Bool) (y : Coord (m - c.last)) :
    midPerm m split (LeviBlocks.cellPos c.widen (.inr (.inl (resCoord c y)))) =
      LeviBlocks.cellPos c.widen (.inr (.inl (resCoord c (midPerm (m - c.last) split y)))) := by
  cases split
  · rfl
  · change Equiv.swap (mid m) (mid' m) (middlePos .sp c.widen (resCoord c y)) =
      middlePos .sp c.widen (resCoord c (Equiv.swap (mid (m - c.last)) (mid' (m - c.last)) y))
    rw [← middlePos_resCoord_mid c, ← middlePos_resCoord_mid' c]
    exact ((LeviBlocks.middlePos_injective c.widen).comp (resCoord c).injective).swap_apply _ _ _

theorem midSign_cellPos (K : Type*) [RCLike K] (split : Bool) (y : Coord (m - c.last)) :
    midSign m K split (LeviBlocks.cellPos c.widen (.inr (.inl (resCoord c y)))) =
      midSign (m - c.last) K split y := by
  cases split
  · change (if middlePos .sp c.widen (resCoord c y) = mid' m then -1 else 1) =
      (if y = mid' (m - c.last) then -1 else 1)
    rw [← middlePos_resCoord_mid' c]
    by_cases hy : y = mid' (m - c.last)
    · rw [hy]
      simp
    · have hy' := mt (middlePos_resCoord_inj c).mp hy
      simp only [hy, hy', ite_false]
  · rfl

theorem cellPos_inl_ne_mid (s : LeviBlocks.Cell c.widen) :
    LeviBlocks.cellPos c.widen (.inl s) ≠ mid m ∧ LeviBlocks.cellPos c.widen (.inl s) ≠ mid' m := by
  have hl := SplitBC.last_le c
  have hb := LeviBlocks.blockPos_lt_last (b := .sp) c.widen s.1 s.2
  rw [EvenOrthogonal.Cuts.last_widen] at hb
  constructor
  · intro he
    have := congrArg Fin.val he
    change (SplitBC.blockPos .sp c.widen s.1 s.2 : ℕ) = m at this
    omega
  · intro he
    have := congrArg Fin.val he
    change (SplitBC.blockPos .sp c.widen s.1 s.2 : ℕ) = m + 1 at this
    omega

theorem cellPos_inr_ne_mid (s : LeviBlocks.Cell c.widen) :
    LeviBlocks.cellPos c.widen (.inr (.inr s)) ≠ mid m ∧
      LeviBlocks.cellPos c.widen (.inr (.inr s)) ≠ mid' m := by
  have hl := SplitBC.last_le c
  have hb := LeviBlocks.blockPos_lt_last (b := .sp) c.widen s.1 s.2
  rw [EvenOrthogonal.Cuts.last_widen] at hb
  constructor
  · intro he
    have := congrArg Fin.val he
    change ((SplitBC.blockPos .sp c.widen s.1 s.2).rev : ℕ) = m at this
    rw [Fin.val_rev] at this
    simp only [size] at this
    omega
  · intro he
    have := congrArg Fin.val he
    change ((SplitBC.blockPos .sp c.widen s.1 s.2).rev : ℕ) = m + 1 at this
    rw [Fin.val_rev] at this
    simp only [size] at this
    omega

variable {K : Type*} [RCLike K]

/-- The middle reflection of `O_{2m+2}` is the block matrix with identity blocks and the middle
reflection of the residual group `O_{2(m - c.last) + 2}`. -/
theorem leviHom_reflection (split : Bool) :
    LeviBlocks.leviHom .sp c.widen K (1, resEquiv c K (reflection (m - c.last) split K)) =
      reflection m split K := by
  ext x y
  obtain ⟨u, rfl⟩ := LeviBlocks.cellPos_surjective c.widen x
  obtain ⟨v, rfl⟩ := LeviBlocks.cellPos_surjective c.widen y
  rw [LeviBlocks.leviHom_apply, reflection_eq_monomial m split K, monomial_apply]
  rcases v with t | z | t
  · obtain ⟨h1, h2⟩ := cellPos_inl_ne_mid c t
    rw [midPerm_of_ne split h1 h2, midSign_of_ne K split h2]
    simp only [(LeviBlocks.cellPos_injective c.widen).eq_iff, Units.val_one]
    rcases u with s | x | s
    · rw [LeviBlocks.coordMatrix_inl, LeviBlocks.cellMatrix_one, Matrix.one_apply]
      simp
    · simp [LeviBlocks.coordMatrix]
    · simp [LeviBlocks.coordMatrix]
  · obtain ⟨q, rfl⟩ := (resCoord c).surjective z
    rw [midPerm_cellPos c split q, midSign_cellPos c K split q]
    simp only [(LeviBlocks.cellPos_injective c.widen).eq_iff]
    rcases u with s | x | s
    · simp [LeviBlocks.coordMatrix]
    · obtain ⟨p, rfl⟩ := (resCoord c).surjective x
      rw [LeviBlocks.coordMatrix_mid, resEquiv_apply, Equiv.symm_apply_apply,
        Equiv.symm_apply_apply, reflection_eq_monomial (m - c.last) split K, monomial_apply]
      simp
    · simp [LeviBlocks.coordMatrix]
  · obtain ⟨h1, h2⟩ := cellPos_inr_ne_mid c t
    rw [midPerm_of_ne split h1 h2, midSign_of_ne K split h2]
    simp only [(LeviBlocks.cellPos_injective c.widen).eq_iff, Units.val_one]
    rcases u with s | x | s
    · simp [LeviBlocks.coordMatrix]
    · simp [LeviBlocks.coordMatrix]
    · rw [LeviBlocks.coordMatrix_inr, inv_one, LeviBlocks.cellMatrix_one, Matrix.one_apply]
      by_cases hst : s = t
      · subst hst
        simp
      · simp [hst, Ne.symm hst]

/-- Conjugation by the middle reflection acts on block matrices through the residual group. -/
theorem reflection_conj_leviHom (split : Bool) (a : c.widen.Blocks K)
    (h : GeneralLinear (size .sp (m - c.last + 1)) K) :
    reflection m split K * LeviBlocks.leviHom .sp c.widen K (a, resEquiv c K h) *
        (reflection m split K)⁻¹ =
      LeviBlocks.leviHom .sp c.widen K (a, resEquiv c K
        (reflection (m - c.last) split K * h * (reflection (m - c.last) split K)⁻¹)) := by
  rw [← leviHom_reflection c split, ← map_inv, ← map_mul, ← map_mul, Prod.inv_mk, Prod.mk_mul_mk,
    Prod.mk_mul_mk, inv_one, one_mul, mul_one, map_mul, map_mul, map_inv]

theorem continuous_epsilonTwist (k : ℕ) (split : Bool) (K : Type*) [RCLike K] :
    Continuous (epsilonTwist k split K) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

end Reflection

section Stable

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type*} [RCLike K] (split : Bool)
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : split = false → ∀ a : K, star a = a)

/-- The middle reflection lies in the ambient parabolic subgroup of every standard flag of the
widened cuts. -/
theorem even_stable_parabolic :
    (evenCharts m split K hp).ε ∈ ((evenRealized m split K hp).inclusion.ambient
      (specialFlag m split K hp (cutLabel .sp c.widen)
        (evenPerm_widen m split c)).pair).parabolicSubgroup :=
  stable_parabolic m split K (cutLabel .sp c.widen) (cutLabel_mid_eq c) hp
    (evenPerm_widen m split c)

/-- Conjugation by the middle reflection on `∏_k GL_{width k} × SO_{2(m - c.last) + 2}` fixes the
blocks and acts by the middle reflection of the residual group. -/
theorem leviCharts_τ_evenLeviEquiv (p : c.widen.Blocks K × evenSO (m - c.last) split K) :
    ((evenRealized m split K hp).leviCharts _ (even_stable_parabolic c split hp)).τ
        (evenLeviEquiv c split hp hreal p) =
      evenLeviEquiv c split hp hreal (p.1, epsilonTwist (m - c.last) split K p.2) := by
  apply Subtype.ext
  apply Subtype.ext
  exact reflection_conj_leviHom c split p.1 p.2

end Stable

section Outer

universe v w

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) {K : Type v} [RCLike K] (split : Bool)
  [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
  (hreal : split = false → ∀ a : K, star a = a)

section Component

variable {H G : Type*} [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]

/-- In a representation of a group with an open subgroup and a complementary involution `ε`,
moving `ε` past the action of the subgroup twists it by the involution `τ`. -/
theorem component_action_mul_ε (c : Component H G) (π : HilbertRepresentation G) (h : H)
    (y : π.Space) :
    π.action (c.inc h) (π.action c.ε y) = π.action c.ε (π.action (c.inc (c.τ h)) y) := by
  change (π.action (c.inc h) * π.action c.ε) y = (π.action c.ε * π.action (c.inc (c.τ h))) y
  rw [← map_mul, ← map_mul, c.mul_ε]

/-- The involution `ε` acts by an involution. -/
theorem component_action_ε_ε (c : Component H G) (π : HilbertRepresentation G)
    (y : π.Space) : π.action c.ε (π.action c.ε y) = y := by
  change (π.action c.ε * π.action c.ε) y = y
  rw [← map_mul, c.square, map_one]
  rfl

end Component

set_option quotPrecheck false in
local notation "P" =>
  (specialFlag m split K hp (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair
set_option quotPrecheck false in
local notation "C" => (evenRealized m split K hp).leviCharts P (even_stable_parabolic c split hp)
set_option quotPrecheck false in
local notation "β" => (epsilonTwist (m - c.last) split K).toMonoidHom

variable {c split hp}

theorem leviCharts_action_ε {π : HilbertRepresentation.{v, w}
      ((evenRealized m split K hp).fullLevi P (even_stable_parabolic c split hp))}
    (g : (P).leviSubgroup) (y : π.Space) :
    π.action ((C).inc g) (π.action (C).ε y) = π.action (C).ε (π.action ((C).inc ((C).τ g)) y) :=
  component_action_mul_ε (C) π g y

theorem leviCharts_action_ε_ε {π : HilbertRepresentation.{v, w}
      ((evenRealized m split K hp).fullLevi P (even_stable_parabolic c split hp))} (y : π.Space) :
    π.action (C).ε (π.action (C).ε y) = y :=
  component_action_ε_ε (C) π y

/-- **Outer twist of the restriction.** If the restriction to
`∏_k GL_{width k} × SO_{2(m - c.last) + 2}` of a unitary representation of the full Levi
subgroup has the block model `τ, σ`, then it also has the block model `τ, σ ∘ ε`, with `ε` the
middle reflection of the residual group. -/
theorem onSubgroup_outer {π : HilbertRepresentation.{v, w}
      ((evenRealized m split K hp).fullLevi P (even_stable_parabolic c split hp))}
    (hu : π.IsUnitary) {τ : ∀ k : c.widen.ends, HilbertRepresentation.{v, w}
      (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) K)}
    {σ : HilbertRepresentation.{v, w} (evenSO (m - c.last) split K)}
    (hB : IsHilbertBlockModel _ _ (evenLeviEquiv c split hp hreal) ((C).onSubgroup π) τ σ) :
    IsHilbertBlockModel _ _ (evenLeviEquiv c split hp hreal) ((C).onSubgroup π) τ
      (σ.comap β (continuous_epsilonTwist _ _ _)) :=
  hB.twist (C).τ.toMonoidHom β (continuous_epsilonTwist _ _ _)
    (leviCharts_τ_evenLeviEquiv c split hp hreal) (π.action (C).ε) (fun y z => hu _ y z)
    (fun y => ⟨π.action (C).ε y, leviCharts_action_ε_ε y⟩) leviCharts_action_ε

/-- **Outer twist of the constituents.** If the reflection exchanges two constituents `V` and
`W` of the restriction and `V` has the block model `τ, σ`, then `W` has the block model
`τ, σ ∘ ε`, with `ε` the middle reflection of the residual group. -/
theorem part_outer {π : HilbertRepresentation.{v, w}
      ((evenRealized m split K hp).fullLevi P (even_stable_parabolic c split hp))}
    (hu : π.IsUnitary) {V W : Submodule ℂ π.Space} (hV : (C).Constituent π V)
    (hW : (C).Constituent π W) (hVW : V.map (π.action (C).ε).toLinearMap = W)
    {τ : ∀ k : c.widen.ends, HilbertRepresentation.{v, w}
      (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) K)}
    {σ : HilbertRepresentation.{v, w} (evenSO (m - c.last) split K)}
    (hB : IsHilbertBlockModel _ _ (evenLeviEquiv c split hp hreal) ((C).part π hV) τ σ) :
    IsHilbertBlockModel _ _ (evenLeviEquiv c split hp hreal) ((C).part π hW) τ
      (σ.comap β (continuous_epsilonTwist _ _ _)) := by
  have hmem (x : V) : π.action (C).ε (x : π.Space) ∈ W := by
    rw [← hVW]
    exact Submodule.mem_map_of_mem x.property
  let U : ((C).part π hV).Space →L[ℂ] ((C).part π hW).Space :=
    ((π.action (C).ε).comp V.subtypeL).codRestrict W hmem
  refine hB.twist (C).τ.toMonoidHom β (continuous_epsilonTwist _ _ _)
    (leviCharts_τ_evenLeviEquiv c split hp hreal) U
    (fun y z => hu _ ((show V from y) : π.Space) ((show V from z) : π.Space)) ?_ ?_
  · intro w
    have hw : ((show W from w) : π.Space) ∈ V.map (π.action (C).ε).toLinearMap := by
      rw [hVW]
      exact (show W from w).property
    obtain ⟨x, hx, hxw⟩ := hw
    exact ⟨⟨x, hx⟩, Subtype.ext hxw⟩
  · intro g y
    exact Subtype.ext (leviCharts_action_ε g ((show V from y) : π.Space))

end Outer

section LeviCases

universe u v w d

variable {H : Type v} [Group H] [TopologicalSpace H] {G : Type w} [Group G] [TopologicalSpace G]
  {c : Component H G} [IsTopologicalGroup H] [IsTopologicalGroup G]
  {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {S : RealReductiveGroup A H} {R : RealReductiveGroup A G}

/-- **Component descent on a full Levi subgroup.** An irreducible tempered representation of the
full Levi subgroup of a reflection-stable parabolic pair either restricts irreducibly and
temperedly to the Levi subgroup of the pair, or its restriction is the sum of two irreducible
tempered constituents exchanged by the reflection. -/
theorem levi_tempered_cases (r : c.Realized S R) (P : ParabolicPair S)
    (hp : c.ε ∈ (r.inclusion.ambient P).parabolicSubgroup)
    (π : HilbertRepresentation.{w, d} (r.fullLevi P hp))
    [MeasurableSpace P.leviGroup.zeroGroup] [BorelSpace P.leviGroup.zeroGroup]
    [MeasurableSpace (r.fullLevi P hp)] [BorelSpace (r.fullLevi P hp)]
    {μ : Measure P.leviGroup.zeroGroup}
    (h : (r.leviCharts P hp).Tempered π P.leviGroup μ
      (R.maximalCompact.subgroupOf (r.fullLevi P hp))) (hi : π.IsIrreducible) :
    (((r.leviCharts P hp).onSubgroup π).IsIrreducible ∧
        IsTempered P.leviGroup ((r.leviCharts P hp).onSubgroup π) μ) ∨
      ∃ (V : Submodule ℂ π.Space) (hV : (r.leviCharts P hp).Constituent π V)
        (hW : (r.leviCharts P hp).Constituent π Vᗮ),
        V.map (π.action (r.leviCharts P hp).ε).toLinearMap = Vᗮ ∧
        Vᗮ.map (π.action (r.leviCharts P hp).ε).toLinearMap = V ∧
        ((r.leviCharts P hp).part π hV).IsIrreducible ∧
        IsTempered P.leviGroup ((r.leviCharts P hp).part π hV) μ ∧
        ((r.leviCharts P hp).part π hW).IsIrreducible ∧
        IsTempered P.leviGroup ((r.leviCharts P hp).part π hW) μ :=
  h.cases hi r.compact (r.levi_compact P hp)

end LeviCases

section FullReal

universe w

variable {m : ℕ} (c : EvenOrthogonal.Cuts m) (split : Bool)

set_option quotPrecheck false in
local notation "P₀" => (specialFlag m split ℝ (isPositive_ofStar_realMatrix _)
  (cutLabel .sp c.widen) (evenPerm_widen m split c)).pair
set_option quotPrecheck false in
local notation "L₀" => (evenRealized m split ℝ (isPositive_ofStar_realMatrix _)).fullLevi P₀
  (even_stable_parabolic c split (isPositive_ofStar_realMatrix _))
set_option quotPrecheck false in
local notation "C₀" => (evenRealized m split ℝ (isPositive_ofStar_realMatrix _)).leviCharts P₀
  (even_stable_parabolic c split (isPositive_ofStar_realMatrix _))
set_option quotPrecheck false in
local notation "e₀" =>
  evenLeviEquiv c split (isPositive_ofStar_realMatrix _) (fun _ a => star_trivial a)
set_option quotPrecheck false in
local notation "β₀" => (epsilonTwist (m - c.last) split ℝ).toMonoidHom

/-- **Tempered representations of real full orthogonal Levi subgroups.** Let `π` be an
irreducible representation of the standard Levi subgroup
`∏_k GL_{width k}(ℝ) × O_{2(m - c.last) + 2}` of real `O(m+1, m+1)` or `O(m+2, m)`, tempered
for a Haar measure on the zero group of the special orthogonal Levi subgroup. Either its
restriction to `∏_k GL_{width k}(ℝ) × SO_{2(m - c.last) + 2}`
is irreducible, with a block model `τ, σ` whose blocks are irreducible unitary tempered with bounded
Langlands parameters (under `TemperedGLParameterStatement`), whose residual factor `σ` is
irreducible unitary tempered and equivalent to its twist `σ ∘ ε` by the middle reflection, and with
the second block model `τ, σ ∘ ε`; or the restriction is the orthogonal sum of two constituents
`V` and `Vᗮ` exchanged by the middle reflection, with block models `τ, σ` and `τ, σ ∘ ε`, where the
blocks, `σ` and `σ ∘ ε` are irreducible unitary tempered and the blocks have bounded Langlands
parameters. -/
theorem fullReal_outer_cases (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0, w} L₀) (hπi : π.IsIrreducible)
    [MeasurableSpace (specialRealLevi m split c).zeroGroup]
    [BorelSpace (specialRealLevi m split c).zeroGroup]
    [MeasurableSpace L₀] [BorelSpace L₀]
    (μ : Measure (specialRealLevi m split c).zeroGroup) [μ.IsHaarMeasure]
    (hπ : (C₀).Tempered π (specialRealLevi m split c) μ
      ((IsometryModel.full (evenModel m split ℝ
        (isPositive_ofStar_realMatrix _))).maximalCompact.subgroupOf L₀)) :
    (((C₀).onSubgroup π).IsIrreducible ∧
      ∃ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
          (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℝ))
        (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) split ℝ)),
        IsHilbertBlockModel _ _ e₀ ((C₀).onSubgroup π) τ σ ∧
        IsHilbertBlockModel _ _ e₀ ((C₀).onSubgroup π) τ
          (σ.comap β₀ (continuous_epsilonTwist _ _ _)) ∧
        (∀ k, IsIrreducibleUnitaryTempered (glReal (c.widen.width k)) (τ k) ∧
          ∃ ds, IsRealHilbertParameter (τ k) ds ∧ IsBoundedReal ds) ∧
        IsIrreducibleUnitaryTempered (specialReal (m - c.last) split) σ ∧
        σ.IsEquivalent (σ.comap β₀ (continuous_epsilonTwist _ _ _))) ∨
    ∃ (V : Submodule ℂ π.Space) (hV : (C₀).Constituent π V) (hW : (C₀).Constituent π Vᗮ),
      V.map (π.action (C₀).ε).toLinearMap = Vᗮ ∧ Vᗮ.map (π.action (C₀).ε).toLinearMap = V ∧
      ∃ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
          (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℝ))
        (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) split ℝ)),
        IsHilbertBlockModel _ _ e₀ ((C₀).part π hV) τ σ ∧
        IsHilbertBlockModel _ _ e₀ ((C₀).part π hW) τ
          (σ.comap β₀ (continuous_epsilonTwist _ _ _)) ∧
        (∀ k, IsIrreducibleUnitaryTempered (glReal (c.widen.width k)) (τ k) ∧
          ∃ ds, IsRealHilbertParameter (τ k) ds ∧ IsBoundedReal ds) ∧
        IsIrreducibleUnitaryTempered (specialReal (m - c.last) split) σ ∧
        IsIrreducibleUnitaryTempered (specialReal (m - c.last) split)
          (σ.comap β₀ (continuous_epsilonTwist _ _ _)) := by
  have hc := levi_tempered_cases (evenRealized m split ℝ (isPositive_ofStar_realMatrix _)) P₀
      (even_stable_parabolic c split (isPositive_ofStar_realMatrix _)) π hπ hπi
  rcases hc with
    ⟨hirr, ht⟩ | ⟨V, hV, hW, h₁, h₂, iV, tV, iW, tW⟩
  · have hu : ((C₀).onSubgroup π).IsUnitary := fun g => hπ.1 _
    have hT := specialReal_exists_temperedBlocks c split hGL ((C₀).onSubgroup π) hu hirr μ ht
    obtain ⟨τ, hT⟩ := hT
    obtain ⟨σ, hT⟩ := hT
    obtain ⟨hB, hT⟩ := hT
    obtain ⟨hτ, hσ⟩ := hT
    have hB' := onSubgroup_outer (fun _ a => star_trivial a) hπ.1 hB
    refine Or.inl ⟨hirr, τ, σ, hB, hB', hτ, hσ, ?_⟩
    exact (IsHilbertBlockModel.isEquivalent _ _ hu hirr hB hB' (fun k => (hτ k).1.1) hσ.1
      (fun k => (hτ k).1.1) (fun g => hσ.1 _)).2
  · have huV := (C₀).part_unitary π hπ.1 hV
    have huW := (C₀).part_unitary π hπ.1 hW
    have hT := specialReal_exists_temperedBlocks c split hGL ((C₀).part π hV) huV iV μ tV
    obtain ⟨τ, hT⟩ := hT
    obtain ⟨σ, hT⟩ := hT
    obtain ⟨hB, hT⟩ := hT
    obtain ⟨hτ, hσ⟩ := hT
    have hB' := part_outer (fun _ a => star_trivial a) hπ.1 hV hW h₁ hB
    exact Or.inr ⟨V, hV, hW, h₁, h₂, τ, σ, hB, hB', hτ, hσ,
      (specialReal_blocks_of_isTempered c split hGL huW iW hB' μ tW).2⟩

end FullReal

section FullComplex

universe w

variable {m : ℕ} (c : EvenOrthogonal.Cuts m)

set_option quotPrecheck false in
local notation "P₀" => (specialFlag m true ℂ (isPositive_ofStar_complexMatrix _)
  (cutLabel .sp c.widen) (evenPerm_widen m true c)).pair
set_option quotPrecheck false in
local notation "L₀" => (evenRealized m true ℂ (isPositive_ofStar_complexMatrix _)).fullLevi P₀
  (even_stable_parabolic c true (isPositive_ofStar_complexMatrix _))
set_option quotPrecheck false in
local notation "C₀" => (evenRealized m true ℂ (isPositive_ofStar_complexMatrix _)).leviCharts P₀
  (even_stable_parabolic c true (isPositive_ofStar_complexMatrix _))
set_option quotPrecheck false in
local notation "e₀" =>
  evenLeviEquiv c true (isPositive_ofStar_complexMatrix _) (fun h => absurd h (by decide))
set_option quotPrecheck false in
local notation "β₀" => (epsilonTwist (m - c.last) true ℂ).toMonoidHom

/-- **Tempered representations of complex full orthogonal Levi subgroups.** The complex
counterpart of `fullReal_outer_cases`: for the standard Levi subgroup
`∏_k GL_{width k}(ℂ) × O_{2(m - c.last) + 2}(ℂ)` of complex `O_{2m+2}`, either the restriction to
`∏_k GL_{width k}(ℂ) × SO_{2(m - c.last) + 2}(ℂ)` is irreducible with block models `τ, σ` and
`τ, σ ∘ ε` and `σ` equivalent to `σ ∘ ε`, or it is the sum of two constituents exchanged by the
middle reflection, with block models `τ, σ` and `τ, σ ∘ ε`; in both cases the blocks are irreducible
unitary tempered with bounded Langlands parameters and the residual factors irreducible unitary
tempered. -/
theorem fullComplex_outer_cases (hGL : TemperedGLParameterStatement.{w})
    (π : HilbertRepresentation.{0, w} L₀) (hπi : π.IsIrreducible)
    [MeasurableSpace (specialComplexLevi m c).zeroGroup]
    [BorelSpace (specialComplexLevi m c).zeroGroup]
    [MeasurableSpace L₀] [BorelSpace L₀]
    (μ : Measure (specialComplexLevi m c).zeroGroup) [μ.IsHaarMeasure]
    (hπ : (C₀).Tempered π (specialComplexLevi m c) μ
      ((IsometryModel.full (evenModel m true ℂ
        (isPositive_ofStar_complexMatrix _))).maximalCompact.subgroupOf L₀)) :
    (((C₀).onSubgroup π).IsIrreducible ∧
      ∃ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
          (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ))
        (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) true ℂ)),
        IsHilbertBlockModel _ _ e₀ ((C₀).onSubgroup π) τ σ ∧
        IsHilbertBlockModel _ _ e₀ ((C₀).onSubgroup π) τ
          (σ.comap β₀ (continuous_epsilonTwist _ _ _)) ∧
        (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.widen.width k)) (τ k) ∧
          ∃ ds, IsComplexHilbertParameter (τ k) ds ∧ IsBoundedComplex ds) ∧
        IsIrreducibleUnitaryTempered (specialComplex (m - c.last)) σ ∧
        σ.IsEquivalent (σ.comap β₀ (continuous_epsilonTwist _ _ _))) ∨
    ∃ (V : Submodule ℂ π.Space) (hV : (C₀).Constituent π V) (hW : (C₀).Constituent π Vᗮ),
      V.map (π.action (C₀).ε).toLinearMap = Vᗮ ∧ Vᗮ.map (π.action (C₀).ε).toLinearMap = V ∧
      ∃ (τ : ∀ k : c.widen.ends, HilbertRepresentation.{0, w}
          (Matrix.GeneralLinearGroup (Fin (c.widen.width k)) ℂ))
        (σ : HilbertRepresentation.{0, w} (evenSO (m - c.last) true ℂ)),
        IsHilbertBlockModel _ _ e₀ ((C₀).part π hV) τ σ ∧
        IsHilbertBlockModel _ _ e₀ ((C₀).part π hW) τ
          (σ.comap β₀ (continuous_epsilonTwist _ _ _)) ∧
        (∀ k, IsIrreducibleUnitaryTempered (glComplex (c.widen.width k)) (τ k) ∧
          ∃ ds, IsComplexHilbertParameter (τ k) ds ∧ IsBoundedComplex ds) ∧
        IsIrreducibleUnitaryTempered (specialComplex (m - c.last)) σ ∧
        IsIrreducibleUnitaryTempered (specialComplex (m - c.last))
          (σ.comap β₀ (continuous_epsilonTwist _ _ _)) := by
  have hc := levi_tempered_cases (evenRealized m true ℂ (isPositive_ofStar_complexMatrix _)) P₀
      (even_stable_parabolic c true (isPositive_ofStar_complexMatrix _)) π hπ hπi
  rcases hc with
    ⟨hirr, ht⟩ | ⟨V, hV, hW, h₁, h₂, iV, tV, iW, tW⟩
  · have hu : ((C₀).onSubgroup π).IsUnitary := fun g => hπ.1 _
    have hT := specialComplex_exists_temperedBlocks c hGL ((C₀).onSubgroup π) hu hirr μ ht
    obtain ⟨τ, hT⟩ := hT
    obtain ⟨σ, hT⟩ := hT
    obtain ⟨hB, hT⟩ := hT
    obtain ⟨hτ, hσ⟩ := hT
    have hB' := onSubgroup_outer (fun h => absurd h (by decide)) hπ.1 hB
    refine Or.inl ⟨hirr, τ, σ, hB, hB', hτ, hσ, ?_⟩
    exact (IsHilbertBlockModel.isEquivalent _ _ hu hirr hB hB' (fun k => (hτ k).1.1) hσ.1
      (fun k => (hτ k).1.1) (fun g => hσ.1 _)).2
  · have huV := (C₀).part_unitary π hπ.1 hV
    have huW := (C₀).part_unitary π hπ.1 hW
    have hT := specialComplex_exists_temperedBlocks c hGL ((C₀).part π hV) huV iV μ tV
    obtain ⟨τ, hT⟩ := hT
    obtain ⟨σ, hT⟩ := hT
    obtain ⟨hB, hT⟩ := hT
    obtain ⟨hτ, hσ⟩ := hT
    have hB' := part_outer (fun h => absurd h (by decide)) hπ.1 hV hW h₁ hB
    exact Or.inr ⟨V, hV, hW, h₁, h₂, τ, σ, hB, hB', hτ, hσ,
      (specialComplex_blocks_of_isTempered c hGL huW iW hB' μ tW).2⟩

end FullComplex

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
