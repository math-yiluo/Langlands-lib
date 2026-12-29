import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLeviFactors
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLTransport

/-!
# Changes of coordinates and characters in Hilbert block models

The factors can have different groups, spaces and dimensions. The map on pure
tensors uses the specified isometries on the individual spaces.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.HilbertRepresentation.TensorRealization

open scoped _root_.InnerProductSpace

universe u v w x

variable {ι κ : Type x} [Fintype ι] [Fintype κ]
  {G : ι → Type u} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {G' : κ → Type u} [∀ j, Group (G' j)] [∀ j, TopologicalSpace (G' j)]
  {π : HilbertRepresentation.{max u x,w} (∀ i, G i)}
  {π' : HilbertRepresentation.{max u x,w} (∀ j, G' j)}
  {τ : ∀ i, HilbertRepresentation.{u,v} (G i)}
  {τ' : ∀ j, HilbertRepresentation.{u,v} (G' j)}
  (R : TensorRealization π τ) (p : ι ≃ κ)
  (U : ∀ i, (τ' (p i)).Space ≃ₗᵢ[ℂ] (τ i).Space)

/-- Pull the inputs of the pure tensor map back along a permutation and
individual unitary identifications of the factors. -/
def reindexMap : ContinuousMultilinearMap ℂ (fun j => (τ' j).Space) π.Space :=
  let L : ContinuousMultilinearMap ℂ (fun i => (τ' (p i)).Space) π.Space :=
    R.map.compContinuousLinearMap (fun i => (U i).toContinuousLinearEquiv.toContinuousLinearMap)
  { (MultilinearMap.domDomCongrLinearEquiv' ℂ ℂ (fun j => (τ' j).Space) π.Space p.symm).symm
      L.toMultilinearMap with
    cont := L.cont.comp (continuous_pi fun i => continuous_apply (p i)) }

omit [Fintype κ] in
theorem reindexMap_apply (y : ∀ j, (τ' j).Space) :
    R.reindexMap p U y = R.map (fun i => U i (y (p i))) := rfl

omit [Fintype κ] in
theorem range_reindexMap : Set.range (R.reindexMap p U) = Set.range R.map := by
  let E := (Equiv.piCongrLeft (fun j => (τ' j).Space) p).symm.trans
    (Equiv.piCongrRight (fun i => (U i).toEquiv))
  change Set.range (R.map ∘ E) = _
  exact E.surjective.range_comp R.map

/-- A product substitution and a product of scalar twists transport the
completed tensor realization whenever the actions transform accordingly. -/
def changeFactors (α : ∀ i, G' (p i) → G i) (χ : ∀ i, G' (p i) → ℂ)
    (T : π.Space ≃ₗᵢ[ℂ] π'.Space)
    (hT : ∀ g y, π'.action g (T y) =
      (∏ i, χ i (g (p i))) • T (π.action (fun i => α i (g (p i))) y))
    (hU : ∀ i g y, U i ((τ' (p i)).action g y) =
      χ i g • (τ i).action (α i g) (U i y)) :
    TensorRealization π' τ' where
  map := T.toContinuousLinearEquiv.toContinuousLinearMap.compContinuousMultilinearMap
    (R.reindexMap p U)
  map_action g y := by
    change π'.action g (T (R.map fun i => U i (y (p i)))) =
      T (R.map fun i => U i ((τ' (p i)).action (g (p i)) (y (p i))))
    rw [hT, R.map_action]
    simp only [hU, R.map.map_smul_univ, map_smul]
  inner_map y z := by
    change ⟪T (R.map fun i => U i (y (p i))), T (R.map fun i => U i (z (p i)))⟫_ℂ = _
    rw [T.inner_map_map, R.inner_map]
    simp only [LinearIsometryEquiv.inner_map_map]
    exact p.prod_comp (fun j => ⟪y j, z j⟫_ℂ)
  dense_span := by
    let L := T.toContinuousLinearEquiv.toContinuousLinearMap
    have hr : Set.range (L.compContinuousMultilinearMap (R.reindexMap p U)) =
        L '' Set.range (R.reindexMap p U) := (Set.range_comp L (R.reindexMap p U)).symm ▸ rfl
    rw [hr, range_reindexMap, show (L : π.Space → π'.Space) = (L : π.Space →ₗ[ℂ] π'.Space)
      from rfl, Submodule.span_image, Submodule.map_coe]
    exact T.surjective.denseRange.dense_image T.continuous R.dense_span

end Langlands.RealReductive.HilbertRepresentation.TensorRealization

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive

universe u v w x uM uN

variable {ι κ : Type x} [Fintype ι] [Fintype κ]
  {A : ι → Type u} {B : κ → Type u} {H J : Type u}
  [∀ k, Group (A k)] [∀ k, Group (B k)] [Group H] [Group J]
  [∀ k, TopologicalSpace (A k)] [∀ k, TopologicalSpace (B k)]
  [TopologicalSpace H] [TopologicalSpace J]
  {M : Type uM} {N : Type uN} [Group M] [Group N] [TopologicalSpace M] [TopologicalSpace N]
  {e : ((∀ i, A i) × H) ≃ₜ* M} {f : ((∀ j, B j) × J) ≃ₜ* N}
  {π : HilbertRepresentation.{uM,w} M} {π' : HilbertRepresentation.{uN,w} N}
  {τ : ∀ i, HilbertRepresentation.{u,v} (A i)} {σ : HilbertRepresentation.{u,v} H}
  {τ' : ∀ j, HilbertRepresentation.{u,v} (B j)} {σ' : HilbertRepresentation.{u,v} J}

/-- Change of Levi coordinates on a given block model. The substitutions and
scalar factors are specified separately on the blocks and the residual group.
The residual scalar allows an extra split central character. -/
theorem IsHilbertBlockModel.change (h : IsHilbertBlockModel A H e π τ σ)
    (p : ι ≃ κ) (α : ∀ i, B (p i) → A i) (β : J → H)
    (χ : ∀ i, B (p i) → ℂ) (η : J → ℂ)
    (T : π.Space ≃ₗᵢ[ℂ] π'.Space)
    (U : ∀ i, (τ' (p i)).Space ≃ₗᵢ[ℂ] (τ i).Space)
    (V : σ'.Space ≃ₗᵢ[ℂ] σ.Space)
    (hT : ∀ b r y, π'.action (f (b,r)) (T y) =
      (η r * ∏ i, χ i (b (p i))) • T (π.action (e (fun i => α i (b (p i)), β r)) y))
    (hU : ∀ i b y, U i ((τ' (p i)).action b y) =
      χ i b • (τ i).action (α i b) (U i y))
    (hV : ∀ r y, V (σ'.action r y) = η r • σ.action (β r) (V y)) :
    IsHilbertBlockModel B J f π' τ' σ' := by
  obtain ⟨R⟩ := h
  let a : ∀ o, LeviFactor B J (p.optionCongr o) → LeviFactor A H o
    | none => β
    | some i => α i
  let c : ∀ o, LeviFactor B J (p.optionCongr o) → ℂ
    | none => η
    | some i => χ i
  let W : ∀ o, (LeviFactor.rep B J τ' σ' (p.optionCongr o)).Space ≃ₗᵢ[ℂ]
      (LeviFactor.rep A H τ σ o).Space
    | none => V
    | some i => U i
  refine ⟨R.changeFactors (π' := leviPullback B J f π')
    (τ' := LeviFactor.rep B J τ' σ') p.optionCongr W a c T ?_ ?_⟩
  · intro g y
    rw [Fintype.prod_option]
    exact hT (fun j => g (some j)) (g none) y
  · intro o
    cases o with
    | none => exact hV
    | some i => exact hU i

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm

open Langlands.RealReductive ArchimedeanGLFactor
open scoped _root_.Matrix _root_.Matrix.Norms.Operator

universe w

variable {ι κ : Type} [Fintype ι] [Fintype κ] {F : Type} [RCLike F]
  {H J M N : Type} [Group H] [Group J] [Group M] [Group N]
  [TopologicalSpace H] [TopologicalSpace J] [TopologicalSpace M] [TopologicalSpace N]

/-- Pullback and multiplication by a continuous scalar character, on the
original space. -/
def pullbackWithCharacter (π : HilbertRepresentation.{0,w} M) (a : N →ₜ* M)
    (c : N →ₜ* ℂ) : HilbertRepresentation.{0,w} N where
  Space := π.Space
  action := {
    toFun := fun g => c g • π.action (a g)
    map_one' := by simp
    map_mul' := fun g h => by rw [map_mul, map_mul, map_mul, smul_mul_smul_comm] }
  continuous_action := by
    change Continuous fun x : N × π.Space => c x.1 • π.action (a x.1) x.2
    exact (c.continuous.comp continuous_fst).smul
      (π.continuous_action.comp ((a.continuous.comp continuous_fst).prodMk continuous_snd))

variable {n : κ → ℕ} (p : ι ≃ κ)
  (e : ((∀ i, GL (Fin (n (p i))) F) × H) ≃ₜ* M)
  (f : ((∀ j, GL (Fin (n j)) F) × J) ≃ₜ* N)
  (D : ∀ j, BlockChange F (n j)) (β : J →ₜ* H) (η : J →ₜ* ℂ)

/-- Permute and change the GL blocks and pull the residual action back along `β`. -/
def blockSubstitution : N →ₜ* M where
  toFun g := e (fun i => (D (p i)).α ((f.symm g).1 (p i)), β (f.symm g).2)
  map_one' := by
    rw [map_one f.symm, ← map_one e]
    apply congrArg e
    exact Prod.ext (funext fun i => map_one (D (p i)).α) (map_one β)
  map_mul' g h := by
    rw [map_mul f.symm, ← map_mul e]
    apply congrArg e
    exact Prod.ext (funext fun i => map_mul (D (p i)).α _ _) (map_mul β _ _)
  continuous_toFun := e.continuous.comp ((continuous_pi fun i =>
    (D (p i)).smooth.continuous.comp ((continuous_apply (p i)).comp f.symm.continuous.fst)).prodMk
      (β.continuous.comp f.symm.continuous.snd))

/-- Include the residual character alongside the GL characters. -/
def blockCharacter : N →ₜ* ℂ where
  toFun g := η (f.symm g).2 * ∏ i, (D (p i)).χ ((f.symm g).1 (p i))
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Finset.prod_mul_distrib]
    rw [mul_mul_mul_comm]
  continuous_toFun := (η.continuous.comp f.symm.continuous.snd).mul
    (continuous_finsetProd _ fun i _ => (D (p i)).smoothχ.continuous.comp
      ((continuous_apply (p i)).comp f.symm.continuous.fst))

/-- The changed action on the original Hilbert space, expressed in the second
Levi chart. -/
def changeLevi (π : HilbertRepresentation.{0,w} M) : HilbertRepresentation.{0,w} N :=
  pullbackWithCharacter π (blockSubstitution p e f D β) (blockCharacter p f D η)

omit [Fintype κ] in
theorem changeLevi_action (π : HilbertRepresentation.{0,w} M)
    (b : ∀ j, GL (Fin (n j)) F) (r : J) (y : π.Space) :
    (changeLevi p e f D β η π).action (f (b,r)) y =
      (η r * ∏ i, (D (p i)).χ (b (p i))) •
        π.action (e (fun i => (D (p i)).α (b (p i)), β r)) y := by
  change (η (f.symm (f (b,r))).2 * ∏ i, (D (p i)).χ ((f.symm (f (b,r))).1 (p i))) •
    π.action (e (fun i => (D (p i)).α ((f.symm (f (b,r))).1 (p i)),
      β (f.symm (f (b,r))).2)) y = _
  rw [f.symm_apply_apply]

theorem IsHilbertBlockModel.changeLevi
    {π : HilbertRepresentation.{0,w} M} {σ : HilbertRepresentation.{0,w} H}
    {τ : ∀ j, HilbertRepresentation.{0,w} (GL (Fin (n j)) F)}
    (h : IsHilbertBlockModel _ _ e π (fun i => τ (p i)) σ) :
    IsHilbertBlockModel _ _ f (changeLevi p e f D β η π) (fun j => (D j).change (τ j))
      (pullbackWithCharacter σ β η) := by
  refine h.change p (fun i => (D (p i)).α) β (fun i => (D (p i)).χ) η
    (LinearIsometryEquiv.refl ℂ π.Space) (fun i => LinearIsometryEquiv.refl ℂ (τ (p i)).Space)
    (LinearIsometryEquiv.refl ℂ σ.Space) ?_ (fun _ _ _ => rfl) (fun _ _ => rfl)
  exact changeLevi_action p e f D β η π

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm
