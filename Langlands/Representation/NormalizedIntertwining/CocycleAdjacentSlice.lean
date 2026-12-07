import Langlands.Representation.NormalizedIntertwining.CocycleAdjacentSwapTensor
import Langlands.Representation.Tensor.ProductFunctionals

/-! # Restriction to one merged Levi factor -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4200000

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis MeasureTheory Parabolic RankinSelberg
open scoped TensorProduct

universe uF uV uI

section Tensor

variable {ι : Type uI} [DecidableEq ι]
  {V W : ι → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
  [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]

private abbrev Outside (V : ι → Type*) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (m : ι) :=
  PiTensorProduct ℂ (fun a : ({m}ᶜ : Set ι) => V a)

private def slotContraction (m : ι) (α : Module.Dual ℂ (Outside V m)) :
    PiTensorProduct ℂ V →ₗ[ℂ] V m :=
  FiniteTensor.contractRight α ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap ∘ₗ
    (PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V m).toLinearMap

private theorem slotContraction_tprod (m : ι) (α : Module.Dual ℂ (Outside V m))
    (x : ∀ a, V a) :
    slotContraction m α (PiTensorProduct.tprod ℂ x) =
      α (PiTensorProduct.tprod ℂ (fun a : ({m}ᶜ : Set ι) => x a)) • x m := by
  simp [slotContraction]
  rfl

private def slotContractionAlong (m : ι) (α : Module.Dual ℂ (Outside W m))
    (L : ∀ a : ({m}ᶜ : Set ι), V a →ₗ[ℂ] W a) : PiTensorProduct ℂ V →ₗ[ℂ] V m :=
  slotContraction m (α.comp (PiTensorProduct.map L))

private theorem slotContraction_map (m : ι) (α : Module.Dual ℂ (Outside W m))
    (M : ∀ a, V a →ₗ[ℂ] W a) (L : ∀ a : ({m}ᶜ : Set ι), V a →ₗ[ℂ] W a)
    (hML : (fun a : ({m}ᶜ : Set ι) => M a) = L) (x : PiTensorProduct ℂ V) :
    slotContraction m α (PiTensorProduct.map M x) =
      M m (slotContractionAlong m α L x) := by
  subst L
  have h : (slotContraction m α).comp (PiTensorProduct.map M) =
      (M m).comp (slotContractionAlong m α (fun a => M a)) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    simp only [slotContractionAlong, LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
      PiTensorProduct.map_tprod, slotContraction_tprod, map_smul]
  exact DFunLike.congr_fun h x

private theorem slotContraction_separates (m : ι) (x : PiTensorProduct ℂ V)
    (hx : ∀ α : Module.Dual ℂ (Outside V m), slotContraction m α x = 0) : x = 0 := by
  let e := (PiTensorProduct.equivPiTensorComplSingletonTensor ℂ V m).trans
    (TensorProduct.comm ℂ _ _)
  apply e.injective
  rw [map_zero]
  exact FiniteTensor.eq_zero_of_contractRight _ hx

end Tensor

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} (B : BlockShape N) {i j : Fin B.length} (hij : i.val + 1 = j.val)
  (π : Blocks.{uF, uV} T B) (s : Fin B.length → ℂ)

private theorem adjacentSliceBound (hij : i.val + 1 = j.val) : i.val + 1 < B.length :=
  Eq.mp (congrArg (· < B.length) hij.symm) j.isLt

local notation "bound" => (adjacentSliceBound B hij)
local notation "D" => B.adjacentMerge i.val bound
local notation "m" => B.adjacentMergeIndex i.val bound
local notation "S" => B.adjacentRefinement i.val bound
local notation "A" => adjacentTensorFactors B i.val bound π s
local notation "d" => B.size i + B.size j
local notation "Q" => Shahidi.twoBlocks (B.size i) (B.size j) (B.positive i) (B.positive j)
local notation "ρ" => adjacentPairBlocks B hij π
local notation "z" => adjacentPairParameter B hij s
local notation "E" => adjacentMergedBlockEquiv (F := F) B hij

/-- Include the standard two-block group in its factor of the merged Levi. -/
def adjacentPairLeviPoint : GeneralLinear (d) F.Carrier →* (D).Levi F.Carrier :=
  (MonoidHom.mulSingle (fun a : Fin (D).length => GeneralLinear ((D).size a) F.Carrier) m).comp
    (E).symm.toMonoidHom

/-- The embedding of the merged factor into the ambient general linear group. -/
abbrev adjacentPairEmbedding : GeneralLinear (d) F.Carrier →* GeneralLinear N F.Carrier :=
  ((D).leviEmbedding F.Carrier).comp (adjacentPairLeviPoint (F := F) B hij)

local notation "refinedLabel" => B.adjacentBlockEquiv i.val bound

/-- Linear functionals on the inducing tensor in the other factors. -/
abbrev AdjacentOutsideDual :=
  Module.Dual ℂ (Outside (fun a => ((A a).obj : Type uV)) m)

/-- Linear functionals on the inducing tensor in the other factors, with
carriers taken from the inducing blocks before the unramified twists. -/
abbrev AdjacentCompactOutsideDual :=
  Module.Dual ℂ (Outside (fun a => PiTensorProduct ℂ
    (fun b : Fin (S a).length => (π (refinedLabel ⟨a, b⟩) : Type uV))) m)

/-- The functional on the outside factors at a given parameter. -/
def adjacentOutsideDualAt (α : AdjacentCompactOutsideDual B hij π) :
    AdjacentOutsideDual B hij π s :=
  α

/-- Regroup the ambient value, contract its outside factors, and transport
the merged value to the standard two-block tensor. -/
def adjacentPairSliceValue (α : AdjacentOutsideDual B hij π s) :
    BlockTensor T B π →ₗ[ℂ] BlockTensor T (Q) (ρ) :=
  (adjacentMergedValueEquiv B hij π s).symm.toLinearMap ∘ₗ
    slotContraction m α ∘ₗ (adjacentTensorRegroup B i.val bound π s).toLinearEquiv.toLinearMap

/-- A pure ambient tensor contracts to the merged value times the outside functional. -/
theorem adjacentPairSliceValue_tprod (α : AdjacentCompactOutsideDual B hij π)
    (v : ∀ b, π b) :
    adjacentPairSliceValue B hij π s (adjacentOutsideDualAt B hij π s α)
      (PiTensorProduct.tprod ℂ v) =
      α (PiTensorProduct.tprod ℂ (fun a : ({m}ᶜ : Set (Fin (D).length)) =>
        PiTensorProduct.tprod ℂ (fun b : Fin (S a).length => v (refinedLabel ⟨a, b⟩)))) •
      (adjacentMergedValueEquiv B hij π s).symm
        (PiTensorProduct.tprod ℂ (fun b : Fin (S m).length => v (refinedLabel ⟨m, b⟩))) := by
  let R := adjacentTensorRegroup B i.val bound π s
  let β := adjacentOutsideDualAt B hij π s α
  let K := slotContraction (V := fun a => ((A a).obj : Type uV)) m β
  let V := (adjacentMergedValueEquiv B hij π s).symm
  let w (a : Fin (D).length) : ((A a).obj : Type uV) :=
    PiTensorProduct.tprod ℂ (fun b : Fin (S a).length => v (refinedLabel ⟨a, b⟩))
  change V (K (R (PiTensorProduct.tprod ℂ v))) = _
  have hr : R (PiTensorProduct.tprod ℂ v) = PiTensorProduct.tprod ℂ w :=
    adjacentTensorRegroup_tprod B hij π s v
  calc
    V (K (R (PiTensorProduct.tprod ℂ v))) = V (K (PiTensorProduct.tprod ℂ w)) :=
      congrArg (fun y => V (K y)) hr
    _ = V (β (PiTensorProduct.tprod ℂ (fun a : ({m}ᶜ : Set (Fin (D).length)) => w a)) • w m) :=
      congrArg V (slotContraction_tprod m β w)
    _ = _ := V.map_smul _ _

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 350000 in
/-- The value contraction on the compact chart is independent of the block parameters. -/
theorem adjacentPairSliceValue_congr (s' : Fin B.length → ℂ)
    (α : AdjacentCompactOutsideDual B hij π) :
    adjacentPairSliceValue B hij π s (adjacentOutsideDualAt B hij π s α) =
      adjacentPairSliceValue B hij π s' (adjacentOutsideDualAt B hij π s' α) := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  have hl := adjacentPairSliceValue_tprod B hij π s α v
  have hr := adjacentPairSliceValue_tprod B hij π s' α v
  have he := congrArg (fun w : BlockTensor T (Q) (ρ) => α (PiTensorProduct.tprod ℂ
    (fun a : ({m}ᶜ : Set (Fin (D).length)) =>
      PiTensorProduct.tprod ℂ (fun b : Fin (S a).length => v (refinedLabel ⟨a, b⟩)))) • w)
    (adjacentMergedValueEquiv_symm_tprod_congr B hij π s s' v)
  exact hl.trans (he.trans hr.symm)

local notation "V₁" => (fun a => RefinedInductionTensor.BlockFunctions F T D S A a)

private def adjacentOutsideEval (a : ({m}ᶜ : Set (Fin (D).length))) :
    (V₁) a →ₗ[ℂ] ((A a).obj : Type uV) :=
  adjacentBlockEvalLinear B i.val bound π s a 1

private def adjacentSliceTensor (α : AdjacentOutsideDual B hij π s)
    (x : PiTensorProduct ℂ (V₁)) : (V₁) m :=
  slotContractionAlong (V := V₁) (W := fun a => ((A a).obj : Type uV)) m α
    (adjacentOutsideEval B hij π s) x

set_option maxHeartbeats 500000 in
/-- At an ambient point, contract the outside values at their identities to
obtain a section of the standard two-block induction. -/
def adjacentPairSlice (α : AdjacentOutsideDual B hij π s) (g : GeneralLinear N F.Carrier)
    (f : induced T B π s) : induced T (Q) (ρ) (z) :=
  (adjacentMergedInducedEquiv B hij π s).symm
    (adjacentSliceTensor B hij π s α
      (adjacentTensorStagesEval B i.val bound π s f g))

private theorem mergedEval_symm (x : (V₁) m) (h : GeneralLinear d F.Carrier) :
    inducedEval (T := T) (B := Q) (π := ρ) (s := z)
        ((adjacentMergedInducedEquiv B hij π s).symm x) h =
      (adjacentMergedValueEquiv B hij π s).symm
        (adjacentBlockEval B i.val bound π s m x ((E).symm h)) := by
  let := T.topology
  let H := adjacentMergedInducedEquiv B hij π s
  let V := adjacentMergedValueEquiv B hij π s
  let a := (E).symm h
  let f₂ := H.symm x
  let ev (b : GeneralLinear d F.Carrier) :=
    inducedEval (T := T) (B := Q) (π := ρ) (s := z) f₂ b
  let el (v : (V₁) m) := adjacentBlockEval B i.val bound π s m v a
  have he := adjacentMergedInducedEquiv_eval B hij π s f₂ a
  change el (H f₂) = V (ev (E a)) at he
  have hl := congrArg el (H.apply_symm_apply x)
  have hr := congrArg (fun b => V (ev b)) ((E).apply_symm_apply h)
  exact ((congrArg (fun y : ((A m).obj : Type uV) => V.symm y)
    (hl.symm.trans (he.trans hr))).trans (V.symm_apply_apply (ev h))).symm

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1050000 in
/-- Evaluation of the restricted section is contraction of the ambient value
on the embedded pair, with the inverse outer half-modulus. -/
theorem adjacentPairSlice_eval (α : AdjacentOutsideDual B hij π s)
    (g : GeneralLinear N F.Carrier) (f : induced T B π s) (h : GeneralLinear (d) F.Carrier) :
    inducedEval (T := T) (B := Q) (π := ρ) (s := z) (adjacentPairSlice B hij π s α g f) h =
      (T.leviHalfModulus D (adjacentPairLeviPoint B hij h) : ℂ)⁻¹ •
        adjacentPairSliceValue B hij π s α
          (inducedEval (T := T) (B := B) (π := π) (s := s) f
            (adjacentPairEmbedding B hij h * g)) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup N
  let := T.leviTopologicalGroup D
  let l := adjacentPairLeviPoint B hij h
  let x : PiTensorProduct ℂ (V₁) := adjacentTensorStagesEval B i.val bound π s f g
  let M (a : Fin (D).length) : (V₁) a →ₗ[ℂ] ((A a).obj : Type uV) :=
    adjacentBlockEvalLinear B i.val bound π s a (l a)
  let L := adjacentOutsideEval B hij π s
  let u := adjacentSliceTensor B hij π s α x
  let y := PiTensorProduct.map M x
  let K := slotContraction (V := fun a => ((A a).obj : Type uV)) m α
  let V := adjacentMergedValueEquiv B hij π s
  let v := inducedEval (T := T) (B := B) (π := π) (s := s) f
    (adjacentPairEmbedding B hij h * g)
  have hstage := adjacentTensorStages_inner_eval_map B i.val bound π s f g l
  change adjacentTensorRegroup B i.val bound π s
      ((T.leviHalfModulus D l : ℂ)⁻¹ • v) = y at hstage
  have hcomp := congrArg (fun b => V.symm (K b)) hstage
  change adjacentPairSliceValue B hij π s α ((T.leviHalfModulus D l : ℂ)⁻¹ • v) =
    V.symm (K y) at hcomp
  have hother (a : ({m}ᶜ : Set (Fin (D).length))) : M a = L a := by
    have ha : (a : Fin (D).length) ≠ m := a.property
    have hl : l a = 1 := Function.update_of_ne ha _ _
    dsimp only [M, L, adjacentOutsideEval]
    exact congrArg (adjacentBlockEvalLinear B i.val bound π s a) hl
  have hslot := slotContraction_map (V := V₁) (W := fun a => ((A a).obj : Type uV)) m α
    M L (funext hother) x
  have hslot' : K y = M m u := by
    dsimp only [u, adjacentSliceTensor]
    exact hslot
  have hcontract := congrArg (fun b : ((A m).obj : Type uV) => V.symm b) hslot'
  have hm : l m = (E).symm h := Function.update_self _ _ _
  have harg := congrArg (fun a => V.symm (adjacentBlockEval B i.val bound π s m u a)) hm
  have hv := harg.trans (mergedEval_symm B hij π s u h).symm
  have hmid := hcontract.trans hv
  have heval := hcomp.trans hmid
  have hsmul := (adjacentPairSliceValue B hij π s α).map_smul
    (T.leviHalfModulus D l : ℂ)⁻¹ v
  have hresult := heval.symm.trans hsmul
  have hs : adjacentPairSlice B hij π s α g f =
      (adjacentMergedInducedEquiv B hij π s).symm u := by
    dsimp only [adjacentPairSlice, u, x]
  have hh := congrArg (fun f' => inducedEval (T := T) (B := Q) (π := ρ) (s := z) f' h) hs
  refine hh.trans ?_
  exact hresult

/-- The contracted values detect zero in the ambient inducing tensor. -/
theorem adjacentPairSliceValue_separates (v : BlockTensor T B π)
    (hv : ∀ α : AdjacentOutsideDual B hij π s, adjacentPairSliceValue B hij π s α v = 0) :
    v = 0 := by
  let R := adjacentTensorRegroup B i.val bound π s
  let V := adjacentMergedValueEquiv B hij π s
  have hc (α : AdjacentOutsideDual B hij π s) : slotContraction m α (R v) = 0 := by
    have h := hv α
    change V.symm (slotContraction m α (R v)) = 0 at h
    exact V.symm.injective (h.trans V.symm.map_zero.symm)
  have hz := slotContraction_separates m (R v) hc
  exact R.toLinearEquiv.injective (hz.trans R.toLinearEquiv.map_zero.symm)

section Evaluation

variable {r : ℕ} {C : BlockShape r} {η : Blocks.{uF, uV} T C} {a : Fin C.length → ℂ}

private theorem inducedEval_smul' (c : ℂ) (v : induced T C η a)
    (g : GeneralLinear r F.Carrier) :
    inducedEval (T := T) (B := C) (π := η) (s := a) (c • v) g =
      c • inducedEval (T := T) (B := C) (π := η) (s := a) v g := rfl

private theorem inducedEval_translate (v : induced T C η a) (h g : GeneralLinear r F.Carrier) :
    letI := T.topology
    inducedEval (T := T) (B := C) (π := η) (s := a)
        ((induced T C η a).representation g v) h =
      inducedEval (T := T) (B := C) (π := η) (s := a) v (h * g) := rfl

private theorem induced_eval_ext {v w : induced T C η a}
    (h : ∀ g, inducedEval (T := T) (B := C) (π := η) (s := a) v g =
      inducedEval (T := T) (B := C) (π := η) (s := a) w g) : v = w := by
  apply Subtype.ext
  apply Subtype.ext
  exact funext h

end Evaluation

/-- The outer half-modulus restricted to the embedded two-block group. -/
def adjacentPairHalfModulus : GeneralLinear d F.Carrier →* ℂˣ :=
  (T.leviHalfModulus D).comp (adjacentPairLeviPoint B hij)

set_option backward.isDefEq.respectTransparency.types true in
/-- Moving the ambient base point by an element of the pair acts by right
translation on the sliced section, with the outer half-modulus. -/
theorem adjacentPairSlice_translate (α : AdjacentOutsideDual B hij π s)
    (f : induced T B π s) (g : GeneralLinear N F.Carrier) (h : GeneralLinear d F.Carrier) :
    letI := T.topology
    (adjacentPairHalfModulus (T := T) B hij h : ℂ)⁻¹ •
        adjacentPairSlice B hij π s α (adjacentPairEmbedding B hij h * g) f =
      (induced T (Q) (ρ) (z)).representation h (adjacentPairSlice B hij π s α g f) := by
  let := T.topology
  let e := adjacentPairEmbedding (F := F) B hij
  let c := adjacentPairHalfModulus (T := T) B hij
  let slab (g' : GeneralLinear N F.Carrier) := adjacentPairSlice B hij π s α g' f
  let v (k : GeneralLinear N F.Carrier) :=
    adjacentPairSliceValue B hij π s α (inducedEval (T := T) (B := B) (π := π) (s := s) f k)
  apply induced_eval_ext (T := T) (C := Q) (η := ρ) (a := z)
  intro k
  have hl := inducedEval_smul' (T := T) (C := Q) (η := ρ) (a := z)
    (c h : ℂ)⁻¹ (slab (e h * g)) k
  have hs₁ := adjacentPairSlice_eval B hij π s α (e h * g) f k
  change inducedEval (T := T) (B := Q) (π := ρ) (s := z) (slab (e h * g)) k =
    (c k : ℂ)⁻¹ • v (e k * (e h * g)) at hs₁
  have hs₂ := adjacentPairSlice_eval B hij π s α g f (k * h)
  change inducedEval (T := T) (B := Q) (π := ρ) (s := z) (slab g) (k * h) =
    (c (k * h) : ℂ)⁻¹ • v (e (k * h) * g) at hs₂
  have hr := inducedEval_translate (T := T) (C := Q) (η := ρ) (a := z) (slab g) k h
  have hc : (c (k * h) : ℂ)⁻¹ = (c h : ℂ)⁻¹ * (c k : ℂ)⁻¹ := by
    rw [map_mul, Units.val_mul, mul_inv_rev]
  have harg : e k * (e h * g) = e (k * h) * g := by
    rw [map_mul, mul_assoc]
  have hm := congrArg₂ (fun (t : ℂ) (x : BlockTensor T (Q) (ρ)) => t • x)
    hc.symm (congrArg v harg)
  exact hl.trans ((congrArg (fun x : BlockTensor T (Q) (ρ) => (c h : ℂ)⁻¹ • x) hs₁).trans
    ((smul_smul _ _ _).trans (hm.trans (hs₂.symm.trans hr.symm))))

section Integral

local notation "t" => (Equiv.swap i j)
local notation "τ" => (Equiv.swap (0 : Fin 2) 1)
local notation "B'" => (permutedShape B (t))
local notation "Q'" => (permutedShape (Q) (τ))
local notation "π'" => (permutedBlocks (T := T) (B := B) (t) π)
local notation "s'" => (permutedParameter (B := B) (t) s)
local notation "ρ'" => (permutedBlocks (T := T) (B := Q) (τ) (ρ))
local notation "z'" => (permutedParameter (B := Q) (τ) (z))

private theorem mergedIntegralEval_symm (A₂ : InducedMap T (Q) (ρ) (z) (ρ') (z'))
    (x : (V₁) m) :
    (adjacentMergedValueEquiv B hij π s).symm (adjacentMergedIntegralEval B hij π s A₂ x) =
      (tensorReindex (T := T) (B := Q) (ρ) (τ)).symm
        (inducedEval (T := T) (B := Q') (π := ρ') (s := z')
          (A₂ ((adjacentMergedInducedEquiv B hij π s).symm x)) 1) := by
  let V := adjacentMergedValueEquiv B hij π s
  let w := (tensorReindex (T := T) (B := Q) (ρ) (τ)).symm
    (inducedEval (T := T) (B := Q') (π := ρ') (s := z')
      (A₂ ((adjacentMergedInducedEquiv B hij π s).symm x)) 1)
  change V.symm (V w) = w
  exact V.symm_apply_apply w

set_option backward.isDefEq.respectTransparency.types true in
/-- At the identity in the pair, contracting the adjacent integral in the
ambient group agrees with evaluating the signed integral of the slice. -/
theorem adjacentPairSliceValue_integral_at_one
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    ∀ {A₀ : InducedMap T B π s (π') (s')} {A₂ : InducedMap T (Q) (ρ) (z) (ρ') (z')},
      IsIntertwiningIntegral (T := T) (B := B) ν.measure (t) π s A₀ →
      IsIntertwiningIntegral (T := T) (B := Q) ν.measure (τ) (ρ) (z) A₂ →
      ∀ (α : AdjacentOutsideDual B hij π s) (f : induced T B π s)
        (g : GeneralLinear N F.Carrier),
        adjacentPairSliceValue B hij π s α
            ((tensorReindex (T := T) (B := B) π (t)).symm
              (inducedEval (T := T) (B := B') (π := π') (s := s') (A₀ f) g)) =
          (tensorReindex (T := T) (B := Q) (ρ) (τ)).symm
            (inducedEval (T := T) (B := Q') (π := ρ') (s := z')
              (A₂ (adjacentPairSlice B hij π s α g f)) 1) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro A₀ A₂ hA₀ hA₂ α f g
  let V := adjacentMergedValueEquiv B hij π s
  let H := adjacentMergedInducedEquiv B hij π s
  let R := adjacentTensorRegroup B i.val bound π s
  let K := slotContraction (V := fun a => ((A a).obj : Type uV)) m α
  let x : PiTensorProduct ℂ (V₁) := adjacentTensorStagesEval B i.val bound π s f g
  let L := adjacentOutsideEval B hij π s
  let u := adjacentSliceTensor B hij π s α x
  let M₀ (a : Fin (D).length) : (V₁) a →ₗ[ℂ] ((A a).obj : Type uV) :=
    adjacentBlockEvalLinear B i.val bound π s a 1
  let I₂ := adjacentMergedIntegralEval B hij π s A₂
  let M := Function.update M₀ m I₂
  let y := PiTensorProduct.map M x
  let v := (tensorReindex (T := T) (B := B) π (t)).symm
    (inducedEval (T := T) (B := B') (π := π') (s := s') (A₀ f) g)
  have hstage := adjacentIntegralStages_eval B hij π s ν hν hA₀ hA₂ f g
  change R v = y at hstage
  have hcomp := congrArg (fun b => V.symm (K b)) hstage
  change adjacentPairSliceValue B hij π s α v = V.symm (K y) at hcomp
  have hother (a : ({m}ᶜ : Set (Fin (D).length))) : M a = L a := by
    have ha : (a : Fin (D).length) ≠ m := a.property
    dsimp only [M, M₀, L, adjacentOutsideEval]
    exact Function.update_of_ne ha I₂ M₀
  have hslot := slotContraction_map (V := V₁) (W := fun a => ((A a).obj : Type uV)) m α
    M L (funext hother) x
  have hslot' : K y = M m u := by
    dsimp only [u, adjacentSliceTensor]
    exact hslot
  have hcontract := congrArg (fun b : ((A m).obj : Type uV) => V.symm b) hslot'
  have hm : M m = I₂ := Function.update_self _ _ _
  have harg := congrArg (fun e : (V₁) m →ₗ[ℂ] ((A m).obj : Type uV) => V.symm (e u)) hm
  have heval := mergedIntegralEval_symm B hij π s A₂ u
  have hs : H.symm u = adjacentPairSlice B hij π s α g f := by
    dsimp only [H, u, x, adjacentPairSlice]
  have hslice := congrArg
    (fun f' => (tensorReindex (T := T) (B := Q) (ρ) (τ)).symm
      (inducedEval (T := T) (B := Q') (π := ρ') (s := z') (A₂ f') 1)) hs
  exact hcomp.trans (hcontract.trans (harg.trans (heval.trans hslice)))

set_option backward.isDefEq.respectTransparency.types true in
/-- The contracted ambient adjacent integral at an embedded pair argument is
the signed two-block integral on the slice, in the source coefficient order. -/
theorem adjacentPairSliceValue_integral
    (ν : letI := T.topology; letI := borel F.Carrier; AdditiveHaarMeasure F.Carrier)
    (hν : letI := T.topology; letI := borel F.Carrier; SigmaFinite ν.measure) :
    letI := T.topology
    letI : MeasurableSpace F.Carrier := borel F.Carrier
    ∀ {A₀ : InducedMap T B π s (π') (s')} {A₂ : InducedMap T (Q) (ρ) (z) (ρ') (z')},
      IsIntertwiningIntegral (T := T) (B := B) ν.measure (t) π s A₀ →
      IsIntertwiningIntegral (T := T) (B := Q) ν.measure (τ) (ρ) (z) A₂ →
      ∀ (α : AdjacentOutsideDual B hij π s) (f : induced T B π s)
        (g : GeneralLinear N F.Carrier) (h : GeneralLinear d F.Carrier),
        (adjacentPairHalfModulus (T := T) B hij h : ℂ)⁻¹ • adjacentPairSliceValue B hij π s α
            ((tensorReindex (T := T) (B := B) π (t)).symm
              (inducedEval (T := T) (B := B') (π := π') (s := s') (A₀ f)
                (adjacentPairEmbedding B hij h * g))) =
          (tensorReindex (T := T) (B := Q) (ρ) (τ)).symm
            (inducedEval (T := T) (B := Q') (π := ρ') (s := z')
              (A₂ (adjacentPairSlice B hij π s α g f)) h) := by
  let := T.topology
  let : MeasurableSpace F.Carrier := borel F.Carrier
  intro A₀ A₂ hA₀ hA₂ α f g h
  let g' := adjacentPairEmbedding B hij h * g
  let c : ℂ := (adjacentPairHalfModulus (T := T) B hij h : ℂ)⁻¹
  let source := adjacentPairSlice B hij π s α g f
  let source' := adjacentPairSlice B hij π s α g' f
  let Rpair := (tensorReindex (T := T) (B := Q) (ρ) (τ)).symm
  let ev (v : induced T (Q') (ρ') (z')) (k : GeneralLinear d F.Carrier) :=
    inducedEval (T := T) (B := Q') (π := ρ') (s := z') v k
  let act := (induced T (Q') (ρ') (z')).representation
  have hbase := adjacentPairSliceValue_integral_at_one B hij π s ν hν hA₀ hA₂ α f g'
  have hl := congrArg (fun v : BlockTensor T (Q) (ρ) => c • v) hbase
  have ht := adjacentPairSlice_translate B hij π s α f g h
  have hA := (A₂.map_smul c source').symm.trans
    ((congrArg (fun u => A₂ u) ht).trans (A₂.isIntertwining _ _ h source))
  have he := congrArg (fun v => Rpair (ev v 1)) hA
  have hsc := inducedEval_smul' (T := T) (C := Q') (η := ρ') (a := z') c (A₂ source') 1
  change ev (c • A₂ source') 1 = c • ev (A₂ source') 1 at hsc
  have hre := inducedEval_translate (T := T) (C := Q') (η := ρ') (a := z') (A₂ source) 1 h
  change ev (act h (A₂ source)) 1 = ev (A₂ source) (1 * h) at hre
  have ho := (congrArg (fun k => ev (A₂ source) k) (one_mul h))
  have hleft := (congrArg (fun v : BlockTensor T (Q') (ρ') => Rpair v) hsc).trans
    (Rpair.map_smul c (ev (A₂ source') 1))
  have hright := congrArg (fun v : BlockTensor T (Q') (ρ') => Rpair v) (hre.trans ho)
  exact hl.trans (hleft.symm.trans (he.trans hright))

end Integral

end Langlands.NormalizedIntertwining
