import Langlands.Algebra.BaseChangeCentralizerUnits
import Langlands.Shimura.Unitary.Adelic
import Langlands.TraceFormula.TwistedOrbital

/-! # Similitude points of an ordinary centralizer -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.CentralSimple Langlands.TraceFormula

section Algebraic

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]
  (σ : AlgebraInvolution k A) (γ : σ.similitudes)

/-- The algebra of elements commuting with the underlying unit of a similitude. -/
abbrev similitudeCentralizerAlgebra : Subalgebra k A :=
  Subalgebra.centralizer k {(σ.underlyingUnit γ : A)}

local notation "B" => σ.similitudeCentralizerAlgebra γ
local notation "g" => σ.underlyingUnit γ

theorem mem_similitudeCentralizerAlgebra_iff (b : A) :
    b ∈ B ↔ Commute (g : A) b := by
  simp only [similitudeCentralizerAlgebra, Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff,
    forall_eq]
  rfl

private theorem involution_mem_similitudeCentralizerAlgebra {b : A} (hb : b ∈ B) :
    σ b ∈ B := by
  have hg : g * σ.units g = scalarUnits (σ.multiplier γ) :=
    (σ.mem_similitudes_iff_units γ.val).mp γ.property
  have hi : g⁻¹ = σ.units g * (scalarUnits (σ.multiplier γ))⁻¹ := by
    rw [← hg, mul_inv_rev]
    group
  have hcomm : Commute (σ (g : A)) (σ b) := by
    have h := congrArg σ ((mem_similitudeCentralizerAlgebra_iff σ γ b).mp hb).eq
    rwa [σ.apply_mul, σ.apply_mul, eq_comm] at h
  rw [mem_similitudeCentralizerAlgebra_iff, ← Commute.units_inv_left_iff]
  rw [congrArg Units.val hi, Units.val_mul]
  exact hcomm.mul_left (Algebra.commutes _ _)

/-- The ambient involution restricts to the ordinary centralizer algebra. -/
def similitudeCentralizerInvolution : AlgebraInvolution k B where
  linear :=
    { toFun := fun b => ⟨σ b.val, involution_mem_similitudeCentralizerAlgebra σ γ b.property⟩
      map_add' := fun x y => Subtype.ext (σ.apply_add x.val y.val)
      map_smul' := fun a x => Subtype.ext (σ.apply_smul a x.val) }
  map_one := Subtype.ext σ.apply_one
  map_mul x y := Subtype.ext (σ.apply_mul x.val y.val)
  involutive x := Subtype.ext (σ.involutive x.val)

@[simp]
theorem similitudeCentralizerInvolution_val (b : B) :
    (σ.similitudeCentralizerInvolution γ b).val = σ b.val := rfl

variable (R : Type*) [CommRing R] [Algebra k R]

local notation "AR" => R ⊗[k] A
local notation "BR" => R ⊗[k] B
local notation "s" => σ.baseChange R
local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "t" => (τ).baseChange R

/-- The scalar extension of the inclusion of the ordinary centralizer algebra. -/
def similitudeCentralizerInclusion : BR →ₐ[R] AR :=
  Algebra.TensorProduct.map (AlgHom.id R R) (B).val

@[simp]
theorem similitudeCentralizerInclusion_tmul (r : R) (b : B) :
    σ.similitudeCentralizerInclusion γ R (r ⊗ₜ[k] b) = r ⊗ₜ[k] b.val := rfl

theorem similitudeCentralizerInclusion_involution (b : BR) :
    σ.similitudeCentralizerInclusion γ R (t b) = s (σ.similitudeCentralizerInclusion γ R b) := by
  induction b using TensorProduct.inductionOn with
  | tmul r b => simp
  | add x y hx hy => simp only [_root_.map_add, hx, hy]

variable [Module.Flat k R]

theorem similitudeCentralizerInclusion_injective :
    Function.Injective (σ.similitudeCentralizerInclusion γ R) :=
  Subtype.val_injective.comp (baseChangeElementCentralizer R (g : A)).injective

omit [Module.Flat k R] in
private theorem mem_centralizerSimilitudes_iff (δ x : (s).similitudes) :
    x ∈ twistedCentralizer (MonoidHom.id (s).similitudes) δ ↔
      (s).underlyingUnit x ∈ Subgroup.centralizer ({(s).underlyingUnit δ} : Set ARˣ) := by
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    simpa only [_root_.map_mul] using congrArg (s).underlyingUnit h
  · intro h
    apply Subtype.ext
    exact Prod.ext h (mul_comm _ _)

/-- After flat scalar extension, the similitudes of the centralizer algebra
are the ordinary centralizer of the similitude in the ambient point group. -/
def similitudeCentralizerPointsEquiv :
    (τ).Points R ≃* twistedCentralizer (MonoidHom.id (σ.Points R)) (σ.diagonalPoints R γ) := by
  let γR : (s).similitudes := σ.diagonalPoints R γ
  change (t).similitudes ≃* twistedCentralizer (MonoidHom.id (s).similitudes) γR
  let j := σ.similitudeCentralizerInclusion γ R
  let u := baseChangeElementCentralizerUnits (F := k) R g
  have hu (v : BRˣ) : (u v).val = Units.map j.toMonoidHom v :=
    baseChangeElementCentralizerUnits_val (F := k) R g v
  let f := (t).map s j.toRingHom (RingHom.id R)
    (similitudeCentralizerInclusion_involution σ γ R) j.commutes
  have hf (x : (t).similitudes) : f x ∈ twistedCentralizer (MonoidHom.id (s).similitudes) γR := by
    apply (mem_centralizerSimilitudes_iff σ R γR (f x)).mpr
    show Units.map j.toMonoidHom ((t).underlyingUnit x) ∈
      Subgroup.centralizer ({extendUnit R g} : Set ARˣ)
    rw [← hu]
    exact (u _).property
  let F := f.codRestrict _ hf
  refine MulEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    apply Subtype.ext
    have hxy := congrArg (fun z => z.val.val) h
    have h2 := congrArg (Prod.snd : ARˣ × Rˣ → Rˣ) hxy
    exact Prod.ext (Units.ext (similitudeCentralizerInclusion_injective σ γ R
      (congrArg Units.val (congrArg Prod.fst hxy)))) (Units.ext (congrArg Units.val h2))
  · intro x
    have hx := (mem_centralizerSimilitudes_iff σ R γR x.val).mp x.property
    let v := u.symm ⟨(s).underlyingUnit x.val, hx⟩
    have hv : Units.map j.toMonoidHom v = (s).underlyingUnit x.val := by
      rw [← hu]
      exact congrArg Subtype.val (u.apply_symm_apply _)
    have hsim : (v, (s).multiplier x.val) ∈ (t).similitudes := by
      rw [(t).mem_similitudes_iff]
      apply similitudeCentralizerInclusion_injective σ γ R
      change j ((v : BR) * t (v : BR)) = j (algebraMap R BR ((s).multiplier x.val : R))
      rw [_root_.map_mul, show j (t (v : BR)) = s (j (v : BR)) from
        similitudeCentralizerInclusion_involution σ γ R _, j.commutes]
      change (Units.map j.toMonoidHom v : AR) * s ((Units.map j.toMonoidHom v : ARˣ) : AR) =
        algebraMap R AR ((s).multiplier x.val : R)
      rw [hv]
      exact ((s).mem_similitudes_iff x.val.val).mp x.val.property
    refine ⟨⟨(v, (s).multiplier x.val), hsim⟩, ?_⟩
    exact Subtype.ext (Subtype.ext (Prod.ext hv rfl))

@[simp]
theorem similitudeCentralizerPointsEquiv_unit (x : (τ).Points R) :
    (s).underlyingUnit ((σ.similitudeCentralizerPointsEquiv γ R x).val : (s).similitudes) =
      Units.map (σ.similitudeCentralizerInclusion γ R).toMonoidHom ((t).underlyingUnit x) := rfl

@[simp]
theorem similitudeCentralizerPointsEquiv_multiplier (x : (τ).Points R) :
    Points.multiplier σ R (σ.similitudeCentralizerPointsEquiv γ R x).val =
      Points.multiplier (τ) R x := rfl

end Algebraic

section Topology

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]
  (σ : AlgebraInvolution k A) (γ : σ.similitudes)
  (R : Type*) [CommRing R] [Algebra k R] [TopologicalSpace R] [IsTopologicalRing R]

local notation "B" => σ.similitudeCentralizerAlgebra γ
local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "AR" => R ⊗[k] A
local notation "BR" => R ⊗[k] B
local notation "S" => twistedCentralizer (MonoidHom.id (σ.Points R)) (σ.diagonalPoints R γ)

/-- Over a topological scalar algebra, the centralizer point isomorphism
respects the module and units topologies. -/
def similitudeCentralizerPointsContinuousEquiv : (τ).Points R ≃ₜ* S where
  toMulEquiv := σ.similitudeCentralizerPointsEquiv γ R
  continuous_toFun := by
    let : TopologicalSpace AR := moduleTopology R AR
    let : TopologicalSpace BR := moduleTopology R BR
    let : ContinuousAdd AR := IsModuleTopology.toContinuousAdd R AR
    let j := σ.similitudeCentralizerInclusion γ R
    have hj : Continuous j := IsModuleTopology.continuous_of_linearMap j.toLinearMap
    exact (((hj.units_map j.toMonoidHom).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _ |>.subtype_mk _
  continuous_invFun := by
    let : TopologicalSpace AR := moduleTopology R AR
    let : TopologicalSpace BR := moduleTopology R BR
    let : ContinuousAdd BR := IsModuleTopology.toContinuousAdd R BR
    let j := σ.similitudeCentralizerInclusion γ R
    let e := σ.similitudeCentralizerPointsEquiv γ R
    let f : S → ARˣ := fun x => (σ.baseChange R).underlyingUnit x.val
    let g : S → BRˣ := fun x => ((τ).baseChange R).underlyingUnit (e.symm x)
    have hfg (x : S) : Units.map j.toMonoidHom (g x) = f x := by
      change Units.map j.toMonoidHom (((τ).baseChange R).underlyingUnit (e.symm x)) =
        (σ.baseChange R).underlyingUnit x.val
      rw [← similitudeCentralizerPointsEquiv_unit, e.apply_symm_apply]
    obtain ⟨p, hp⟩ := (B).toSubmodule.subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    let pR := p.baseChange R
    have hpR (x : BR) : pR (j x) = x := by
      induction x using TensorProduct.inductionOn with
      | tmul a b =>
        change p.baseChange R (j (a ⊗ₜ[k] b)) = a ⊗ₜ[k] b
        rw [show j (a ⊗ₜ[k] b) = a ⊗ₜ[k] b.val from rfl, LinearMap.baseChange_tmul]
        exact congrArg (fun y : B => a ⊗ₜ[k] y) (DFunLike.congr_fun hp b)
      | add x y hx hy => simp only [_root_.map_add, hx, hy]
    have hpcont : Continuous pR := IsModuleTopology.continuous_of_linearMap pR
    have hf : Continuous f :=
      (continuous_fst.comp continuous_subtype_val).comp continuous_subtype_val
    have hg : Continuous g := by
      refine Units.continuous_iff.mpr ⟨?_, ?_⟩
      · refine (hpcont.comp (Units.continuous_val.comp hf)).congr fun x => ?_
        change pR (f x : AR) = (g x : BR)
        rw [← hfg x]
        exact hpR (g x : BR)
      · refine (hpcont.comp (Units.continuous_coe_inv.comp hf)).congr fun x => ?_
        change pR (↑((f x)⁻¹ : ARˣ) : AR) = (↑((g x)⁻¹ : BRˣ) : BR)
        rw [← hfg x, ← _root_.map_inv]
        exact hpR (↑((g x)⁻¹ : BRˣ) : BR)
    apply continuous_induced_rng.mpr
    change Continuous (fun x : S => (g x, Points.multiplier (τ) R (e.symm x)))
    apply hg.prodMk
    refine ((Points.continuous_multiplier σ R).comp continuous_subtype_val).congr fun x => ?_
    have h := similitudeCentralizerPointsEquiv_multiplier σ γ R (e.symm x)
    change Points.multiplier σ R (e (e.symm x)).val = _ at h
    simpa only [e.apply_symm_apply, Function.comp_apply] using h

end Topology

end Langlands.Shimura.AlgebraInvolution
