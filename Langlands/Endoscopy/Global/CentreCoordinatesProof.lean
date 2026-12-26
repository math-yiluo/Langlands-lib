import Langlands.Endoscopy.Global.Coefficient
import Langlands.Stabilization.Elliptic.DualModelCentreProof
import Mathlib.Algebra.Module.CharacterModule

/-! # Character coordinates on the centre of the dual group: proof

This file proves `Langlands.Endoscopy.Global.CentreCoordinatesStatement`: the centre of the dual
group of a dual model is identified with the characters of `π₁(G)` through the dual torus
embedding of the chosen maximal torus (Kottwitz, *Stable trace formula: cuspidal tempered terms*,
§1). The identification of the centre uses `dualModelCentre`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic
open Langlands.Endoscopy.Data Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open Multiplicative

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

namespace CentreCoordinatesProof

/-! ### Separating points of a quotient by complex characters -/

/-- The character `r ↦ exp(2πir)` of `ℚ`. -/
def ratExp : ℚ →+ Additive ℂˣ where
  toFun r := Additive.ofMul
    (Units.mk0 (Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I))) (Complex.exp_ne_zero _))
  map_zero' := by
    change Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    simp
  map_add' r s := by
    rw [← ofMul_mul]
    congr 1
    ext
    simp [add_mul, Complex.exp_add]

/-- The character `r ↦ exp(2πir)` of `ℚ/ℤ`. -/
def circleExp : AddCircle (1 : ℚ) →+ Additive ℂˣ :=
  QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℚ)) ratExp (by
    rintro _ ⟨n, rfl⟩
    change Additive.ofMul _ = Additive.ofMul 1
    congr 1
    ext
    simp)

/-- The character `exp(2πi·)` of `ℚ/ℤ` is injective. -/
theorem circleExp_injective : Function.Injective circleExp := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  induction x using QuotientAddGroup.induction_on with
  | H r =>
    have h1 : Complex.exp ((r : ℂ) * (2 * Real.pi * Complex.I)) = 1 := by
      have := congrArg (fun u : Additive ℂˣ => ((Additive.toMul u : ℂˣ) : ℂ)) hx
      simpa [circleExp, ratExp] using this
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hr : (r : ℂ) = n := by
      have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      exact mul_right_cancel₀ h2 hn
    have hr' : r = n := by exact_mod_cast hr
    rw [QuotientAddGroup.eq_zero_iff]
    exact ⟨n, by simp [hr']⟩

/-- If every complex character of an abelian group `Y` which is trivial on the family `w` is
trivial, then `w` spans `Y`. -/
theorem span_eq_top_of_characters {Y : Type*} [AddCommGroup Y] {ι : Type*} (w : ι → Y)
    (h : ∀ t : Multiplicative Y →* ℂˣ, (∀ i, t (ofAdd (w i)) = 1) → t = 1) :
    Submodule.span ℤ (Set.range w) = ⊤ := by
  set N := Submodule.span ℤ (Set.range w)
  by_contra hne
  obtain ⟨y, hy⟩ : ∃ y, y ∉ N := by
    by_contra hall
    exact hne (eq_top_iff.mpr fun y _ => not_not.mp fun h => hall ⟨y, h⟩)
  have hq : N.mkQ y ≠ 0 := by
    rwa [Ne, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hq
  let ψ : Y →+ Additive ℂˣ :=
    (circleExp.comp (show (Y ⧸ N) →+ AddCircle (1 : ℚ) from c)).comp N.mkQ.toAddMonoidHom
  let t : Multiplicative Y →* ℂˣ := AddMonoidHom.toMultiplicativeLeft ψ
  have ht : t = 1 := h t fun i => by
    have hw : N.mkQ (w i) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.subset_span ⟨i, rfl⟩
    change Additive.toMul (circleExp (c (N.mkQ (w i)))) = 1
    rw [hw, map_zero, map_zero]
    rfl
  have h1 : circleExp (c (N.mkQ y)) = 0 := by
    have := DFunLike.congr_fun ht (ofAdd y)
    exact congrArg Additive.ofMul this
  exact hc (circleExp_injective (h1.trans (map_zero circleExp).symm))

/-- The invertible diagonal matrix with the given unit entries. -/
def diagUnit {n : ℕ} (d : Fin n → ℂˣ) : ComplexGL n where
  val := Matrix.diagonal fun i => (d i : ℂ)
  inv := Matrix.diagonal fun i => ((d i)⁻¹ : ℂˣ)
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    simp
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    simp

/-- The diagonal matrix of a continuous family of units depends continuously on the units. -/
theorem continuous_diagUnit {X : Type*} [TopologicalSpace X] {n : ℕ} {d : X → Fin n → ℂˣ}
    (hd : Continuous d) : Continuous fun x => diagUnit (d x) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Continuous.matrix_diagonal
      (continuous_pi fun i => Units.continuous_val.comp ((continuous_apply i).comp hd))
  · show Continuous fun x => Matrix.diagonal fun i => (((d x i)⁻¹ : ℂˣ) : ℂ)
    exact Continuous.matrix_diagonal
      (continuous_pi fun i => Units.continuous_val.comp ((continuous_apply i).comp hd).inv)

end CentreCoordinatesProof

open CentreCoordinatesProof

section Coordinates

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  (hG : IsConnectedReductive G) {L : MatrixLGroup Gal(AlgebraicClosure F/F)}
  (dm : DualModel F G L)

local notation "K" => AlgebraicClosure F

namespace CentreCoordinates

/-- Pullback of characters along `X_*(T) → π₁(G)`. -/
def pullback : (Multiplicative (fundamentalGroup F G K hG) →* ℂˣ) →*
    TorusDualPoints (chosenChoice F G hG) where
  toFun χ := χ.comp ((chosenChoice F G hG).projection K).toAddMonoidHom.toMultiplicative
  map_one' := MonoidHom.one_comp _
  map_mul' χ ψ := MonoidHom.mul_comp χ ψ _

/-- The pulled back character takes the value of the original one on the class of `ν`. -/
theorem pullback_apply (χ : Multiplicative (fundamentalGroup F G K hG) →* ℂˣ)
    (ν : (chosenChoice F G hG).lattice K) :
    pullback hG χ (ofAdd ν) = χ (ofAdd ((chosenChoice F G hG).projection K ν)) := rfl

/-- A pulled back character is trivial on the cocharacters of the simply connected torus. -/
theorem toScDual_pullback (χ : Multiplicative (fundamentalGroup F G K hG) →* ℂˣ) :
    toScDual (chosenChoice F G hG) (pullback hG χ) = 1 := by
  refine MonoidHom.ext fun x => ?_
  change χ (ofAdd ((chosenChoice F G hG).projection K
    ((chosenChoice F G hG).corootMap K (toAdd x)))) = 1
  have hmem : (chosenChoice F G hG).corootMap K (toAdd x) ∈
      (chosenChoice F G hG).corootImage K :=
    LinearMap.mem_range_self _ _
  rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hmem]
  exact χ.map_one

variable [NumberField F]

/-- A character of `π₁(G)`, pulled back to `X_*(T)` and embedded in the dual group, is central. -/
def ofCharacter : (Multiplicative (fundamentalGroup F G K hG) →* ℂˣ) →* Data.center L :=
  ((dm.embed (chosenChoice F G hG)).comp (pullback hG)).codRestrict (Data.center L) fun χ =>
    (dualModelCentre dm hG _ _).mpr (toScDual_pullback hG χ)

/-- The matrix of `ofCharacter χ` is the dual torus embedding of the pullback of `χ`. -/
theorem ofCharacter_val (χ : Multiplicative (fundamentalGroup F G K hG) →* ℂˣ) :
    (ofCharacter hG dm χ).val = dm.embed (chosenChoice F G hG) (pullback hG χ) := rfl

/-- `ofCharacter` is injective: the dual torus embedding is injective and `X_*(T) → π₁(G)` is
surjective. -/
theorem ofCharacter_injective : Function.Injective (ofCharacter hG dm) := by
  intro χ ψ h
  have h1 : pullback hG χ = pullback hG ψ :=
    (dm.isDual (chosenChoice F G hG)).1 (congrArg Subtype.val h)
  refine MonoidHom.ext fun m => ?_
  obtain ⟨ν, hν⟩ := ((chosenChoice F G hG).corootImage K).mkQ_surjective (toAdd m)
  have h2 := DFunLike.congr_fun h1 (ofAdd ν)
  rw [pullback_apply, pullback_apply] at h2
  have hm : m = ofAdd ((chosenChoice F G hG).projection K ν) := by
    rw [hν]
    rfl
  rw [hm, h2]

/-- `ofCharacter` is surjective: a central element is the image of a character of `X_*(T)`
which is trivial on the coroot image (`dualModelCentre`), hence descends to `π₁(G)`. -/
theorem ofCharacter_surjective : Function.Surjective (ofCharacter hG dm) := by
  intro z
  obtain ⟨t, ht⟩ := center_le_range_embed (dm := dm) (chosenChoice F G hG) z.property
  have hsc : toScDual (chosenChoice F G hG) t = 1 :=
    (dualModelCentre dm hG _ t).mp (ht ▸ z.property)
  let t' : (chosenChoice F G hG).lattice K →ₗ[ℤ] Additive ℂˣ :=
    (MonoidHom.toAdditiveRight t).toIntLinearMap
  have hle : (chosenChoice F G hG).corootImage K ≤ LinearMap.ker t' := by
    rintro _ ⟨y, rfl⟩
    have := DFunLike.congr_fun hsc (ofAdd y)
    change Additive.ofMul (t (ofAdd ((chosenChoice F G hG).corootMap K y))) = 0
    exact congrArg Additive.ofMul this
  refine ⟨AddMonoidHom.toMultiplicativeLeft
    (((chosenChoice F G hG).corootImage K).liftQ t' hle).toAddMonoidHom, ?_⟩
  apply Subtype.ext
  rw [ofCharacter_val, ← ht]
  congr 1

/-- The character coordinates: the inverse of `ofCharacter`. -/
def centreEval : Data.center L ≃* (Multiplicative (fundamentalGroup F G K hG) →* ℂˣ) :=
  (MulEquiv.ofBijective (ofCharacter hG dm)
    ⟨ofCharacter_injective hG dm, ofCharacter_surjective hG dm⟩).symm

/-- `ofCharacter` is a left inverse of `centreEval`. -/
theorem ofCharacter_centreEval (z : Data.center L) :
    ofCharacter hG dm (centreEval hG dm z) = z :=
  (MulEquiv.ofBijective (ofCharacter hG dm)
    ⟨ofCharacter_injective hG dm, ofCharacter_surjective hG dm⟩).apply_symm_apply z

/-- If `z = ξ̂_T(t)`, then `centreEval z` takes the value `t(ν)` on the class of `ν`. -/
theorem centreEval_apply (z : Data.center L) (t : TorusDualPoints (chosenChoice F G hG))
    (ht : dm.embed (chosenChoice F G hG) t = z.val) (ν : (chosenChoice F G hG).lattice K) :
    centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K ν)) = t (ofAdd ν) := by
  have h := congrArg Subtype.val (ofCharacter_centreEval hG dm z)
  rw [ofCharacter_val, ← ht] at h
  have h1 := DFunLike.congr_fun ((dm.isDual (chosenChoice F G hG)).1 h) (ofAdd ν)
  rw [pullback_apply] at h1
  exact h1

/-! ### Topology -/

/-- In a diagonalizing basis `p` of the dual torus with weights `w`, the coordinate of `z` at the
class of `w i` is the `i`-th diagonal entry of `p z p⁻¹`. -/
theorem centreEval_weight {p : ComplexGL L.n} {w : Fin L.n → (chosenChoice F G hG).lattice K}
    (hp : ∀ z, (p * dm.embed (chosenChoice F G hG) z * p⁻¹).val =
      Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (z : Data.center L) (i : Fin L.n) :
    (centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K (w i))) : ℂ) =
      (p * z.val * p⁻¹).val i i := by
  obtain ⟨t, ht⟩ := center_le_range_embed (dm := dm) (chosenChoice F G hG) z.property
  rw [centreEval_apply hG dm z t ht, ← ht, hp t, Matrix.diagonal_apply_eq]

/-- The coordinates at the classes of the weights are continuous. -/
theorem continuous_centreEval_weight {p : ComplexGL L.n}
    {w : Fin L.n → (chosenChoice F G hG).lattice K}
    (hp : ∀ z, (p * dm.embed (chosenChoice F G hG) z * p⁻¹).val =
      Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ))) (i : Fin L.n) :
    Continuous fun z : Data.center L =>
      centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K (w i))) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · have h : (Units.val ∘ fun z : Data.center L =>
        centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K (w i)))) =
        fun z => (p * z.val * p⁻¹).val i i := funext fun z => centreEval_weight hG dm hp z i
    rw [h]
    exact (Units.continuous_val.comp
      ((continuous_const.mul continuous_subtype_val).mul continuous_const)).matrix_elem i i
  · have h : (fun z : Data.center L =>
        (((centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K (w i))))⁻¹ : ℂˣ) : ℂ)) =
        fun z => (p * (z⁻¹).val * p⁻¹).val i i := funext fun z => by
      rw [← centreEval_weight hG dm hp z⁻¹ i, map_inv, MonoidHom.inv_apply]
    rw [h]
    exact (Units.continuous_val.comp ((continuous_const.mul
      (continuous_subtype_val.comp continuous_inv)).mul continuous_const)).matrix_elem i i

/-- If the weights span `X_*(T)`, every coordinate is continuous. -/
theorem continuous_centreEval {p : ComplexGL L.n} {w : Fin L.n → (chosenChoice F G hG).lattice K}
    (hp : ∀ z, (p * dm.embed (chosenChoice F G hG) z * p⁻¹).val =
      Matrix.diagonal (fun i => (z (ofAdd (w i)) : ℂ)))
    (hspan : Submodule.span ℤ (Set.range w) = ⊤) (ν : (chosenChoice F G hG).lattice K) :
    Continuous fun z : Data.center L =>
      centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K ν)) := by
  have hν : ν ∈ Submodule.span ℤ (Set.range w) := hspan ▸ Submodule.mem_top
  induction hν using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact continuous_centreEval_weight hG dm hp i
  | zero =>
    simp only [map_zero, ofAdd_zero, map_one]
    exact continuous_const
  | add x y _ _ hx hy =>
    simp only [map_add, ofAdd_add, map_mul]
    exact hx.mul hy
  | smul k x _ hx =>
    simp only [map_zsmul, ofAdd_zsmul, map_zpow]
    exact hx.zpow k

/-- The coordinates are a homeomorphism onto their image for the topology of pointwise
convergence. -/
theorem isInducing_centreEval :
    Topology.IsInducing fun z : Data.center L => fun m => centreEval hG dm z (ofAdd m) := by
  obtain ⟨-, -, ⟨p, w, hp⟩, -, -, -⟩ := dm.isDual (chosenChoice F G hG)
  have hspan : Submodule.span ℤ (Set.range w) = ⊤ := span_eq_top_of_characters w fun t ht => by
    apply (dm.isDual (chosenChoice F G hG)).1
    rw [map_one]
    have h1 : p * dm.embed (chosenChoice F G hG) t * p⁻¹ = 1 := Units.ext (by
      rw [hp t]
      simp [ht])
    calc dm.embed (chosenChoice F G hG) t
        = p⁻¹ * (p * dm.embed (chosenChoice F G hG) t * p⁻¹) * p := by group
      _ = 1 := by rw [h1]; group
  have hf : Continuous fun z : Data.center L => fun m => centreEval hG dm z (ofAdd m) := by
    refine continuous_pi fun m => ?_
    obtain ⟨ν, rfl⟩ := ((chosenChoice F G hG).corootImage K).mkQ_surjective m
    exact continuous_centreEval hG dm hp hspan ν
  let g : (fundamentalGroup F G K hG → ℂˣ) → ComplexGL L.n := fun φ =>
    p⁻¹ * diagUnit (fun i => φ ((chosenChoice F G hG).projection K (w i))) * p
  have hd : Continuous fun φ : fundamentalGroup F G K hG → ℂˣ =>
      fun i : Fin L.n => φ ((chosenChoice F G hG).projection K (w i)) :=
    continuous_pi fun i => continuous_apply _
  have hg : Continuous g := (continuous_const.mul (continuous_diagUnit hd)).mul continuous_const
  have hgf : g ∘ (fun z : Data.center L => fun m => centreEval hG dm z (ofAdd m)) =
      Subtype.val := by
    funext z
    obtain ⟨t, ht⟩ := center_le_range_embed (dm := dm) (chosenChoice F G hG) z.property
    have hd : diagUnit (fun i =>
        centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K (w i)))) =
        p * z.val * p⁻¹ := by
      apply Units.ext
      rw [← ht, hp t]
      change Matrix.diagonal (fun i =>
        ((centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K (w i))) : ℂˣ) : ℂ)) = _
      simp only [centreEval_apply hG dm z t ht]
    change p⁻¹ * diagUnit _ * p = z.val
    rw [hd]
    group
  exact Topology.IsInducing.of_comp hf hg (hgf ▸ Topology.IsInducing.subtypeVal)

/-! ### The Galois action -/

/-- Conjugation by an element of the L-group over `σ` corresponds to the action of `σ` on
`π₁(G)`. -/
theorem centreEval_action (b : ComplexGL L.n × Gal(K/F)) (hb : b ∈ L.group)
    (z : Data.center L) : ∃ y : Data.center L, y.val = b.1 * z.val * b.1⁻¹ ∧
      ∀ m, centreEval hG dm y (ofAdd (fundamentalGroupGalois F G K hG b.2 m)) =
        centreEval hG dm z (ofAdd m) := by
  obtain ⟨g, σ⟩ := b
  have hdual : ∀ d, d ∈ L.dual ↔ (d, (1 : Gal(K/F))) ∈ L.group := fun d => Iff.rfl
  have hconjmem : ∀ d ∈ L.dual, g * d * g⁻¹ ∈ L.dual := by
    intro d hd
    rw [hdual] at hd ⊢
    have h := L.group.mul_mem (L.group.mul_mem hb hd) (L.group.inv_mem hb)
    convert h using 1
    simp
  have hconjmem' : ∀ d ∈ L.dual, g⁻¹ * d * g ∈ L.dual := by
    intro d hd
    rw [hdual] at hd ⊢
    have h := L.group.mul_mem (L.group.mul_mem (L.group.inv_mem hb) hd) hb
    convert h using 1
    simp
  have hz1 : z.val ∈ L.dual := z.property.1
  have hz2 : ∀ d ∈ L.dual, d * z.val = z.val * d := fun d hd =>
    Subgroup.mem_centralizer_iff.mp z.property.2 d hd
  have hy : g * z.val * g⁻¹ ∈ Data.center L := by
    refine ⟨hconjmem _ hz1, Subgroup.mem_centralizer_iff.mpr fun d hd => ?_⟩
    have h := hz2 _ (hconjmem' d hd)
    calc d * (g * z.val * g⁻¹) = g * ((g⁻¹ * d * g) * z.val) * g⁻¹ := by group
      _ = g * (z.val * (g⁻¹ * d * g)) * g⁻¹ := by rw [h]
      _ = g * z.val * g⁻¹ * d := by group
  refine ⟨⟨_, hy⟩, rfl, fun m => ?_⟩
  obtain ⟨g₀, hg₀, hconj⟩ := (dm.isDual (chosenChoice F G hG)).2.2.2.2.2 σ
  obtain ⟨t, ht⟩ := center_le_range_embed (dm := dm) (chosenChoice F G hG) z.property
  have hh : g₀⁻¹ * g ∈ L.dual := by
    rw [hdual]
    have h := L.group.mul_mem (L.group.inv_mem hg₀) hb
    convert h using 1
    simp
  have hyt : dm.embed (chosenChoice F G hG)
      (t.comp (torusAction (chosenChoice F G hG) σ⁻¹).toAddMonoidHom.toMultiplicative) =
      g * z.val * g⁻¹ := by
    rw [← hconj t, ht]
    have h := hz2 _ hh
    calc g₀ * z.val * g₀⁻¹ = g₀ * ((g₀⁻¹ * g) * z.val) * (g₀⁻¹ * g)⁻¹ * g₀⁻¹ := by
          rw [h]; group
      _ = g * z.val * g⁻¹ := by group
  obtain ⟨ν, rfl⟩ := ((chosenChoice F G hG).corootImage K).mkQ_surjective m
  change centreEval hG dm ⟨_, hy⟩ (ofAdd ((chosenChoice F G hG).projection K
    (torusAction (chosenChoice F G hG) σ ν))) =
      centreEval hG dm z (ofAdd ((chosenChoice F G hG).projection K ν))
  rw [centreEval_apply hG dm _ _ hyt, centreEval_apply hG dm z t ht]
  change t (ofAdd (torusAction (chosenChoice F G hG) σ⁻¹
    (torusAction (chosenChoice F G hG) σ ν))) = _
  rw [Representation.inv_self_apply]

/-- The character coordinates on the centre of the dual group of a dual model. -/
def ofDualModel : CentreCoordinates hG dm where
  eval := centreEval hG dm
  compatible z t ht ν := centreEval_apply hG dm z t ht ν
  inducing := isInducing_centreEval hG dm
  action b hb z := centreEval_action hG dm b hb z

end CentreCoordinates

end Coordinates

/-- Every dual model of a connected reductive group over a number field admits character
coordinates on the centre of its dual group. -/
theorem centreCoordinates : CentreCoordinatesStatement :=
  fun _ _ _ _ hG _ dm => ⟨CentreCoordinates.ofDualModel hG dm⟩

end Langlands.Endoscopy.Global
