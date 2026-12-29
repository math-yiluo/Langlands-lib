import Langlands.Endoscopy.Archimedean.MultiplierNormalization
import Langlands.Endoscopy.Archimedean.EllipticMultiplierProof
import Langlands.Endoscopy.Archimedean.EllipticTwistSeparationProof

/-! # The uniform shift of a unitary multiplier -/

noncomputable section
open Langlands.RealReductive Langlands.LinearLieGroup

namespace Langlands.Endoscopy.Archimedean

universe d u v w

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {X : Type v} {B : TwistedSpace G X} {n : ℕ}
  {ω ω' : G →* ℂ} {H : Height B n}

section Split

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Impose the fixed point and centrality conditions before exponentiating. -/
private theorem sigmaCompact_fixedSplit (hc : ∀ γ, Continuous (B.ad γ)) :
    SigmaCompactSpace (fixedSplit R B) := by
  let : T2Space G := R.t2Space
  let : ProperSpace R.lieSplitComponent := FiniteDimensional.proper ℝ _
  let e (Y : R.lieSplitComponent) := R.exp Y
  have he : Continuous e := R.continuous_exp.comp continuous_subtype_val
  let S := {Y : R.lieSplitComponent | e Y ∈ Subgroup.center G ∧ ∀ γ, B.ad γ (e Y) = e Y}
  have hS : IsClosed S := by
    simp only [S, Subgroup.mem_center_iff, Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun g =>
      isClosed_eq ((continuous_const (y := g)).mul he) (he.mul continuous_const)).inter
      (isClosed_iInter fun γ => isClosed_eq ((hc γ).comp he) he)
  let : SigmaCompactSpace S := hS.sigmaCompactSpace
  have hr : (fixedSplit R B : Set G) = Set.range (fun Y : S => e Y) := by
    ext a
    constructor
    · rintro ⟨ha, h⟩
      obtain ⟨Y, hY, rfl⟩ := R.mem_splitComponent.mp ha
      exact ⟨⟨⟨Y, hY⟩, h⟩, rfl⟩
    · rintro ⟨Y, rfl⟩
      exact ⟨R.exp_mem_splitComponent Y.val.property, Y.property⟩
  apply (isSigmaCompact_iff_sigmaCompactSpace (s := (fixedSplit R B : Set G))).mp
  rw [hr]
  exact isSigmaCompact_range (he.comp continuous_subtype_val)

end Split

namespace Height

private theorem splitMap_mul (a b : fixedSplit R B) :
    H.splitMap R (a * b) = H.splitMap R a + H.splitMap R b := by
  ext i
  simp [splitMap, H.mul]

private theorem splitMap_one : H.splitMap R 1 = 0 := by
  simpa using (splitMap_mul (H := H) (R := R) 1 1).symm

/-- The group open mapping theorem supplies continuity of the inverse. -/
theorem SplitCoordinates.isHomeomorph (hh : H.SplitCoordinates R)
    (hc : ∀ γ, Continuous (B.ad γ)) : IsHomeomorph (H.splitMap R) := by
  have hcont : Continuous (H.splitMap R) := by
    have := H.continuous
    unfold splitMap
    fun_prop
  have hinj : Function.Injective (H.splitMap R) := by
    intro a b h
    apply Subtype.ext
    apply hh.injOn a.property b.property
    rw [← H.real_group a, ← H.real_group b]
    ext i : 1
    exact congrArg Complex.ofReal (congrFun h i)
  have hsurj : Function.Surjective (H.splitMap R) := by
    intro x
    let y : PW.Parameter n := WithLp.toLp 2 fun i => (x i : ℂ)
    have hy : PW.realPart y = y := by ext i : 1; simp [PW.realPart, y]
    obtain ⟨a, ha, he⟩ := hh.2.2 hy
    refine ⟨⟨a, ha⟩, ?_⟩
    ext i
    simp [splitMap, he, y]
  refine ⟨hcont, ?_, hinj, hsurj⟩
  let : SigmaCompactSpace (fixedSplit R B) := sigmaCompact_fixedSplit hc
  let : T2Space (Multiplicative (Fin n → ℝ)) := inferInstanceAs (T2Space (Fin n → ℝ))
  let f : fixedSplit R B →* Multiplicative (Fin n → ℝ) := {
    toFun := fun a => Multiplicative.ofAdd (H.splitMap R a)
    map_one' := congrArg Multiplicative.ofAdd splitMap_one
    map_mul' := fun a b => congrArg Multiplicative.ofAdd (splitMap_mul a b) }
  exact f.isOpenMap_of_sigmaCompact (fun x => hsurj x.toAdd) hcont

end Height

namespace Multiplier

variable (C : Multiplier B ω ω') (hc : ∀ γ, ‖C.factor γ‖ = 1)

include hc in
private theorem exists_fixedSplit_shift (hs : IsHomeomorph (H.splitMap R)) :
    ∃ z : PW.imaginary n, ∀ a ∈ fixedSplit R B, C.char a = H.character z a := by
  let e := IsHomeomorph.homeomorph _ hs
  let f (x : Fin n → ℝ) := C.char (e.symm x)
  have hf : Continuous f := C.continuous.comp (continuous_subtype_val.comp e.symm.continuous)
  have hz : f 0 = 1 := by
    have h : e.symm 0 = 1 := e.symm_apply_eq.mpr Height.splitMap_one.symm
    simp [f, h]
  have ha (x y : Fin n → ℝ) : f (x + y) = f x * f y := by
    have h : e.symm (x + y) = e.symm x * e.symm y := by
      apply e.symm_apply_eq.mpr
      change x + y = H.splitMap R (e.symm x * e.symm y)
      rw [Height.splitMap_mul]
      exact congrArg₂ (· + ·) (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm
    simp only [f, h, Subgroup.coe_mul, map_mul]
  obtain ⟨L, hL⟩ := RealReductiveGroup.exists_linearMap_exp_of_continuous_map_add hf hz ha
  obtain ⟨δ⟩ := B.nonempty
  have him (x : Fin n → ℝ) : (L x).re = 0 := by
    have hn : ‖Complex.exp (L x)‖ = 1 :=
      (congrArg norm (hL x).symm).trans ((C.unitary_char hc δ).2 (e.symm x))
    rwa [Complex.norm_exp, Real.exp_eq_one_iff] at hn
  let z : PW.imaginary n :=
    ⟨WithLp.toLp 2 (fun i => L (Pi.single i 1)), fun _ => him _⟩
  refine ⟨z, fun a ha => ?_⟩
  let x := e ⟨a, ha⟩
  have hx : C.char a = Complex.exp (L x) := by
    simpa only [f, x, e.symm_apply_apply] using hL x
  have hsum : ∑ i, x i • (Pi.single i 1 : Fin n → ℝ) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hx]
  change Complex.exp (L x) = Complex.exp (∑ i, z.val i * H.group a i)
  apply congrArg Complex.exp
  calc
    L x = ∑ i, L (x i • Pi.single i 1) := by rw [← map_sum, hsum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have hi : (x i : ℂ) = H.group a i :=
        congrArg (fun y : PW.Parameter n => y i) (H.real_group a)
      rw [map_smul, Complex.real_smul, hi, mul_comm]

private theorem shift_cancel (t z : PW.imaginary n) (a : PW.Parameter n) (c : ℂ) :
    c * Height.exponential t a =
      Height.exponential (t + z : PW.imaginary n) a * (c * (Height.exponential z a)⁻¹) := by
  have h : Height.exponential (t + z : PW.imaginary n) a =
      Height.exponential t a * Height.exponential z a := by
    simp [Height.exponential, add_mul, Finset.sum_add_distrib, Complex.exp_add]
  rw [h, mul_mul_mul_comm, mul_inv_cancel₀ (show Height.exponential z a ≠ 0 from
    Complex.exp_ne_zero _), mul_one, mul_comm]

omit [IsTopologicalGroup G] in
theorem modify_twist_eq (p : NormalizerLift.{u,v,w} B ω) (H : Height B n)
    (t z : PW.imaginary n) :
    (p.twist H t).modify C hc =
      (p.modify (C.removeShift H z) (C.removeShift_norm hc H z)).twist H (t + z) :=
  p.modify_modify_eq (H.twist ω t) (H.twist_norm ω t) C hc
    (C.removeShift H z) (C.removeShift_norm hc H z)
    (H.twist ω' (t + z : PW.imaginary n)) (H.twist_norm ω' (t + z))
    (fun a => shift_cancel t z (H.group a) (C.char a))
    (shift_cancel t z (H.space p.point) (C.factor p.point))

end Multiplier

theorem multiplierNormalization : MultiplierNormalizationStatement.{d,u,v,w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P₀ X B n H had hh
  have hs := hh.isHomeomorph had
  refine ⟨hs, ?_⟩
  intro ω ω' C hc
  obtain ⟨z, hz⟩ := C.exists_fixedSplit_shift hc hs
  have hχ (a : G) (ha : a ∈ fixedSplit R B) : (C.removeShift H z).char a = 1 := by
    change C.char a * (H.character z a)⁻¹ = 1
    rw [← hz a ha, mul_inv_cancel₀ (C.char_ne_zero a)]
  refine ⟨z, ⟨hz, hχ, ?_⟩, ?_⟩
  · intro p
    exact ⟨p.modify_zero_iff (C.removeShift H z) (C.removeShift_norm hc H z) P₀ hχ,
      fun t => C.modify_twist_eq hc p H t z⟩
  · intro t ht
    exact Subtype.ext (hh.character_inj (z := t.val) (t := z.val)
      fun a ha => (ht.1 a ha).symm.trans (hz a ha))

end Langlands.Endoscopy.Archimedean
