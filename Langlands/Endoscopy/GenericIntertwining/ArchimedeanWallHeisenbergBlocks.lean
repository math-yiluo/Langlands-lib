import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergDiagonal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealUnitaryAssembly
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComponentExponent

/-! # Action of compact unitary coordinates on a Hilbert block model -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.RealReductive Langlands.Weil.Archimedean
open Langlands.Endoscopy.Real.TemperedParameter
open ClassicalTits ClassicalForm ClassicalAdjoint ComplexClassical
open SplitBC SplitBC.LeviBlocks
open scoped _root_.Matrix Classical

universe w

section Factors

variable {ι : Type} [Fintype ι] {A : ι → Type} {H M : Type}
  [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)] [Group H] [TopologicalSpace H]
  [Group M] [TopologicalSpace M] {e : ((∀ i, A i) × H) ≃ₜ* M}
  {π : HilbertRepresentation.{0,w} M} {τ : ∀ i, HilbertRepresentation.{0,w} (A i)}
  {σ : HilbertRepresentation.{0,w} H}

theorem tensor_scalar (hm : IsHilbertBlockModel A H e π τ σ)
    {g : ∀ i, A i} {h : H} {a : ι → ℂ} {s : ℂ}
    (hg : ∀ i v, (τ i).action (g i) v = a i • v) (hh : ∀ v, σ.action h v = s • v)
    (v : π.Space) : π.action (e (g,h)) v = (s * ∏ i, a i) • v := by
  obtain ⟨T⟩ := hm
  let f : Option ι → ℂ := fun o => Option.rec s a o
  have ht := T.action_eq_smul ((LeviFactor.optionEquiv A H).symm (g,h)) f (by
    rintro (_ | i)
    · exact hh
    · exact hg i)
  rw [Fintype.prod_option] at ht
  exact DFunLike.congr_fun ht v

end Factors

variable {b : Family} {n : ℕ} {c : EvenOrthogonal.Cuts n}
  (hl : Function.Injective (ClassicalTits.Unitary.level b c).level)
  {i : Index b n} {z : ℂˣ}

include hl in
private theorem labels : Function.Injective (cutLabel b c) := by
  intro i j e
  exact hl (congrArg Neg.neg e)

include hl in
theorem wing_subsingleton (k : c.ends) : Subsingleton (Fin (c.width k)) := by
  refine ⟨fun x y => blockPos_injective' c k (b := b) (labels hl ?_)⟩
  rw [cutLabel_blockPos,cutLabel_blockPos]

include hl in
theorem middle_subsingleton : Subsingleton (Index b (n - c.last)) := by
  refine ⟨fun x y => middlePos_injective c (b := b) (labels hl ?_)⟩
  rw [cutLabel_middlePos,cutLabel_middlePos]

theorem first_half (hi : i ≤ i.rev) : (∃ k x, i = blockPos b c k x) ∨
    (∃ x, i = middlePos b c x) := by
  obtain ⟨u,rfl⟩ := cellPos_surjective c i
  rcases u with ⟨k,x⟩ | y | ⟨k,x⟩
  · exact Or.inl ⟨k,x,rfl⟩
  · exact Or.inr ⟨y,rfl⟩
  · change (blockPos b c k x).rev ≤ (blockPos b c k x).rev.rev at hi
    rw [Fin.rev_rev] at hi
    have ht := cutLabel_monotone c hi
    rw [cutLabel_rev_blockPos,cutLabel_blockPos] at ht
    have := key_neg c k.2
    omega

include hl in
theorem orbitValue_by_label (i j : Index b n) (z : ℂˣ) :
    orbitValue i z j = z ^ ((if cutLabel b c j = cutLabel b c i then (1 : ℤ) else 0) +
      if cutLabel b c j = -cutLabel b c i then (1 : ℤ) else 0) := by
  rw [← cutLabel_isSelfDual c i]
  simp only [orbitValue,axis_apply,(labels hl).eq_iff]

variable {g : c.Blocks ℂ} {h : QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last))}

include hl in
theorem wing_factors (k : c.ends) (x : Fin (c.width k))
    (hp : (unitaryLeviEquiv b c (g,h)).val.val.val = compactCoordinate (blockPos b c k x) z) :
    (g k).val = Matrix.diagonal (fun _ => (z : ℂ)) ∧ (∀ j, j ≠ k → g j = 1) ∧ h = 1 := by
  obtain ⟨hg,hh⟩ := compactCoordinate_blocks hp
  have hk := key_neg c k.2
  refine ⟨?_,fun j hj => ?_,?_⟩
  · rw [hg]
    refine congrArg Matrix.diagonal (funext fun y => ?_)
    rw [orbitValue_by_label hl,cutLabel_blockPos,cutLabel_blockPos]
    simp [show key c k ≠ -key c k by omega]
  · apply Units.ext
    rw [hg,Units.val_one,← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun y => ?_)
    have hjk : key c j ≠ key c k := fun e => hj (Subtype.ext (key_injective c j.2 k.2 e))
    have := key_neg c j.2
    rw [orbitValue_by_label hl,cutLabel_blockPos,cutLabel_blockPos]
    simp [hjk,show key c j ≠ -key c k by omega]
  · apply Subtype.ext
    apply Units.ext
    change h.val.val = (1 : Matrix _ _ ℂ)
    rw [hh,← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun y => ?_)
    rw [orbitValue_by_label hl,cutLabel_middlePos,cutLabel_blockPos]
    simp [hk.ne',hk.ne]

include hl in
theorem middle_factors (x : Index b (n - c.last))
    (hp : (unitaryLeviEquiv b c (g,h)).val.val.val = compactCoordinate (middlePos b c x) z) :
    (∀ j, g j = 1) ∧ h.val.val = Matrix.diagonal (fun _ => (z : ℂ) ^ 2) := by
  obtain ⟨hg,hh⟩ := compactCoordinate_blocks hp
  refine ⟨fun j => ?_,?_⟩
  · apply Units.ext
    rw [hg,Units.val_one,← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun y => ?_)
    rw [orbitValue_by_label hl,cutLabel_blockPos,cutLabel_middlePos]
    simp [(key_neg c j.2).ne]
  · rw [hh]
    refine congrArg Matrix.diagonal (funext fun y => ?_)
    rw [orbitValue_by_label hl,cutLabel_middlePos,cutLabel_middlePos]
    norm_num [Units.val_zpow_eq_zpow_val]

/-- Scalar test on the unit circle of a complex general linear line. -/
def GLLineAction {r : ℕ} (τ : HilbertRepresentation.{0,w} (GL (Fin r) ℂ))
    (χ : TorusCharacter r) : Prop :=
  ∀ (x : Fin r) (z : ℂˣ), ‖(z : ℂ)‖ = 1 → ∀ g : GL (Fin r) ℂ,
    g.val = Matrix.diagonal (fun _ => (z : ℂ)) →
      ∀ v, τ.action g v = (χ x z : ℂ) • v

/-- Scalar test on a residual unitary line, vacuous in dimension zero.
The square is the norm-one quotient of a complex number of modulus one. -/
def UnitaryLineAction {r : ℕ}
    (σ : HilbertRepresentation.{0,w} (QuasiSplitUnitary.groupOf Complex.conjAe r))
    (ψ : UnitaryParameter r) : Prop :=
  ∀ (x : Fin r) (z : ℂˣ), ‖(z : ℂ)‖ = 1 →
    ∀ h : QuasiSplitUnitary.groupOf Complex.conjAe r,
    h.val.val = Matrix.diagonal (fun _ => (z : ℂ) ^ 2) →
      ∀ v, σ.action h v = (ψ.param.hom (RealWeil.ofComplex z)).left.val x x • v

variable {π : HilbertRepresentation.{0,w} (unitaryStandard b c).pair.leviSubgroup}
  {τ : ∀ k : c.ends, HilbertRepresentation.{0,w} (GL (Fin (c.width k)) ℂ)}
  {σ : HilbertRepresentation.{0,w}
    (QuasiSplitUnitary.groupOf Complex.conjAe (size b (n - c.last)))}
  {χ : ∀ k : c.ends, TorusCharacter (c.width k)}
  {ψ : UnitaryParameter (size b (n - c.last))}

set_option maxHeartbeats 600000 in
include hl in
theorem assembly_scalar (hm : IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ)
    (hgl : ∀ k, Subsingleton (Fin (c.width k)) → GLLineAction (τ k) (χ k))
    (hu : Subsingleton (Index b (n - c.last)) → UnitaryLineAction σ ψ)
    (hi : i ≤ i.rev) (hz : ‖(z : ℂ)‖ = 1)
    (hp : (unitaryLeviEquiv b c (g,h)).val.val.val = compactCoordinate i z) (v : π.Space) :
    π.action (unitaryLeviEquiv b c (g,h)) v =
      ((RealLevi.realUnitaryAssembly b c χ ψ).toFun (RealWeil.ofComplex z)).val i i • v := by
  unfold RealLevi.realUnitaryAssembly
  rcases first_half (c := c) hi with ⟨k,x,rfl⟩ | ⟨x,rfl⟩
  · rw [unitaryAssembly_block, coe_glParameter, Matrix.diagonal_apply_eq]
    obtain ⟨hg,hg',rfl⟩ := wing_factors hl k x hp
    let a : c.ends → ℂ := fun j => if j = k then (χ k x z : ℂ) else 1
    have ha (j : c.ends) (y : (τ j).Space) : (τ j).action (g j) y = a j • y := by
      by_cases e : j = k
      · subst j
        simpa only [a,ite_true] using hgl k (wing_subsingleton hl k) x z hz (g k) hg y
      · simp [a,e,hg' j e]
    rw [tensor_scalar hm (g := g) (h := 1) (a := a) ha (s := 1) (by intro y; simp) v]
    simp [a]
  · rw [unitaryAssembly_mid]
    obtain ⟨hg,hh⟩ := middle_factors hl x hp
    have ha (j : c.ends) (y : (τ j).Space) : (τ j).action (g j) y = (1 : ℂ) • y := by
      simp [hg]
    rw [tensor_scalar hm (g := g) (h := h) (a := fun _ => 1) ha (hu (middle_subsingleton hl) x z hz h hh) v]
    simp

include hl in
/-- Match the compact coordinates of a standard unitary flag to its assembled
parameter using only the tests on the rank-one factors. -/
theorem coordinateAction_of_lines
    {F : ClassicalTits.Frame .linear (size b n) ℂ (QuasiSplitUnitary.groupOf Complex.conjAe (size b n))}
    (hf : ∀ m, F.read m = m.val.val)
    (hm : IsHilbertBlockModel _ _ (unitaryLeviEquiv b c) π τ σ)
    (hgl : ∀ k, Subsingleton (Fin (c.width k)) → GLLineAction (τ k) (χ k))
    (hu : Subsingleton (Index b (n - c.last)) → UnitaryLineAction σ ψ) :
    CoordinateAction F (Component.onZero π) (RealLevi.realUnitaryAssembly b c χ ψ) := by
  intro i hi z hz
  obtain ⟨m,hk,he⟩ := compactCoordinate_exists (cutLabel b c) (cutLabel_isSelfDual c) i hz
  refine ⟨m,hk,(hf m).trans he,?_⟩
  let l : (unitaryStandard b c).pair.leviSubgroup := ⟨m.val,m.property.1⟩
  obtain ⟨⟨g,h⟩,hp⟩ := (unitaryLeviEquiv b c).surjective l
  change ∀ v, π.action l v = _
  rw [← hp]
  exact assembly_scalar hl hm hgl hu hi hz (by rw [hp]; exact he)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
