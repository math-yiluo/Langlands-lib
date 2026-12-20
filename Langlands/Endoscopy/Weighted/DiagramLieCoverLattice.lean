import Langlands.Endoscopy.Weighted.DiagramLieCover
import Langlands.Endoscopy.Weighted.DiagramCentersProof
import Langlands.Endoscopy.Weighted.DiagramActionsProof

/-! # Lattice coordinates for the splitting along a simply connected derived cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard CentralProjection
open scoped TensorProduct

namespace DiagramLieCoverLattice

section Toral

variable {D : BasedDatum.{0,0,0}} {K : Type} [Field K]

theorem toral_tmul (c : K) (y : D.Y) (χ : D.X) :
    diagramToralPoint D K (c ⊗ₜ[ℤ] y) χ = c * (D.datum.toLinearMap χ y : K) := by
  simp [diagramToralPoint, LinearMap.liftBaseChange_tmul]

theorem toral_bijective : Function.Bijective (diagramToralPoint D K) := by
  classical
  let bX := Module.Free.chooseBasis ℤ D.X
  let eY : D.Y ≃ₗ[ℤ] Module.Dual ℤ D.X := D.datum.toLinearMap.flip.toPerfPair
  let bY := bX.dualBasis.map eY.symm
  have hpair : ∀ k i, D.datum.toLinearMap (bX k) (bY i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : D.datum.toLinearMap (bX k) (bY i) = eY (bY i) (bX k) := by
      simp [eY]
    rw [h1]
    simp [bY, Finsupp.single_apply]
  let bK := Algebra.TensorProduct.basis K bY
  have key : diagramToralPoint D K = (bX.constr K).toLinearMap ∘ₗ bK.equivFun.toLinearMap := by
    refine bK.ext fun i => bX.ext fun k => ?_
    simp [bK, Algebra.TensorProduct.basis_apply, toral_tmul, hpair, Finsupp.single_apply, eq_comm]
  rw [key]
  exact (bK.equivFun.trans (bX.constr K)).bijective

theorem toral_injective : Function.Injective (diagramToralPoint D K) :=
  toral_bijective.1

/-- A toral point killing every root is zero when the roots span the rational characters. -/
theorem eq_zero_of_root [CharZero K] (hD : Submodule.span ℚ (D.roots Set.univ) = ⊤)
    (X : ToralPoint D K) (h : ∀ i, X (D.datum.root i) = 0) : X = 0 := by
  let L : ℚ ⊗[ℤ] D.X →ₗ[ℚ] K := LinearMap.liftBaseChange ℚ X
  have hL : ∀ χ, L (ratMap D.X χ) = X χ := by
    intro χ
    show LinearMap.liftBaseChange ℚ X ((1 : ℚ) ⊗ₜ[ℤ] χ) = X χ
    rw [LinearMap.liftBaseChange_tmul, one_smul]
  have hle : Submodule.span ℚ (D.roots Set.univ) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, -, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, Function.comp_apply, hL, h]
  ext χ
  have hχ := hle (hD ▸ Submodule.mem_top : ratMap D.X χ ∈ Submodule.span ℚ (D.roots Set.univ))
  rw [LinearMap.mem_ker, hL] at hχ
  simpa using hχ

/-- A point in the orbit of zero is zero. -/
theorem eq_zero_of_orbit {S : Set D.I} {X : ToralPoint D K}
    (h : toralOrbit S X = toralOrbit S 0) : X = 0 := by
  obtain ⟨w, -, hw⟩ := toralOrbit_eq_iff.mp h
  ext χ
  have := congrArg (fun Z : ToralPoint D K => Z (w χ)) hw
  simpa [weylPoint] using this

theorem weylPoint_toral (w : D.datum.Aut) (v : K ⊗[ℤ] D.Y) :
    weylPoint w.weightEquiv (diagramToralPoint D K v) =
      diagramToralPoint D K (w.coweightEquiv.symm.toLinearMap.baseChange K v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c y =>
    ext χ
    simp only [weylPoint, LinearMap.comp_apply, LinearMap.baseChange_tmul, toral_tmul,
      LinearEquiv.coe_coe]
    have := RootPairing.Equiv.toLinearMap_weightEquiv w (w.weightEquiv.symm χ)
      (w.coweightEquiv.symm y)
    simp only [LinearEquiv.apply_symm_apply] at this
    rw [this]
  | add v v' hv hv' =>
    ext χ
    have h1 := congrArg (fun Z : ToralPoint D K => Z χ) hv
    have h2 := congrArg (fun Z : ToralPoint D K => Z χ) hv'
    simp only [weylPoint, LinearMap.comp_apply] at h1 h2 ⊢
    simp only [map_add, LinearMap.add_apply, h1, h2]

theorem comp_toral (s : K →ₗ[ℤ] K) (v : K ⊗[ℤ] D.Y) :
    s.comp (diagramToralPoint D K v) = diagramToralPoint D K (LinearMap.rTensor D.Y s v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c y =>
    ext χ
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, toral_tmul]
    rw [mul_comm, ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add v v' hv hv' =>
    ext χ
    have h1 := congrArg (fun Z : ToralPoint D K => Z χ) hv
    have h2 := congrArg (fun Z : ToralPoint D K => Z χ) hv'
    simp only [LinearMap.comp_apply] at h1 h2 ⊢
    simp only [map_add, LinearMap.add_apply, h1, h2]

/-- The change of a toral point by an automorphism and a change of values, on cocharacters. -/
def chg (b : D.datum.Aut) (s : K →ₗ[ℤ] K) : K ⊗[ℤ] D.Y →ₗ[ℤ] K ⊗[ℤ] D.Y :=
  LinearMap.rTensor D.Y s ∘ₗ (b.coweightEquiv.symm.toLinearMap.baseChange K).restrictScalars ℤ

theorem changePoint_toral (b : D.datum.Aut) (s : K →ₗ[ℤ] K) (v : K ⊗[ℤ] D.Y) :
    changePoint b.weightEquiv s (diagramToralPoint D K v) = diagramToralPoint D K (chg b s v) := by
  rw [changePoint, weylPoint_toral, comp_toral]
  rfl

theorem toral_central_root (z : K ⊗[ℤ] centralLattice D) (i : D.I) :
    diagramToralPoint D K ((centralLattice D).subtype.baseChange K z) (D.datum.root i) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, toral_tmul]
    have : D.datum.root' i y = 0 := DiagramCentersProof.mem_centralLattice.mp y.2 i
    rw [Submodule.coe_subtype, show D.datum.toLinearMap (D.datum.root i) (y : D.Y) = 0 from this]
    simp
  | add z z' hz hz' => simp only [map_add, LinearMap.add_apply, hz, hz', add_zero]

/-- Equality of Weyl orbits of toral points, read on cocharacters. -/
theorem orbit_iff (v v' : K ⊗[ℤ] D.Y) :
    toralOrbit Set.univ (diagramToralPoint D K v) = toralOrbit Set.univ (diagramToralPoint D K v')
      ↔ ∃ w ∈ D.datum.weylGroup, w.coweightEquiv.symm.toLinearMap.baseChange K v = v' := by
  rw [toralOrbit_eq_iff, leviWeyl_univ]
  constructor
  · rintro ⟨_, ⟨⟨w, hw⟩, rfl⟩, h⟩
    refine ⟨w, hw, toral_injective ?_⟩
    rw [← weylPoint_toral]
    exact h
  · rintro ⟨w, hw, h⟩
    exact ⟨_, ⟨⟨w, hw⟩, rfl⟩, by
      change weylPoint w.weightEquiv _ = _
      rw [weylPoint_toral, h]⟩

end Toral

section Aut

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootDatum ι M N)

theorem one_cw_symm (y : N) : (1 : P.Aut).coweightEquiv.symm y = y := by
  rw [LinearEquiv.symm_apply_eq]
  rfl

theorem reflection_cw_symm (i : ι) (y : N) :
    (RootPairing.Equiv.reflection P i).coweightEquiv.symm y = P.coreflection i y := by
  rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.reflection_coweightEquiv,
    RootPairing.coreflection_same]

end Aut

section BaseChange

variable {K : Type} [Field K] {M N M' N' : Type*} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup M'] [AddCommGroup N']

theorem baseChange_comm {f : M' →ₗ[ℤ] N'} {g : M →ₗ[ℤ] M'} {h : N →ₗ[ℤ] N'} {k : M →ₗ[ℤ] N}
    (H : ∀ y, f (g y) = h (k y)) (v : K ⊗[ℤ] M) :
    f.baseChange K (g.baseChange K v) = h.baseChange K (k.baseChange K v) := by
  have : f ∘ₗ g = h ∘ₗ k := LinearMap.ext H
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, this, LinearMap.baseChange_comp,
    LinearMap.comp_apply]

theorem rTensor_baseChange (s : K →ₗ[ℤ] K) (f : M →ₗ[ℤ] N) (v : K ⊗[ℤ] M) :
    LinearMap.rTensor N s (f.baseChange K v) = f.baseChange K (LinearMap.rTensor M s v) := by
  induction v using TensorProduct.inductionOn with
  | tmul c y => simp [LinearMap.baseChange_tmul]
  | add v v' hv hv' => simp only [map_add, hv, hv']

end BaseChange

section Pair

variable {A G : BasedDatum.{0,0,0}} (e : A.Y →ₗ[ℤ] G.Y) (j : A.I ≃ G.I) {K : Type} [Field K]

/-- The toral point of `G` attached to a covering cocharacter and a central cocharacter. -/
abbrev lie (x : K ⊗[ℤ] A.Y) (y : K ⊗[ℤ] centralLattice G) : ToralPoint G K :=
  diagramToralPoint G K (e.baseChange K x) +
    diagramToralPoint G K ((centralLattice G).subtype.baseChange K y)

/-- The cocharacter map of the splitting. -/
abbrev psi : (K ⊗[ℤ] A.Y) × (K ⊗[ℤ] centralLattice G) →ₗ[K] K ⊗[ℤ] G.Y :=
  (e.baseChange K).coprod ((centralLattice G).subtype.baseChange K)

theorem lie_eq (x : K ⊗[ℤ] A.Y) (y : K ⊗[ℤ] centralLattice G) :
    lie e x y = diagramToralPoint G K (psi e (x, y)) := by
  rw [LinearMap.coprod_apply, map_add]

theorem toral_e_root (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (x : K ⊗[ℤ] A.Y) (i : A.I) :
    diagramToralPoint G K (e.baseChange K x) (G.datum.root (j i)) =
      diagramToralPoint A K x (A.datum.root i) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, toral_tmul, toral_tmul]
    rw [show G.datum.toLinearMap (G.datum.root (j i)) (e y) = _ from hroots i y]
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']

theorem lie_root (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (x : K ⊗[ℤ] A.Y) (y : K ⊗[ℤ] centralLattice G) (i : A.I) :
    lie e x y (G.datum.root (j i)) = diagramToralPoint A K x (A.datum.root i) := by
  rw [LinearMap.add_apply, toral_e_root e j hroots, toral_central_root, add_zero]

theorem coroot_le_range (hcoroots : ∀ i, e (A.datum.coroot i) = G.datum.coroot (j i)) :
    corootLattice G ≤ LinearMap.range e := by
  rw [corootLattice, RootPairing.rootSpan, Submodule.span_le]
  rintro _ ⟨k, rfl⟩
  refine ⟨A.datum.coroot (j.symm k), ?_⟩
  rw [hcoroots, Equiv.apply_symm_apply]
  rfl

theorem psi_bijective [CharZero K]
    (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (hcoroots : ∀ i, e (A.datum.coroot i) = G.datum.coroot (j i))
    (hA : Submodule.span ℚ (A.roots Set.univ) = ⊤) :
    Function.Bijective (psi e (K := K)) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x, z⟩ h
    rw [LinearMap.coprod_apply] at h
    have hx : x = 0 := by
      apply toral_injective
      rw [map_zero]
      apply eq_zero_of_root hA
      intro i
      have := congrArg (fun v => diagramToralPoint G K v (G.datum.root (j i))) h
      simp only [map_add, LinearMap.add_apply, toral_e_root e j hroots, toral_central_root,
        add_zero, map_zero, LinearMap.zero_apply] at this
      exact this
    rw [hx, map_zero, zero_add] at h
    have hz : z = 0 := DiagramCentersProof.baseChange_injective K _
      (Submodule.injective_subtype _) (h.trans (map_zero _).symm)
    rw [hx, hz, Prod.mk_zero_zero]
  · intro w
    suffices w ∈ LinearMap.range (psi e (K := K)) from this
    apply DiagramCentersProof.mem_of_one_tmul K
    intro y
    let P := G.datum.flip
    have := Langlands.Ngo.finite_weylGroup P
    let := Fintype.ofFinite P.weylGroup
    set N := P.weylGroupRootRep.norm with hN
    set n := Nat.card P.weylGroup with hn
    have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have h1 : n • y - N y ∈ corootLattice G := DiagramCentersProof.sub_norm_mem_coroot G y
    obtain ⟨m, hm⟩ := coroot_le_range e j hcoroots h1
    have h2 : N y ∈ centralLattice G := DiagramCentersProof.norm_mem_central G y
    refine ⟨(n : K)⁻¹ • ((1 : K) ⊗ₜ[ℤ] m, (1 : K) ⊗ₜ[ℤ] (⟨N y, h2⟩ : centralLattice G)), ?_⟩
    rw [map_smul, LinearMap.coprod_apply, LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      hm, Submodule.coe_subtype, ← TensorProduct.tmul_add, sub_add_cancel,
      DiagramCentersProof.one_tmul_nsmul, smul_smul, inv_mul_cancel₀ hn0, one_smul]

theorem coreflection_e (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (hcoroots : ∀ i, e (A.datum.coroot i) = G.datum.coroot (j i)) (i : A.I) (y : A.Y) :
    e (A.datum.coreflection i y) = G.datum.coreflection (j i) (e y) := by
  rw [RootPairing.coreflection_apply, RootPairing.coreflection_apply, map_sub, map_smul,
    hcoroots, hroots]

theorem weyl_to_A (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (hcoroots : ∀ i, e (A.datum.coroot i) = G.datum.coroot (j i))
    {w : G.datum.Aut} (hw : w ∈ G.datum.weylGroup) :
    ∃ u ∈ A.datum.weylGroup, ∀ y, w.coweightEquiv.symm (e y) = e (u.coweightEquiv.symm y) := by
  induction hw using RootPairing.weylGroup.induction with
  | mem k =>
    refine ⟨RootPairing.Equiv.reflection A.datum (j.symm k), A.datum.reflection_mem_weylGroup _,
      fun y => ?_⟩
    rw [reflection_cw_symm, reflection_cw_symm, coreflection_e e j hroots hcoroots,
      Equiv.apply_symm_apply]
  | one => exact ⟨1, one_mem _, fun y => by rw [one_cw_symm, one_cw_symm]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨u, hu, h1⟩ := ihx
    obtain ⟨u', hu', h2⟩ := ihy
    exact ⟨u * u', mul_mem hu hu', fun v => by
      rw [DiagramActionsProof.cw_symm_mul, DiagramActionsProof.cw_symm_mul, h2, h1]⟩

theorem weyl_to_G (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (hcoroots : ∀ i, e (A.datum.coroot i) = G.datum.coroot (j i))
    {u : A.datum.Aut} (hu : u ∈ A.datum.weylGroup) :
    ∃ w ∈ G.datum.weylGroup, ∀ y, w.coweightEquiv.symm (e y) = e (u.coweightEquiv.symm y) := by
  induction hu using RootPairing.weylGroup.induction with
  | mem i =>
    refine ⟨RootPairing.Equiv.reflection G.datum (j i), G.datum.reflection_mem_weylGroup _,
      fun y => ?_⟩
    rw [reflection_cw_symm, reflection_cw_symm, coreflection_e e j hroots hcoroots]
  | one => exact ⟨1, one_mem _, fun y => by rw [one_cw_symm, one_cw_symm]⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨w, hw, h1⟩ := ihx
    obtain ⟨w', hw', h2⟩ := ihy
    exact ⟨w * w', mul_mem hw hw', fun v => by
      rw [DiagramActionsProof.cw_symm_mul, DiagramActionsProof.cw_symm_mul, h2, h1]⟩

theorem weyl_central_K {w : G.datum.Aut} (hw : w ∈ G.datum.weylGroup)
    (z : K ⊗[ℤ] centralLattice G) :
    w.coweightEquiv.symm.toLinearMap.baseChange K
        ((centralLattice G).subtype.baseChange K z) =
      (centralLattice G).subtype.baseChange K z := by
  have := baseChange_comm (K := K) (f := w.coweightEquiv.symm.toLinearMap)
    (g := (centralLattice G).subtype) (h := (centralLattice G).subtype) (k := LinearMap.id)
    (fun y => DiagramActionsProof.weyl_central hw y.2) z
  rw [this, LinearMap.baseChange_id, LinearMap.id_apply]

/-- Weyl orbits of the split toral points are pairs of a Weyl orbit and a central point. -/
theorem orbit_lie [CharZero K] (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (hcoroots : ∀ i, e (A.datum.coroot i) = G.datum.coroot (j i))
    (hA : Submodule.span ℚ (A.roots Set.univ) = ⊤)
    (x x' : K ⊗[ℤ] A.Y) (y y' : K ⊗[ℤ] centralLattice G) :
    toralOrbit Set.univ (lie e x y) = toralOrbit Set.univ (lie e x' y') ↔
      toralOrbit Set.univ (diagramToralPoint A K x) =
        toralOrbit Set.univ (diagramToralPoint A K x') ∧ y = y' := by
  rw [lie_eq, lie_eq, orbit_iff, orbit_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    obtain ⟨u, hu, hwu⟩ := weyl_to_A e j hroots hcoroots hw
    rw [LinearMap.coprod_apply, map_add, baseChange_comm hwu, weyl_central_K hw] at h
    have hp := (psi_bijective e j hroots hcoroots hA (K := K)).1
      (a₁ := (u.coweightEquiv.symm.toLinearMap.baseChange K x, y)) (a₂ := (x', y'))
      (by rw [LinearMap.coprod_apply]; exact h)
    exact ⟨⟨u, hu, (Prod.mk.inj hp).1⟩, (Prod.mk.inj hp).2⟩
  · rintro ⟨⟨u, hu, h⟩, rfl⟩
    obtain ⟨w, hw, hwu⟩ := weyl_to_G e j hroots hcoroots hu
    refine ⟨w, hw, ?_⟩
    rw [LinearMap.coprod_apply, LinearMap.coprod_apply, map_add, baseChange_comm hwu,
      weyl_central_K hw, h]

theorem regular_lie (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (x : K ⊗[ℤ] A.Y) (y : K ⊗[ℤ] centralLattice G) :
    ToralRegular (lie e x y) ↔ ToralRegular (diagramToralPoint A K x) := by
  constructor
  · intro h i
    rw [← lie_root e j hroots x y]
    exact h (j i)
  · intro h k
    obtain ⟨i, rfl⟩ := j.surjective k
    rw [lie_root e j hroots]
    exact h i

/-- The central change attached to an automorphism and a change of values. -/
def cenChg (b : G.datum.Aut) (s : K →ₗ[ℤ] K) :
    K ⊗[ℤ] centralLattice G →ₗ[ℤ] K ⊗[ℤ] centralLattice G :=
  LinearMap.rTensor (centralLattice G) s ∘ₗ
    ((diagramCenterAction G b).baseChange K).restrictScalars ℤ

theorem chg_central (b : G.datum.Aut) (s : K →ₗ[ℤ] K) (z : K ⊗[ℤ] centralLattice G) :
    chg b s ((centralLattice G).subtype.baseChange K z) =
      (centralLattice G).subtype.baseChange K (cenChg b s z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c y => rfl
  | add z z' hz hz' => simp only [map_add, hz, hz']

theorem chg_e {a : A.datum.Aut} {b : G.datum.Aut}
    (hstar : ∀ y, e (a.coweightEquiv.symm y) = b.coweightEquiv.symm (e y))
    (s : K →ₗ[ℤ] K) (x : K ⊗[ℤ] A.Y) :
    chg b s (e.baseChange K x) = e.baseChange K (chg a s x) := by
  show LinearMap.rTensor G.Y s (b.coweightEquiv.symm.toLinearMap.baseChange K
      (e.baseChange K x)) = e.baseChange K (LinearMap.rTensor A.Y s
        (a.coweightEquiv.symm.toLinearMap.baseChange K x))
  rw [baseChange_comm (h := e) (k := a.coweightEquiv.symm.toLinearMap) (fun y => (hstar y).symm),
    rTensor_baseChange]

theorem change_lie {a : A.datum.Aut} {b : G.datum.Aut}
    (hstar : ∀ y, e (a.coweightEquiv.symm y) = b.coweightEquiv.symm (e y))
    (s : K →ₗ[ℤ] K) (x : K ⊗[ℤ] A.Y) (y : K ⊗[ℤ] centralLattice G) :
    changePoint b.weightEquiv s (lie e x y) = lie e (chg a s x) (cenChg b s y) := by
  rw [lie_eq, changePoint_toral, LinearMap.coprod_apply, map_add, chg_e e hstar, chg_central,
    lie_eq, LinearMap.coprod_apply]

theorem lie_zero (y : K ⊗[ℤ] centralLattice G) :
    lie e 0 y = diagramToralPoint G K ((centralLattice G).subtype.baseChange K y) := by
  rw [lie, map_zero, map_zero, zero_add]

theorem lie_surjective [CharZero K]
    (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (hcoroots : ∀ i, e (A.datum.coroot i) = G.datum.coroot (j i))
    (hA : Submodule.span ℚ (A.roots Set.univ) = ⊤) (U : ToralPoint G K) :
    ∃ x y, lie e x y = U := by
  obtain ⟨v, rfl⟩ := toral_bijective.2 U
  obtain ⟨⟨x, y⟩, rfl⟩ := (psi_bijective e j hroots hcoroots hA (K := K)).2 v
  exact ⟨x, y, lie_eq e x y⟩

/-- Fixedness of the orbit of a split toral point under a pair of compatible changes. -/
theorem fixedBy_lie [CharZero K]
    (hroots : ∀ i y, G.datum.root' (j i) (e y) = A.datum.root' i y)
    (hcoroots : ∀ i, e (A.datum.coroot i) = G.datum.coroot (j i))
    (hA : Submodule.span ℚ (A.roots Set.univ) = ⊤) {a : A.datum.Aut} {b : G.datum.Aut}
    (hstar : ∀ y, e (a.coweightEquiv.symm y) = b.coweightEquiv.symm (e y))
    (s : K →ₗ[ℤ] K) (x : K ⊗[ℤ] A.Y) (y : K ⊗[ℤ] centralLattice G) :
    (toralOrbit Set.univ (lie e x y)).IsFixedBy b.weightEquiv s ↔
      (toralOrbit Set.univ (diagramToralPoint A K x)).IsFixedBy a.weightEquiv s ∧
      (toralOrbit Set.univ
        (diagramToralPoint G K ((centralLattice G).subtype.baseChange K y))).IsFixedBy
          b.weightEquiv s := by
  have horb := orbit_lie e j hroots hcoroots hA (K := K)
  constructor
  · intro h
    have hy : cenChg b s y = y := by
      have := h (lie e x y) rfl
      rw [change_lie e hstar, horb] at this
      exact this.2
    constructor
    · intro X' hX'
      obtain ⟨x', rfl⟩ := toral_bijective.2 X'
      have := h (lie e x' y) ((horb _ _ _ _).2 ⟨hX', rfl⟩)
      rw [change_lie e hstar, horb] at this
      rw [changePoint_toral]
      exact this.1
    · intro C' hC'
      obtain ⟨x'', y'', rfl⟩ := lie_surjective e j hroots hcoroots hA C'
      rw [← lie_zero e, horb, map_zero] at hC'
      obtain ⟨h1, rfl⟩ := hC'
      have hx'' : x'' = 0 := toral_injective ((eq_zero_of_orbit h1).trans (map_zero _).symm)
      subst hx''
      rw [← lie_zero e, change_lie e hstar, horb, map_zero, map_zero]
      exact ⟨rfl, hy⟩
  · rintro ⟨hX, hC⟩ U' hU'
    obtain ⟨x', y', rfl⟩ := lie_surjective e j hroots hcoroots hA U'
    rw [horb] at hU'
    obtain ⟨h1, rfl⟩ := hU'
    have hy : cenChg b s y' = y' := by
      have := hC _ rfl
      rw [← lie_zero e, change_lie e hstar, horb] at this
      exact this.2
    rw [change_lie e hstar, horb]
    refine ⟨?_, hy⟩
    have := hX (diagramToralPoint A K x') h1
    rwa [changePoint_toral] at this

end Pair

end DiagramLieCoverLattice

end Langlands.Endoscopy.Weighted
