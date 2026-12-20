import Langlands.Endoscopy.Weighted.DiagramInnerClass
import Langlands.Endoscopy.Weighted.StableToralClassProof
import Langlands.Endoscopy.Weighted.RegularParameterProof
import Langlands.Endoscopy.Weighted.ToralAlgorithm

/-! # Endoscopic transfer to the Levi in an inner form of the ambient cover: proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality Nonstandard CentralProjection
open scoped TensorProduct

namespace DiagramInnerClassProof

section Lattice

variable {D : BasedDatum.{0,0,0}} {K : Type} [Field K]

/-- The full Weyl group permutes the roots, so regularity is constant on
full Weyl orbits. -/
theorem toralRegular_weylPoint {w : D.X ≃ₗ[ℤ] D.X} (hw : w ∈ leviWeyl D Set.univ)
    {X : ToralPoint D K} (hX : ToralRegular X) : ToralRegular (weylPoint w X) := by
  rw [leviWeyl_univ] at hw
  obtain ⟨e, rfl⟩ := hw
  intro j
  obtain ⟨i, rfl⟩ := e.val.indexEquiv.surjective j
  change weylPoint e.val.weightEquiv X _ ≠ 0
  rw [weylPoint_root]
  exact hX i

theorem toralRegular_of_orbit {X Y : ToralPoint D K}
    (ho : toralOrbit Set.univ X = toralOrbit Set.univ Y) (hX : ToralRegular X) :
    ToralRegular Y := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp ho
  exact toralRegular_weylPoint hw hX

/-- A pure tensor is evaluated on a character by the integral pairing. -/
theorem diagramToralPoint_tmul (c : K) (y : D.Y) (χ : D.X) :
    diagramToralPoint D K (c ⊗ₜ[ℤ] y) χ = c * (D.datum.toLinearMap χ y : K) := by
  simp [diagramToralPoint]

/-- Scalar extended cocharacters of the connected centre are killed by every root. -/
theorem diagramToralPoint_central (i : D.I) (z : DiagramCenter K D) :
    diagramToralPoint D K ((centralLattice D).subtype.baseChange K z) (D.datum.root i) = 0 := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, diagramToralPoint_tmul]
    have hy : D.datum.root' i y.val = 0 := by
      have hm := y.property
      simp only [centralLattice, Submodule.mem_iInf, LinearMap.mem_ker] at hm
      exact hm i
    simp only [Submodule.subtype_apply]
    rw [show D.datum.toLinearMap (D.datum.root i) y.val = 0 from hy]
    simp
  | add x y hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_zero]

end Lattice

section Inner

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p : DiagramPinned F K} {L : DiagramLieData m a h b g}

/-- Conjugation of lattice automorphisms by the character comparison. -/
def conj (I : DiagramInnerData L p) :
    (h.datum.X ≃ₗ[ℤ] h.datum.X) →* (p.datum.X ≃ₗ[ℤ] p.datum.X) where
  toFun w := I.pull.trans (w.trans I.pull.symm)
  map_one' := by ext; simp
  map_mul' v w := by ext; simp

variable (I : DiagramInnerData L p)

/-- The character comparison intertwines the reflections in identified roots. -/
theorem pull_reflection (i : h.datum.I) (χ : p.datum.X) :
    I.pull (p.datum.datum.reflection (I.index i) χ) =
      h.datum.datum.reflection i (I.pull χ) := by
  have hc : h.datum.datum.coroot' i (I.pull χ) = p.datum.datum.coroot' (I.index i) χ := by
    change h.datum.datum.toLinearMap.flip _ _ = p.datum.datum.toLinearMap.flip _ _
    rw [LinearMap.flip_apply, LinearMap.flip_apply, I.pairing, I.coroots]
  rw [RootPairing.reflection_apply, RootPairing.reflection_apply, map_sub, map_smul, I.roots, hc]

theorem conj_reflection (i : h.datum.I) :
    conj I (h.datum.datum.reflection i) = p.datum.datum.reflection (I.index i) := by
  ext χ
  change I.pull.symm (h.datum.datum.reflection i (I.pull χ)) = _
  rw [LinearEquiv.symm_apply_eq, pull_reflection]

/-- Conjugation carries the Weyl group of `h` into the Weyl group of `p`. -/
theorem conj_mem {w : h.datum.X ≃ₗ[ℤ] h.datum.X} (hw : w ∈ leviWeyl h.datum Set.univ) :
    conj I w ∈ leviWeyl p.datum Set.univ := by
  have hle : leviWeyl h.datum Set.univ ≤ (leviWeyl p.datum Set.univ).comap (conj I) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, -, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_comap, conj_reflection]
    exact Subgroup.subset_closure ⟨I.index i, Set.mem_univ _, rfl⟩
  exact hle hw

theorem point_weylPoint (w : h.datum.X ≃ₗ[ℤ] h.datum.X) (t : ToralPoint h.datum K) :
    I.point (weylPoint w t) = weylPoint (conj I w) (I.point t) := by
  ext χ
  change t (w.symm (I.pull χ)) = t (I.pull ((I.pull.trans (w.trans I.pull.symm)).symm χ))
  simp

/-- Transport respects full Weyl orbits. -/
theorem orbit_point {t t' : ToralPoint h.datum K}
    (ho : toralOrbit Set.univ t = toralOrbit Set.univ t') :
    toralOrbit Set.univ (I.point t) = toralOrbit Set.univ (I.point t') := by
  obtain ⟨w, hw, rfl⟩ := toralOrbit_eq_iff.mp ho
  rw [point_weylPoint]
  exact toralOrbit_eq_iff.mpr ⟨conj I w, conj_mem I hw, rfl⟩

/-- Transport respects Galois invariance of full Weyl orbits. -/
theorem fixed_point {t : ToralPoint h.datum K} (ht : IsFixedToralClass h.pin t) :
    IsFixedToralClass p.pin (I.point t) := by
  intro σ X hX
  let sp := (pinningStar p.pin σ).val
  let sh := (pinningStar h.pin σ).val
  let s := σ.toAddEquiv.toAddMonoidHom.toIntLinearMap
  have hn : ∀ w ∈ leviWeyl p.datum Set.univ,
      sp.weightEquiv * w * sp.weightEquiv⁻¹ ∈ leviWeyl p.datum Set.univ :=
    fun w hw => conj_mem_leviWeyl sp (Set.image_univ_of_surjective sp.indexEquiv.surjective) hw
  obtain ⟨w, hw⟩ := I.star σ
  have hW : w.val.weightEquiv ∈ leviWeyl p.datum Set.univ := by
    rw [leviWeyl_univ]
    exact ⟨w, rfl⟩
  have hmul : (w.val * sp).weightEquiv = w.val.weightEquiv * sp.weightEquiv :=
    map_mul (RootPairing.Equiv.weightHom p.datum.datum) w.val sp
  have hpull : ∀ χ, I.pull ((w.val.weightEquiv * sp.weightEquiv).symm χ) =
      sh.weightEquiv.symm (I.pull χ) := by
    intro χ
    rw [LinearEquiv.eq_symm_apply, ← hmul, ← hw, hmul, LinearEquiv.apply_symm_apply]
  have hkey : changePoint (w.val.weightEquiv * sp.weightEquiv) s (I.point t) =
      I.point (changePoint sh.weightEquiv s t) := by
    ext χ
    change s (t (I.pull ((w.val.weightEquiv * sp.weightEquiv).symm χ))) =
      s (t (sh.weightEquiv.symm (I.pull χ)))
    rw [hpull]
  change toralOrbit Set.univ (changePoint sp.weightEquiv s X) = toralOrbit Set.univ (I.point t)
  rw [toralOrbit_changePoint hn s hX, ← toralOrbit_weylPoint hW, ← changePoint_mul, hkey]
  exact orbit_point I (ht σ t rfl)

/-- Evaluating on the scalar extended cocharacter comparison. -/
theorem point_diagramToralPoint (z : K ⊗[ℤ] h.datum.Y) :
    I.point (diagramToralPoint h.datum K z) =
      diagramToralPoint p.datum K
        (((I.inner.toLinearMap.comp L.C.h.toLinearMap).baseChange K) z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c y =>
    ext χ
    rw [LinearMap.baseChange_tmul]
    change diagramToralPoint h.datum K (c ⊗ₜ y) (I.pull χ) = _
    rw [diagramToralPoint_tmul, diagramToralPoint_tmul, I.pairing]
    rfl
  | add x y hx hy =>
    rw [map_add, map_add, map_add, ← hx, ← hy]
    simp only [DiagramInnerData.point, LinearMap.add_comp]

/-- The roots of `p` restrict from the roots of the barred ambient group. -/
theorem inner_eval (j : p.datum.I) (x : K ⊗[ℤ] L.E.Y) :
    diagramToralPoint p.datum K (I.inner.toLinearMap.baseChange K x) (p.datum.datum.root j) =
      diagramToralPoint g.datum K (L.C.e.baseChange K x)
        (g.datum.datum.root (I.ambient j)) := by
  induction x using TensorProduct.inductionOn with
  | tmul c y =>
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul, diagramToralPoint_tmul,
      diagramToralPoint_tmul]
    have hy := I.ambientRoot j y
    simp only [RootPairing.root', LinearEquiv.coe_coe] at hy ⊢
    rw [hy]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, hx, hy]

/-- The ambient coordinates are the image of the barred coordinates plus the
ambient central term. -/
theorem second_eq (u : K ⊗[ℤ] b.datum.Y) (v : DiagramCenter K h.datum)
    (w : DiagramCenter K g.datum) :
    diagramSecondCoordinates K L.C (u, (v, w)) =
      L.C.e.baseChange K (L.C.h.toLinearMap.baseChange K (diagramBarredCoordinates K L.C (u, v))) +
        (centralLattice g.datum).subtype.baseChange K w := by
  have h₁ : L.C.e.comp (L.C.h.toLinearMap.comp
      (L.C.h.symm.toLinearMap.comp L.T.e₂.toIntLinearMap)) =
      L.C.e.comp L.T.e₂.toIntLinearMap := by
    ext y
    simp
  simp only [diagramSecondCoordinates, diagramCentralSum, diagramBarredCoordinates,
    LinearMap.coprod_apply, map_add, add_assoc]
  congr 1
  · rw [← h₁, LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    rfl
  · rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp]
    rfl

end Inner

end DiagramInnerClassProof

open DiagramInnerClassProof in
/-- Endoscopic transfer of regular toral classes to the Levi of an inner form
of the simply connected ambient cover. -/
theorem diagramInnerClass : DiagramInnerClassStatement := by
  intro F K _ _ _ _ _ m a h b g p L I
  refine ⟨fun t t' ho => orbit_point I ho, fun t ht => fixed_point I ht, ?_⟩
  intro u v w hreg t U
  have hpoint : I.point t = diagramToralPoint p.datum K
      (((I.inner.toLinearMap.comp L.C.h.toLinearMap).baseChange K)
        (diagramBarredCoordinates K L.C (u, v))) :=
    point_diagramToralPoint I _
  have hregp : ToralRegular (I.point t) := by
    intro j
    have hj := hreg (I.ambient j)
    rw [second_eq, map_add, LinearMap.add_apply, diagramToralPoint_central, add_zero,
      ← inner_eval] at hj
    rw [hpoint, LinearMap.baseChange_comp]
    exact hj
  have hregt : ToralRegular t := by
    intro i
    have hi := hregp (I.index i)
    change t (I.pull _) ≠ 0 at hi
    rwa [I.roots] at hi
  refine ⟨hpoint, hregp, hregt, fun hU => ?_⟩
  have hS := stableToralClassRational h.pin t hregt
  have hSp := stableToralClassRational p.pin (I.point t) hregp
  have hfix : IsFixedToralClass p.pin (I.point t) := fixed_point I (hS.1 hU)
  have hclass : I.classOf U = stableToralClass p.pin (I.point t) := by
    ext X
    constructor
    · rintro ⟨t', ⟨Y, hYU, hYt'⟩, hX⟩
      have ho : toralOrbit Set.univ t = toralOrbit Set.univ t' :=
        ((hS.2.2 Y hYU).2 t').mp hYt'
      have ho' := orbit_point I ho
      have hreg' : ToralRegular (I.point t') := toralRegular_of_orbit ho' hregp
      exact (((stableToralClassRational p.pin (I.point t') hreg').2.2 X hX).2
        (I.point t)).mpr ho'.symm
    · intro hX
      obtain ⟨Y, hY⟩ := hU
      exact ⟨t, ⟨Y, hY, hY⟩, hX⟩
  refine ⟨hfix, hclass, fun hq => ?_, fun X hX X' => ?_⟩
  · rw [hclass]
    exact hSp.2.1 hq hfix
  · rw [hclass] at hX ⊢
    exact (hSp.2.2 X hX).1 X'

end Langlands.Endoscopy.Weighted
