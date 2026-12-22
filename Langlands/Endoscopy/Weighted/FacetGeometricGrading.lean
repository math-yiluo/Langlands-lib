import Langlands.Endoscopy.Weighted.FacetSplitChart
import Langlands.Endoscopy.Weighted.FacetModelTame

/-! # The geometric cyclic grading of the common Lie grades -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open Henniart.Laumon

universe r

variable {k : Type r} [Field k]

namespace TameOperator

omit [Field k] in
private theorem component_pow' {L : Type*} [Field L] {p : ℕ} (ζ : TameRoots L p)
    (e : TameIndex p) : ζ.component e ^ e.val = 1 := by
  have h := (Subtype.property (p := fun x => x ∈ tameRootsSubgroup L p) ζ).1 e
  rw [TameRoots.component, ← Units.val_pow_eq_pow_val, h, Units.val_one]

private theorem num_add_intCast (q : ℚ) (n : ℤ) : (q + n).num = q.num + n * q.den := by
  have h := Rat.add_num_den' q (n : ℚ)
  simp only [Rat.num_intCast, Rat.den_intCast, Nat.cast_one, mul_one, Rat.add_intCast_den] at h
  have hd : (q.den : ℤ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  apply mul_right_cancel₀ hd
  linear_combination h

/-- The inertia multiplier depends only on the depth modulo the integers. -/
theorem multiplier_add_intCast (τ : TameOperator k) (s : ℚ) (n : ℤ) :
    τ.multiplier (s + n) = τ.multiplier s := by
  have hden : (s + n).den = s.den := Rat.add_intCast_den s n
  unfold multiplier
  by_cases hs : ringChar k ∣ s.den
  · rw [dite_eq_right (by rw [hden]; exact not_not.mpr hs), dite_eq_right (not_not.mpr hs)]
  · rw [dite_eq_left (by rw [hden]; exact hs), dite_eq_left hs]
    have he : tameDen (s + n) (by rw [hden]; exact hs) = tameDen s hs := Subtype.ext hden
    have hz : τ.zeta.component (tameDen s hs) ≠ 0 := by
      intro h0
      have := component_pow' τ.zeta (tameDen s hs)
      rw [h0, zero_pow (tameDen s hs).prop.1.ne'] at this
      exact zero_ne_one this
    rw [he, num_add_intCast, zpow_add₀ hz, mul_comm (n : ℤ), zpow_mul, zpow_natCast]
    change _ * ((τ.zeta.component (tameDen s hs)) ^ (tameDen s hs).val) ^ n = _
    rw [component_pow', one_zpow, mul_one]

/-- The action on a graded line depends only on the depth modulo the integers. -/
theorem onGrade_add_intCast (τ : TameOperator k) (s : ℚ) (n : ℤ) :
    τ.onGrade (s + n) = τ.onGrade s := by
  unfold onGrade
  rw [multiplier_add_intCast]

end TameOperator

namespace Facet

open Nonstandard

universe i x y

variable {D : BasedDatum.{i,x,y}} {R : Set D.I}

theorem rootDepth_add_intCast (v : ToralPoint D ℚ) (d : ℚ) (n : ℤ) (a : R) :
    rootDepth v (d + n) a = rootDepth v d a + n := by
  unfold rootDepth
  ring

/-- Periodicity of the common grades: depths differing by an integer have
    the same simultaneous fixed vectors. -/
theorem Transport.grade_add_intCast (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ) (n : ℤ) :
    t.grade v (d + n) = t.grade v d := by
  ext z
  change ((ringChar k ∣ (d + n).den → z.1 = 0) ∧
    (∀ a : R, ringChar k ∣ (rootDepth v (d + n) a).den → z.2 a = 0) ∧
    (∀ (τ : TameOperator k) (χ : D.X), z.1 (t.weight τ χ) = τ.onGrade (d + n) (z.1 χ)) ∧
    (∀ (τ : TameOperator k) (a : R), z.2 (t.index τ a) =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v (d + n) a) (z.2 a))) ↔
    ((ringChar k ∣ d.den → z.1 = 0) ∧
    (∀ a : R, ringChar k ∣ (rootDepth v d a).den → z.2 a = 0) ∧
    (∀ (τ : TameOperator k) (χ : D.X), z.1 (t.weight τ χ) = τ.onGrade d (z.1 χ)) ∧
    (∀ (τ : TameOperator k) (a : R), z.2 (t.index τ a) =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (z.2 a)))
  simp only [rootDepth_add_intCast, Rat.add_intCast_den, TameOperator.onGrade_add_intCast]

/-- The inertia-fixed graded coordinates: the same vanishing conditions as
    `Transport.grade`, with the descent equations imposed only for the tame
    operators acting trivially on the residue field. -/
def Transport.geometricGrade (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ) :
    Submodule (AlgebraicClosure k) (Residues R k) where
  carrier := {z |
    (ringChar k ∣ d.den → z.1 = 0) ∧
    (∀ a : R, ringChar k ∣ (rootDepth v d a).den → z.2 a = 0) ∧
    (∀ (τ : TameOperator k), τ.gamma = 1 → ∀ χ : D.X,
      z.1 (t.weight τ χ) = τ.onGrade d (z.1 χ)) ∧
    (∀ (τ : TameOperator k), τ.gamma = 1 → ∀ a : R, z.2 (t.index τ a) =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (z.2 a))}
  zero_mem' := by simp
  add_mem' := by
    rintro z w ⟨hz, hz', ez, ez'⟩ ⟨hw, hw', ew, ew'⟩
    exact ⟨fun h => by simp [hz h, hw h], fun a h => by simp [hz' a h, hw' a h],
      fun τ hτ χ => by simp [ez τ hτ, ew τ hτ], fun τ hτ a => by simp [ez' τ hτ, ew' τ hτ, mul_add]⟩
  smul_mem' := by
    rintro c z ⟨hz, hz', ez, ez'⟩
    refine ⟨fun h => by simp [hz h], fun a h => by simp [hz' a h], fun τ hτ χ => ?_,
      fun τ hτ a => ?_⟩
    · change c * z.1 (t.weight τ χ) = τ.multiplier d * τ.gamma (c * z.1 χ)
      rw [ez τ hτ]
      change c * (τ.multiplier d * τ.gamma (z.1 χ)) = τ.multiplier d * τ.gamma (c * z.1 χ)
      rw [hτ]
      simp only [AlgEquiv.one_apply]
      ring
    · change c * z.2 (t.index τ a) = (t.residue τ a : AlgebraicClosure k) *
        (τ.multiplier (rootDepth v d a) * τ.gamma (c * z.2 a))
      rw [ez' τ hτ]
      change c * ((t.residue τ a : AlgebraicClosure k) * (τ.multiplier (rootDepth v d a) *
        τ.gamma (z.2 a))) = (t.residue τ a : AlgebraicClosure k) *
        (τ.multiplier (rootDepth v d a) * τ.gamma (c * z.2 a))
      rw [hτ]
      simp only [AlgEquiv.one_apply]
      ring

theorem Transport.grade_le_geometricGrade (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ) :
    t.grade v d ≤ (t.geometricGrade v d).toAddSubgroup := by
  rintro z ⟨h₁, h₂, h₃, h₄⟩
  exact ⟨h₁, h₂, fun τ _ => h₃ τ, fun τ _ => h₄ τ⟩

/-- Periodicity of the inertia-fixed grades. -/
theorem Transport.geometricGrade_add_intCast (t : Transport R k) (v : ToralPoint D ℚ) (d : ℚ)
    (n : ℤ) : t.geometricGrade v (d + n) = t.geometricGrade v d := by
  ext z
  change ((ringChar k ∣ (d + n).den → z.1 = 0) ∧
    (∀ a : R, ringChar k ∣ (rootDepth v (d + n) a).den → z.2 a = 0) ∧
    (∀ (τ : TameOperator k), τ.gamma = 1 → ∀ χ : D.X,
      z.1 (t.weight τ χ) = τ.onGrade (d + n) (z.1 χ)) ∧
    (∀ (τ : TameOperator k), τ.gamma = 1 → ∀ a : R, z.2 (t.index τ a) =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v (d + n) a) (z.2 a))) ↔
    ((ringChar k ∣ d.den → z.1 = 0) ∧
    (∀ a : R, ringChar k ∣ (rootDepth v d a).den → z.2 a = 0) ∧
    (∀ (τ : TameOperator k), τ.gamma = 1 → ∀ χ : D.X,
      z.1 (t.weight τ χ) = τ.onGrade d (z.1 χ)) ∧
    (∀ (τ : TameOperator k), τ.gamma = 1 → ∀ a : R, z.2 (t.index τ a) =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a) (z.2 a)))
  simp only [rootDepth_add_intCast, Rat.add_intCast_den, TameOperator.onGrade_add_intCast]

section Model

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo GradedNilpotent
open scoped CategoryTheory.MonObj GeometricLie

universe u

variable {W : Set D.I}

local notation "kbar" => AlgebraicClosure k
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k kbar)) G

local instance modelAffineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k kbar))
  infer_instance

variable (k) in
/-- The arithmetic Frobenius `z ↦ z ^ q` of the algebraic closure of a finite field. -/
def arithmeticFrobenius [Finite k] : Gal(AlgebraicClosure k/k) :=
  letI := Fintype.ofFinite k
  FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)

variable (k) in
/-- The tame operator given by the arithmetic Frobenius with trivial inertia part. -/
def frobeniusOperator [Finite k] : TameOperator k := ⟨arithmeticFrobenius k, 1⟩

/-- The semilinear action of a tame operator on all graded coordinates. When
the operator has trivial inertia part, its fixed points are cut out by the
descent equations of `Transport.grade` for this operator. -/
def Transport.frobenius (t : Transport R k) (τ : TameOperator k) (z : Residues R k) :
    Residues R k :=
  ((τ.gamma.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap.comp z.1).comp
      (t.weight τ).symm.toLinearMap,
    fun b => (t.residue τ ((t.index τ).symm b) : AlgebraicClosure k) *
      τ.gamma (z.2 ((t.index τ).symm b)))

/-- With trivial inertia part the multiplier is one at every depth. -/
theorem TameOperator.multiplier_eq_one_of_zeta (τ : TameOperator k) (h : τ.zeta = 1) (s : ℚ) :
    τ.multiplier s = 1 := by
  unfold TameOperator.multiplier
  split_ifs with hs
  · rfl
  · rw [h]
    change ((1 : (AlgebraicClosure k)ˣ) : AlgebraicClosure k) ^ s.num = 1
    rw [Units.val_one, one_zpow]

/-- The common grades consist of vectors fixed by the semilinear action of
every tame operator with trivial inertia part. -/
theorem Transport.frobenius_eq_of_mem_grade (t : Transport R k) (v : ToralPoint D ℚ) {d : ℚ}
    {τ : TameOperator k} (hτ : τ.zeta = 1) {z : Residues R k} (hz : z ∈ t.grade v d) :
    t.frobenius τ z = z := by
  obtain ⟨_, _, h₃, h₄⟩ := hz
  refine Prod.ext ?_ ?_
  · refine LinearMap.ext fun χ => ?_
    have e := h₃ τ ((t.weight τ).symm χ)
    rw [LinearEquiv.apply_symm_apply, TameOperator.onGrade,
      TameOperator.multiplier_eq_one_of_zeta τ hτ, one_smul] at e
    exact e.symm
  · funext b
    have e := h₄ τ ((t.index τ).symm b)
    rw [Equiv.apply_symm_apply, TameOperator.onGrade,
      TameOperator.multiplier_eq_one_of_zeta τ hτ, one_smul] at e
    exact e.symm

namespace SplitChart

variable (S : SplitChart R k)

/-- An automorphism of the geometric group acting on geometric points. -/
def autPoints (α : CategoryTheory.Aut (extG S.G)) (x : GeometricLie.Points kbar S.G) :
    GeometricLie.Points kbar S.G :=
  Lie.affineBaseChangeEquiv k kbar S.G kbar
    ((Lie.affineBaseChangeEquiv k kbar S.G kbar).symm x ≫ α.asIso.hom.hom.hom)

/-- An automorphism of the geometric group acting on the geometric Lie algebra. -/
def autLie (α : CategoryTheory.Aut (extG S.G)) :
    Additive (lieKernel S.G kbar) →ₗ[kbar] Additive (lieKernel S.G kbar) :=
  (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).toLinearMap ∘ₗ
    Lie.targetMapLinear α.asIso.hom kbar ∘ₗ
      (Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm.toLinearMap

end SplitChart

variable [Finite k]

/-- A geometric cyclic grading for the transport `t` at the position `v`:
a split reductive group over the residue field with split coordinates
normalized by the words `w`, an automorphism `θ` of order dividing `m` of its
base change to the algebraic closure, the full fixed group of the induced
action of the `m`-th roots of unity, and the identification of the
`n`-th graded piece with the inertia-fixed coordinates of depth `d` when
`d * m = n`. Every inertia-invariant integral direction `w` gives a
cocharacter of the fixed group whose weight spaces on the coordinates are cut
out by the values of `w` on the roots. The Frobenius twist `φ = ϑ ∘ Ad(g)` gives the semilinear
compatibility: `φ ∘ Frob` acts on coordinates through `t.frobenius` and
conjugates `θ` to `θ ^ q`. -/
structure GeometricGrading (t : Transport R k) (v : ToralPoint D ℚ) (w : Words W) where
  S : SplitChart R k
  norm : S.NormalizedBy w
  rational : S.Rational
  rank : splitRank (extG S.G) ≤ (Module.finrank ℤ D.X : ℕ∞)
  m : ℕ
  [nz : NeZero m]
  unit : (m : k) ≠ 0
  ζ : AlgebraicClosure k
  primitive : IsPrimitiveRoot ζ m
  θ : CategoryTheory.Aut (extG S.G)
  order : θ ^ m = 1
  C : GroupScheme (Spec (CommRingCat.of (AlgebraicClosure k)))
  [smooth : Smooth C.X.hom]
  [affineC : IsAffineHom C.X.hom]
  j : C ⟶ extG S.G
  fixed : (FiniteOrderAction.rootsAction (AlgebraicClosure k) m primitive θ order).fixedSubgroup.IsRepresentedBy j
  closed : IsClosedSubgroup j
  grade (d : ℚ) (n : ℤ) : d * m = n → ∀ z : Residues R k,
    ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z) ∈
      GradedNilpotent.grade (FiniteOrderAction.rootsAction (AlgebraicClosure k) m primitive θ order)
        (n : ZMod m) ↔ z ∈ t.geometricGrade v d)
  support (d : ℚ) (z : Residues R k) : z ∈ t.geometricGrade v d → z ≠ 0 → ∃ n : ℤ, d * m = n
  torus (w : D.X →ₗ[ℤ] ℤ)
      (hw : ∀ τ : TameOperator k, τ.gamma = 1 → ∀ χ : D.X, w (t.weight τ χ) = w χ) :
    ∃ ν : (Gm (Spec (CommRingCat.of (AlgebraicClosure k)))).toGrp ⟶ C,
      ∀ (n : ℤ) (z : Residues R k),
        ((Lie.kernelBaseChangeLinearEquiv k kbar S.G kbar).symm (S.expand z) ∈
            weightSpace (ν ≫ j) (Gm.powerHom (Spec (CommRingCat.of (AlgebraicClosure k))) n) ↔
          (n ≠ 0 → z.1 = 0) ∧ ∀ a : R, w (D.datum.root a) ≠ n → z.2 a = 0)
  twist : S.p.toSplitPinning.basedRootDatumAut
  twistOrder : IsOfFinOrder twist
  conj : GeometricLie.Points (AlgebraicClosure k) S.G
  frobeniusLie (z : Residues R k) :
    S.autLie (S.p.toSplitPinning.basedRootDatumAutLift twist)
      (adjoint S.G kbar conj (arithmeticFrobenius k • S.expand z)) =
        S.expand (t.frobenius (frobeniusOperator k) z)
  frobeniusPoints (x : GeometricLie.Points (AlgebraicClosure k) S.G) :
    S.autPoints (S.p.toSplitPinning.basedRootDatumAutLift twist)
        (conj * (arithmeticFrobenius k • S.autPoints θ x) * conj⁻¹) =
      S.autPoints (θ ^ Nat.card k) (S.autPoints (S.p.toSplitPinning.basedRootDatumAutLift twist)
        (conj * (arithmeticFrobenius k • x) * conj⁻¹))

attribute [instance] GeometricGrading.nz GeometricGrading.smooth GeometricGrading.affineC

namespace GeometricGrading

variable {t : Transport R k} {v : ToralPoint D ℚ} {w : Words W} (Γ : GeometricGrading t v w)

/-- The action of the `m`-th roots of unity through `θ`. -/
def action : AutomorphicAction (FiniteOrderAction.rootsGroup (AlgebraicClosure k) Γ.m) (extG Γ.S.G) :=
  FiniteOrderAction.rootsAction (AlgebraicClosure k) Γ.m Γ.primitive Γ.θ Γ.order

/-- Common grades land in the corresponding graded piece of the geometric
grading. -/
theorem expand_mem_grade {d : ℚ} {n : ℤ} (h : d * Γ.m = n) {z : Residues R k}
    (hz : z ∈ t.grade v d) :
    (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm (Γ.S.expand z) ∈
      GradedNilpotent.grade Γ.action (n : ZMod Γ.m) :=
  (Γ.grade d n h z).mpr (t.grade_le_geometricGrade v d hz)

/-- The Frobenius twist `φ = ϑ ∘ Ad(g)` on geometric points. -/
def twistPoints (x : GeometricLie.Points (AlgebraicClosure k) Γ.S.G) :
    GeometricLie.Points (AlgebraicClosure k) Γ.S.G :=
  Γ.S.autPoints (Γ.S.p.toSplitPinning.basedRootDatumAutLift Γ.twist) (Γ.conj * x * Γ.conj⁻¹)

end GeometricGrading

variable {t : Transport R k} {v : ToralPoint D ℚ} {M : Residual t v}

/-- A residual grading descends from a geometric grading: after extension of
scalars to the algebraic closure its group is isomorphic to the geometric
group, compatibly with the graded Lie identifications, the full fixed groups
with their inclusions, and the Frobenius structures, where the Frobenius of
the geometric group is twisted by `φ`. -/
def Residual.Grading.Descends (L : M.Grading) (Γ : GeometricGrading t v w) : Prop :=
  ∃ (ψ : (GroupScheme.baseChange (algebraBaseMap k kbar)).obj L.G ≅ extG Γ.S.G)
    (ψC : (GroupScheme.baseChange (algebraBaseMap k kbar)).obj L.C ≅ Γ.C),
    L.m = Γ.m ∧
    (∀ (d : ℚ) (X : t.grade v d),
      Lie.targetMapLinear ψ.hom kbar ((Lie.kernelBaseChangeLinearEquiv k kbar L.G kbar).symm
        (GeometricLie.extend kbar L.G (L.lie d X)).val) =
          (Lie.kernelBaseChangeLinearEquiv k kbar Γ.S.G kbar).symm (Γ.S.expand X.val)) ∧
    (GroupScheme.baseChange (algebraBaseMap k kbar)).map L.j ≫ ψ.hom = ψC.hom ≫ Γ.j ∧
    ∀ x : GeometricLie.Points kbar L.G,
      Lie.affineBaseChangeEquiv k kbar Γ.S.G kbar
          ((Lie.affineBaseChangeEquiv k kbar L.G kbar).symm (arithmeticFrobenius k • x) ≫
            ψ.hom.hom.hom) =
        Γ.twistPoints (arithmeticFrobenius k • Lie.affineBaseChangeEquiv k kbar Γ.S.G kbar
          ((Lie.affineBaseChangeEquiv k kbar L.G kbar).symm x ≫ ψ.hom.hom.hom))

end Model

section Compatibility

universe u

/-- At positions with tame root values, every transport realized by a chart
normalized by words `w` has a geometric cyclic grading with these words. -/
def GeometricGradingStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {W R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {C : Chart R P} {w : Words W} {t : Transport R k} {v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    C.NormalizedBy w → C.Realizes t → t.Position v →
    (∀ a : R, ¬ ringChar k ∣ (v (D.datum.root a)).den) →
    Nonempty (GeometricGrading t v w)

end Compatibility

end Facet
end Langlands.Endoscopy.Weighted
