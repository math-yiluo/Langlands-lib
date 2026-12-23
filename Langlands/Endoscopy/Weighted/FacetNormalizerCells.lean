import Langlands.Endoscopy.Weighted.FacetDoubleCosets

/-! # Conjugated full fixers and normalizer representatives of parabolic cells -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Langlands.Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj RationalLie GroupScheme.Lie.FieldLie

universe i x y r u u' w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxHeartbeats 180000

section Conjugate

variable {Γ : Type*} [Group Γ]

/-- The conjugate `n K n⁻¹`, described by membership of `n⁻¹ g n` in `K`. -/
def conjugateSubgroup (K : Subgroup Γ) (n : Γ) : Subgroup Γ where
  carrier := {g | n⁻¹ * g * n ∈ K}
  one_mem' := by
    show n⁻¹ * 1 * n ∈ K
    rw [mul_one, inv_mul_cancel]
    exact K.one_mem
  mul_mem' {a b} ha hb := by
    show n⁻¹ * (a * b) * n ∈ K
    simpa [mul_assoc] using
      K.mul_mem (show n⁻¹ * a * n ∈ K from ha) (show n⁻¹ * b * n ∈ K from hb)
  inv_mem' {a} ha := by
    show n⁻¹ * a⁻¹ * n ∈ K
    simpa [mul_assoc] using K.inv_mem (show n⁻¹ * a * n ∈ K from ha)

theorem mem_conjugateSubgroup {K : Subgroup Γ} {n g : Γ} :
    g ∈ conjugateSubgroup K n ↔ n⁻¹ * g * n ∈ K := Iff.rfl

/-- Conjugation by `n⁻¹` from the conjugate back to the original subgroup. -/
def conjugateHom (K : Subgroup Γ) (n : Γ) : conjugateSubgroup K n →* K where
  toFun g := ⟨n⁻¹ * g.val * n, g.property⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp [mul_assoc])

theorem conjugateHom_apply (K : Subgroup Γ) (n : Γ) (g : conjugateSubgroup K n) :
    (conjugateHom K n g).val = n⁻¹ * g.val * n := rfl

theorem conjugate_smul {X : Type*} [MulAction Γ X] (n g : Γ) (z : X) :
    n • ((n⁻¹ * g * n) • (n⁻¹ • z)) = g • z := by
  rw [← mul_smul, ← mul_smul]
  congr 1
  group

theorem conjugateHom_surjective (K : Subgroup Γ) (n : Γ) :
    Function.Surjective (conjugateHom K n) := by
  intro g
  have hg : n * g.val * n⁻¹ ∈ conjugateSubgroup K n := by
    show n⁻¹ * (n * g.val * n⁻¹) * n ∈ K
    rw [show n⁻¹ * (n * g.val * n⁻¹) * n = g.val by group]
    exact g.property
  exact ⟨⟨_, hg⟩, Subtype.ext (show n⁻¹ * (n * g.val * n⁻¹) * n = g.val by group)⟩

theorem conjugate_ker_map {H : Type*} [Group H] (K : Subgroup Γ) (n : Γ) (φ : K →* H) :
    ((φ.comp (conjugateHom K n)).ker.map (conjugateSubgroup K n).subtype : Set Γ) =
      (fun g => n⁻¹ * g * n) ⁻¹' (φ.ker.map K.subtype : Set Γ) := by
  ext g
  constructor
  · rintro ⟨g', hg', rfl⟩
    exact ⟨conjugateHom K n g', hg', rfl⟩
  · rintro ⟨g', hg', e⟩
    have e' : g'.val = n⁻¹ * g * n := e
    have hm : n⁻¹ * g * n ∈ K := e' ▸ g'.property
    have he : conjugateHom K n ⟨g, hm⟩ = g' := Subtype.ext e'.symm
    refine ⟨⟨g, hm⟩, ?_, rfl⟩
    show φ (conjugateHom K n ⟨g, hm⟩) = 1
    rw [he]
    exact hg'

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

theorem continuous_conjugate (n : Γ) : Continuous (fun g : Γ => n⁻¹ * g * n) :=
  (continuous_const.mul continuous_id).mul continuous_const

theorem isOpen_conjugateSubgroup {K : Subgroup Γ} (hK : IsOpen (K : Set Γ)) (n : Γ) :
    IsOpen (conjugateSubgroup K n : Set Γ) :=
  hK.preimage (continuous_conjugate n)

theorem isCompact_conjugateSubgroup {K : Subgroup Γ} (hK : IsCompact (K : Set Γ)) (n : Γ) :
    IsCompact (conjugateSubgroup K n : Set Γ) :=
  ((Homeomorph.mulLeft n⁻¹).trans (Homeomorph.mulRight n)).isCompact_preimage.mpr hK

theorem isOpen_conjugate_ker_map {H : Type*} [Group H] {K : Subgroup Γ} (φ : K →* H)
    (hφ : IsOpen (φ.ker.map K.subtype : Set Γ)) (n : Γ) :
    IsOpen ((φ.comp (conjugateHom K n)).ker.map (conjugateSubgroup K n).subtype : Set Γ) := by
  rw [conjugate_ker_map]
  exact hφ.preimage (continuous_conjugate n)

end Conjugate

section Transport

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v w' : ToralPoint D ℚ}

namespace Residual

/-- The action at depth `d` carried along an additive isomorphism of grades. -/
@[instance_reducible]
def transportAction (Z : Residual t v) (τ : ∀ d, t.grade v d ≃+ t.grade w' d) (d : ℚ) :
    DistribMulAction Z.H (t.grade w' d) where
  smul h y := τ d (h • (τ d).symm y)
  one_smul y := show τ d ((1 : Z.H) • (τ d).symm y) = y by
    rw [one_smul, AddEquiv.apply_symm_apply]
  mul_smul h h' y := show τ d ((h * h') • (τ d).symm y) =
      τ d (h • (τ d).symm (τ d (h' • (τ d).symm y))) by
    rw [AddEquiv.symm_apply_apply, mul_smul]
  smul_zero h := show τ d (h • (τ d).symm 0) = 0 by
    rw [map_zero, smul_zero, map_zero]
  smul_add h y y' := show τ d (h • (τ d).symm (y + y')) =
      τ d (h • (τ d).symm y) + τ d (h • (τ d).symm y') by
    rw [map_add, smul_add, map_add]

/-- The same finite group, acting on the grades at `w'` through `τ`. -/
def transport (Z : Residual t v) (τ : ∀ d, t.grade v d ≃+ t.grade w' d) : Residual t w' where
  H := Z.H
  action d := Z.transportAction τ d

theorem transport_smul (Z : Residual t v) (τ : ∀ d, t.grade v d ≃+ t.grade w' d) {d : ℚ}
    (h : (Z.transport τ).H) (y : t.grade w' d) :
    h • y = τ d ((show Z.H from h) • (τ d).symm y) := rfl

end Residual
end Transport

section Compact

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {v w' : ToralPoint D ℚ}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {f : C.Coordinates} {M : Residual t v}
  {τ : ∀ d, t.grade v d ≃+ t.grade w' d} {n : rationalPoints C.G}

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
private local instance pt : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
private local instance tg [LocallyOfFiniteType G.X.hom] : IsTopologicalGroup (rationalPoints G) :=
  rationalPoint_isTopologicalGroup F G

namespace Chart.GradedMotion

/-- The grade map of a graded motion computes the reduction of moved vectors. -/
theorem reduce_eq (h : Chart.GradedMotion f v w' n τ) {d : ℚ}
    (hv : (f.leading v d).range ≤ t.grade v d) (hw : (f.leading w' d).range ≤ t.grade w' d)
    (X : f.lattice v d) (X' : f.lattice w' d) (e : n • X.val = X'.val) :
    f.reduce w' d t hw X' = τ d (f.reduce v d t hv X) := by
  obtain rfl : X' = ⟨n • X.val, (h.lattice d _).mpr X.property⟩ := Subtype.ext e.symm
  exact Subtype.ext (h.leading d X _ rfl)

/-- A graded motion carries the range of the leading coefficients onto the
target grade. -/
theorem range_eq (h : Chart.GradedMotion f v w' n τ) {d : ℚ}
    (hv : (f.leading v d).range = t.grade v d) :
    (f.leading w' d).range = t.grade w' d := by
  ext b
  constructor
  · rintro ⟨X', rfl⟩
    let X : f.lattice v d := ⟨n⁻¹ • X'.val,
      (h.lattice d _).mp (by rw [smul_inv_smul]; exact X'.property)⟩
    have hX := h.leading d X ⟨f.leading v d X, hv.le ⟨X, rfl⟩⟩ rfl
    have e : (⟨n • X.val, (h.lattice d X.val).mpr X.property⟩ : f.lattice w' d) = X' :=
      Subtype.ext (smul_inv_smul n X'.val)
    rw [e] at hX
    rw [hX]
    exact (τ d _).property
  · intro hb
    obtain ⟨X, hX⟩ := hv.ge ((τ d).symm ⟨b, hb⟩).property
    refine ⟨⟨n • X.val, (h.lattice d _).mpr X.property⟩, ?_⟩
    rw [h.leading d X _ hX, AddEquiv.apply_symm_apply]

end Chart.GradedMotion

namespace Compact

theorem conjugate_stable (U : Compact f M) (h : Chart.GradedMotion f v w' n τ) (d : ℚ)
    (g : conjugateSubgroup U.K n) (X : f.lattice w' d) : g.val • X.val ∈ f.lattice w' d := by
  have hX : n⁻¹ • X.val ∈ f.lattice v d :=
    (h.lattice d _).mp (by rw [smul_inv_smul]; exact X.property)
  have hg : (n⁻¹ * g.val * n) • (n⁻¹ • X.val) ∈ f.lattice v d :=
    U.stable d (conjugateHom U.K n g) ⟨_, hX⟩
  rw [← conjugate_smul n g.val X.val]
  exact (h.lattice d _).mpr hg

theorem conjugate_equivariant (U : Compact f M) (h : Chart.GradedMotion f v w' n τ) (d : ℚ)
    (g : conjugateSubgroup U.K n) (X : f.lattice w' d) :
    f.reduce w' d t (h.range_eq (U.range_eq d)).le ⟨g.val • X.val, U.conjugate_stable h d g X⟩ =
      τ d (U.red (conjugateHom U.K n g) •
        (τ d).symm (f.reduce w' d t (h.range_eq (U.range_eq d)).le X)) := by
  have hX : n⁻¹ • X.val ∈ f.lattice v d :=
    (h.lattice d _).mp (by rw [smul_inv_smul]; exact X.property)
  have h₁ := h.reduce_eq (U.range_eq d).le (h.range_eq (U.range_eq d)).le ⟨_, hX⟩ X
    (smul_inv_smul n X.val)
  have h₂ := h.reduce_eq (U.range_eq d).le (h.range_eq (U.range_eq d)).le
    ⟨(conjugateHom U.K n g).val • n⁻¹ • X.val, U.stable d (conjugateHom U.K n g) ⟨_, hX⟩⟩
    ⟨g.val • X.val, U.conjugate_stable h d g X⟩ (conjugate_smul n g.val X.val)
  rw [h₂, h₁, AddEquiv.symm_apply_apply]
  exact congrArg (τ d) (U.equivariant d (conjugateHom U.K n g) ⟨_, hX⟩)

/-- Conjugate a compact realization by a graded motion. The finite group is
unchanged and acts on the target grades through the grade maps. -/
def conjugate (U : Compact f M) (h : Chart.GradedMotion f v w' n τ) :
    Compact f (M.transport τ) where
  K := conjugateSubgroup U.K n
  isOpen := isOpen_conjugateSubgroup U.isOpen n
  isCompact := isCompact_conjugateSubgroup U.isCompact n
  red := U.red.comp (conjugateHom U.K n)
  onto := U.onto.comp (conjugateHom_surjective U.K n)
  kerOpen := isOpen_conjugate_ker_map U.red U.kerOpen n
  range_eq d := h.range_eq (U.range_eq d)
  stable d g X := U.conjugate_stable h d g X
  equivariant d g X := U.conjugate_equivariant h d g X

theorem mem_conjugate (U : Compact f M) (h : Chart.GradedMotion f v w' n τ)
    (g : rationalPoints C.G) : g ∈ (U.conjugate h).K ↔ n⁻¹ * g * n ∈ U.K := Iff.rfl

end Compact
end Compact

section Inherited

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v w' : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v}
  {τ : ∀ d, t.grade v d ≃+ t.grade w' d} {τ₀ : ∀ d, t₀.grade v d ≃+ t₀.grade w' d}
  {n : rationalPoints Y.C.G}

namespace Inherited.At

/-- The full fixer of the target position, obtained by conjugating the full
fixer of the original position by a graded motion. -/
def conjugate (U : Y.At Z) (h : Chart.GradedMotion Y.f v w' n τ) :
    Y.At (Z.transport τ) where
  compact := U.compact.conjugate h
  full g := by
    rw [Compact.mem_conjugate, U.full, ← Chart.carries_self_iff, ← Chart.carries_self_iff]
    constructor
    · intro hg
      simpa [mul_assoc] using (h.carries.symm.trans hg).trans h.carries
    · intro hg
      simpa [mul_assoc] using (h.carries.trans hg).trans h.carries.symm

/-- Conjugating both compacts by compatible graded motions keeps the inclusion. -/
def Inclusion.conjugate {U : Y.At Z} {U₀ : Y₀.At Z₀} (i : U.Inclusion U₀)
    (h : Chart.GradedMotion Y.f v w' n τ)
    (h₀ : Chart.GradedMotion Y₀.f v w' (rationalPoints.map i.j n) τ₀) :
    (U.conjugate h).Inclusion (U₀.conjugate h₀) where
  sub := i.sub
  transport := i.transport
  j := i.j
  restricts := i.restricts
  mem g hg := by
    show (rationalPoints.map i.j n)⁻¹ * rationalPoints.map i.j g *
      rationalPoints.map i.j n ∈ U₀.compact.K
    rw [← map_inv, ← map_mul, ← map_mul]
    exact i.mem _ hg

end Inherited.At
end Inherited

section Cells

variable {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {t : Transport R k} {t₀ : Transport R₀ k} {v₀ v : ToralPoint D ℚ}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {Y : Inherited t S W v₀ e P} {Z : Residual t v}
  {Y₀ : Inherited t₀ S W v₀ e P} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀}

/-- The data of a cell motion that do not involve finite groups: the target
position and the grade maps for the two transports. -/
structure CellTarget (t : Transport R k) (t₀ : Transport R₀ k) (v : ToralPoint D ℚ) where
  target : ToralPoint D ℚ
  position : t.Position target
  outerPosition : t₀.Position target
  admissible : ∀ d, t.Admissible v d → t.Admissible target d
  move : ∀ d, t.grade v d ≃+ t.grade target d
  outerMove : ∀ d, t₀.grade v d ≃+ t₀.grade target d

namespace CellTarget

/-- The cell motion whose finite groups are the given ones, acting on the
target grades through the grade maps. -/
def motion (c : CellTarget t t₀ v) (Z : Residual t v) (Z₀ : Residual t₀ v) :
    CellMotion t t₀ v where
  target := c.target
  position := c.position
  outerPosition := c.outerPosition
  admissible := c.admissible
  move := c.move
  outerMove := c.outerMove
  residual := Z.transport c.move
  outerResidual := Z₀.transport c.outerMove

/-- An integral element realizing the target with the grade maps, in the
ambient chart and, through the inclusion, in the enclosing chart. -/
def Realizes {U : Y.At Z} (i : U.Inclusion U₀) (c : CellTarget t t₀ v)
    (n : rationalPoints Y.C.G) : Prop :=
  n ∈ Y.base.model.integralPoints ∧ Chart.GradedMotion Y.f v c.target n c.move ∧
    Chart.GradedMotion Y₀.f v c.target (rationalPoints.map i.j n) c.outerMove

/-- The representative whose compacts are the conjugates of the original
full fixers. -/
def representative {U : Y.At Z} (i : U.Inclusion U₀) (c : CellTarget t t₀ v)
    {n : rationalPoints Y.C.G} (h : c.Realizes i n) :
    Inherited.Representative i (c.motion Z Z₀) where
  n := n
  integral := h.1
  graded := h.2.1
  outerGraded := h.2.2
  moved := U.conjugate h.2.1
  outerMoved := U₀.conjugate h.2.2
  inclusion := i.conjugate h.2.1 h.2.2
  same := rfl

theorem representative_n {U : Y.At Z} (i : U.Inclusion U₀) (c : CellTarget t t₀ v)
    {n : rationalPoints Y.C.G} (h : c.Realizes i n) : (c.representative i h).n = n := rfl

end CellTarget
end Cells

/-- Integral representatives of the parabolic double cosets, realizing
common targets and grade maps in both fields (Waldspurger C Lemma 3.11 and
§§3.8–3.9). -/
def NormalizerCellsStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {I R R₀ S T q : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {F' : Type u'} [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    {A' : FieldFrame k F'} {B' : TameFrame A'} {P' : TameGrading B'}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I}
    {t₀ : Transport R₀ k} {t : Transport R k} {v₀ v : ToralPoint D ℚ} {N : ℕ},
    WaldspurgerGood N (ringChar k) → Module.finrank ℤ D.X ≤ N →
    t₀.Invariant e → t₀.Position v₀ → t₀.Position v →
    t.Invariant e → t.Position v₀ → t.Position v →
    ∀ {Y : Inherited t S W v₀ e P} {Y' : Inherited t S W v₀ e P'}
      {Y₀ : Inherited t₀ S W v₀ e P} {Y₀' : Inherited t₀ S W v₀ e P'}
      {Z : Residual t v} {Z₀ : Residual t₀ v} {U₀ : Y₀.At Z₀} {U₀' : Y₀'.At Z₀}
      (J : Y.Parabolic T q) (J' : Y'.Parabolic T q)
      (U : Y.At Z) (U' : Y'.At Z) (i : U.Inclusion U₀) (i' : U'.Inclusion U₀'),
    ∃ (b : ℕ) (c : Fin b → CellTarget t t₀ v) (n : Fin b → rationalPoints Y.C.G)
      (n' : Fin b → rationalPoints Y'.C.G),
      (∀ j, (c j).Realizes i (n j)) ∧ (∀ j, (c j).Realizes i' (n' j)) ∧
      (∀ g, ∃! j, g ∈ J.cell U (n j)) ∧ ∀ g, ∃! j, g ∈ J'.cell U' (n' j)

end Langlands.Endoscopy.Weighted.Facet
