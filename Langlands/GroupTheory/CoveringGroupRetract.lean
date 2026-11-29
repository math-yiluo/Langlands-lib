import Langlands.GroupTheory.CoveringBaseChange
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.Group.Basic

/-! # Extending a covering group from a deformation retract -/

namespace Langlands

open Topology unitInterval

/-- A continuous retraction onto a subgroup and a strong deformation from the retraction
    to the identity, along the fibres of the retraction. -/
structure CoveringGroupRetraction {K G : Type*} [Group K] [Group G]
    [TopologicalSpace K] [TopologicalSpace G] (i : K →* G) where
  continuous_inclusion : Continuous i
  retract : C(G, K)
  deform : C(I × G, G)
  retract_inclusion : ∀ k, retract (i k) = k
  deform_zero : ∀ g, deform (0, g) = i (retract g)
  deform_one : ∀ g, deform (1, g) = g
  retract_deform : ∀ t g, retract (deform (t, g)) = retract g
  deform_inclusion : ∀ t k, deform (t, i k) = i k

namespace CoveringGroupRetraction

variable {K G P : Type*} [Group K] [Group G] [Group P]
  [TopologicalSpace K] [TopologicalSpace G] [TopologicalSpace P]
  {i : K →* G} (D : CoveringGroupRetraction i) (p : P →* K) (hp : IsCoveringMap p)

/-- The covering space obtained by pulling back the covering group along the retraction. -/
abbrev TotalSpace := CoveringFibreProduct (⇑p) (⇑D.retract)

local notation "T" => (TotalSpace D p)

include hp in
private theorem isCoveringMap_totalProjection :
    IsCoveringMap (CoveringFibreProduct.projection : T → G) :=
  CoveringFibreProduct.isCoveringMap_projection hp D.retract.continuous

/-- The original covering group sits above the retract. -/
def includeCover : C(P, T) where
  toFun x := ⟨(x, i (p x)), (D.retract_inclusion (p x)).symm⟩
  continuous_toFun := ((continuous_id.prodMk (D.continuous_inclusion.comp hp.continuous))).subtype_mk _

/-- The deformation acts on the base coordinate and fixes the covering coordinate. -/
def deformCover : C(I × T, T) where
  toFun x := ⟨(x.2.val.1, D.deform (x.1, x.2.val.2)),
    x.2.property.trans (D.retract_deform x.1 x.2.val.2).symm⟩
  continuous_toFun := by
    have hf : Continuous (fun x : I × T => x.2.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have hg : Continuous (fun x : I × T => x.2.val.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    exact (hf.prodMk (D.deform.continuous.comp (continuous_fst.prodMk hg))).subtype_mk _

@[simp]
theorem deformCover_zero (x : T) : D.deformCover p (0, x) = D.includeCover p hp x.val.1 := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  change D.deform (0, x.val.2) = i (p x.val.1)
  rw [D.deform_zero, x.property]

@[simp]
theorem deformCover_one (x : T) : D.deformCover p (1, x) = x := by
  apply Subtype.ext
  exact Prod.ext rfl (D.deform_one x.val.2)

section Operations

private noncomputable def liftEndpoint {A : Type*} [TopologicalSpace A]
    (H : C(I × A, G)) (s : C(A, P)) (h₀ : ∀ a, D.retract (H (0, a)) = p (s a)) : C(A, T) :=
  let L := hp.liftHomotopy (D.retract.comp H) s h₀
  { toFun := fun a => ⟨(L (1, a), H (1, a)), congrFun (hp.liftHomotopy_lifts ..) (1, a)⟩
    continuous_toFun := by
      have ha : Continuous (fun a : A => ((1 : I), a)) := continuous_const.prodMk continuous_id
      exact (((L.continuous.comp ha).prodMk (H.continuous.comp ha))).subtype_mk _ }

private theorem liftEndpoint_eq_includeCover {A : Type*} [TopologicalSpace A]
    (H : C(I × A, G)) (s : C(A, P)) (h₀ : ∀ a, D.retract (H (0, a)) = p (s a))
    (a : A) (x : P) (hx : s a = x) (hH : ∀ t, H (t, a) = i (p x)) :
    D.liftEndpoint p hp H s h₀ a = D.includeCover p hp x := by
  let L := hp.liftHomotopy (D.retract.comp H) s h₀
  have hL (t : I) : p (L (t, a)) = D.retract (H (t, a)) :=
    congrFun (hp.liftHomotopy_lifts ..) (t, a)
  have hc : Continuous (fun t : I => L (t, a)) := L.continuous.comp (continuous_id.prodMk continuous_const)
  have h₁ : L (1, a) = L (0, a) := hp.const_of_comp hc (fun t u => by rw [hL, hL, hH, hH]) 1 0
  have h₂ : L (0, a) = x := (hp.liftHomotopy_zero ..).trans hx
  exact Subtype.ext (Prod.ext (h₁.trans h₂) (hH 1))

include hp in
private theorem eq_of_deformed_paths {f g : I → T} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ t, (f t).val.2 = (g t).val.2) (h₀ : f 0 = g 0) : f 1 = g 1 :=
  congrFun ((D.isCoveringMap_totalProjection p hp).eq_of_comp_eq hf hg (funext he) 0 h₀) 1

private theorem continuous_deformCover_at (x : T) : Continuous (fun t : I => D.deformCover p (t, x)) :=
  (D.deformCover p).continuous.comp (continuous_id.prodMk continuous_const)

private theorem includeCover_one_snd : (D.includeCover p hp 1).val.2 = 1 := by
  change i (p 1) = 1
  rw [map_one, map_one]

variable [IsTopologicalGroup G] [IsTopologicalGroup P]

private def mulHomotopy : C(I × (T × T), G) where
  toFun tx := D.deform (tx.1, tx.2.1.val.2) * D.deform (tx.1, tx.2.2.val.2)
  continuous_toFun := by
    have hc : Continuous (fun x : T => x.val.2) := CoveringFibreProduct.continuous_projection
    exact (D.deform.continuous.comp (continuous_fst.prodMk (hc.comp (continuous_fst.comp continuous_snd)))).mul
      (D.deform.continuous.comp (continuous_fst.prodMk (hc.comp (continuous_snd.comp continuous_snd))))

private def mulInitial : C(T × T, P) where
  toFun x := x.1.val.1 * x.2.val.1
  continuous_toFun := by
    have hc : Continuous (fun x : T => x.val.1) := continuous_fst.comp continuous_subtype_val
    exact (hc.comp continuous_fst).mul (hc.comp continuous_snd)

private theorem mulHomotopy_zero (x : T × T) :
    D.retract (D.mulHomotopy p (0, x)) = p (D.mulInitial p x) := by
  change D.retract (D.deform (0, x.1.val.2) * D.deform (0, x.2.val.2)) = p (x.1.val.1 * x.2.val.1)
  rw [D.deform_zero, D.deform_zero, ← i.map_mul, D.retract_inclusion, p.map_mul,
    x.1.property, x.2.property]

private noncomputable def multiplication : C(T × T, T) :=
  D.liftEndpoint p hp (D.mulHomotopy p) (D.mulInitial p) (D.mulHomotopy_zero p)

private def invHomotopy : C(I × T, G) where
  toFun tx := (D.deform (tx.1, tx.2.val.2))⁻¹
  continuous_toFun := (D.deform.continuous.comp
    (continuous_fst.prodMk (CoveringFibreProduct.continuous_projection.comp continuous_snd))).inv

private def invInitial : C(T, P) where
  toFun x := x.val.1⁻¹
  continuous_toFun := (continuous_fst.comp continuous_subtype_val).inv

private theorem invHomotopy_zero (x : T) :
    D.retract (D.invHomotopy p (0, x)) = p (D.invInitial p x) := by
  change D.retract ((D.deform (0, x.val.2))⁻¹) = p x.val.1⁻¹
  rw [D.deform_zero, ← i.map_inv, D.retract_inclusion, p.map_inv, x.property]

private noncomputable def inversion : C(T, T) :=
  D.liftEndpoint p hp (D.invHomotopy p) (D.invInitial p) (D.invHomotopy_zero p)

@[simp]
private theorem multiplication_snd (x y : T) :
    (D.multiplication p hp (x, y)).val.2 = x.val.2 * y.val.2 := by
  change D.deform (1, x.val.2) * D.deform (1, y.val.2) = _
  rw [D.deform_one, D.deform_one]

@[simp]
private theorem inversion_snd (x : T) : (D.inversion p hp x).val.2 = x.val.2⁻¹ := by
  change (D.deform (1, x.val.2))⁻¹ = _
  rw [D.deform_one]

@[simp]
private theorem multiplication_includeCover (x y : P) :
    D.multiplication p hp (D.includeCover p hp x, D.includeCover p hp y) =
      D.includeCover p hp (x * y) := by
  apply D.liftEndpoint_eq_includeCover
  · rfl
  · intro t
    change D.deform (t, i (p x)) * D.deform (t, i (p y)) = i (p (x * y))
    rw [D.deform_inclusion, D.deform_inclusion, p.map_mul, i.map_mul]

@[simp]
private theorem inversion_includeCover (x : P) :
    D.inversion p hp (D.includeCover p hp x) = D.includeCover p hp x⁻¹ := by
  apply D.liftEndpoint_eq_includeCover
  · rfl
  · intro t
    change (D.deform (t, i (p x)))⁻¹ = i (p x⁻¹)
    rw [D.deform_inclusion, p.map_inv, i.map_inv]

private theorem multiplication_assoc (x y z : T) :
    D.multiplication p hp (D.multiplication p hp (x, y), z) =
    D.multiplication p hp (x, D.multiplication p hp (y, z)) := by
  let X (t : I) := D.deformCover p (t, x)
  let Y (t : I) := D.deformCover p (t, y)
  let Z (t : I) := D.deformCover p (t, z)
  let M := D.multiplication p hp
  have hx : Continuous X := D.continuous_deformCover_at p x
  have hy : Continuous Y := D.continuous_deformCover_at p y
  have hz : Continuous Z := D.continuous_deformCover_at p z
  have hf : Continuous (fun t => M (M (X t, Y t), Z t)) :=
    M.continuous.comp ((M.continuous.comp (hx.prodMk hy)).prodMk hz)
  have hg : Continuous (fun t => M (X t, M (Y t, Z t))) :=
    M.continuous.comp (hx.prodMk (M.continuous.comp (hy.prodMk hz)))
  have he : ∀ t, (M (M (X t, Y t), Z t)).val.2 = (M (X t, M (Y t, Z t))).val.2 := by
    intro t
    simp only [M, multiplication_snd, mul_assoc]
  have h₀ : M (M (X 0, Y 0), Z 0) = M (X 0, M (Y 0, Z 0)) := by
    simp only [M, X, Y, Z, deformCover_zero _ _ hp, multiplication_includeCover, mul_assoc]
  simpa only [M, X, Y, Z, deformCover_one] using D.eq_of_deformed_paths p hp hf hg he h₀

private theorem multiplication_one_left (x : T) :
    D.multiplication p hp (D.includeCover p hp 1, x) = x := by
  let X (t : I) := D.deformCover p (t, x)
  let M := D.multiplication p hp
  have hX : Continuous X := D.continuous_deformCover_at p x
  have hf : Continuous (fun t => M (D.includeCover p hp 1, X t)) :=
    M.continuous.comp (continuous_const.prodMk hX)
  have he (t : I) : (M (D.includeCover p hp 1, X t)).val.2 = (X t).val.2 := by
    simp only [M, multiplication_snd, includeCover_one_snd, one_mul]
  have h₀ : M (D.includeCover p hp 1, X 0) = X 0 := by
    simp only [M, X, deformCover_zero _ _ hp, multiplication_includeCover, one_mul]
  simpa only [M, X, deformCover_one] using D.eq_of_deformed_paths p hp hf hX he h₀

private theorem multiplication_one_right (x : T) :
    D.multiplication p hp (x, D.includeCover p hp 1) = x := by
  let X (t : I) := D.deformCover p (t, x)
  let M := D.multiplication p hp
  have hX : Continuous X := D.continuous_deformCover_at p x
  have hf : Continuous (fun t => M (X t, D.includeCover p hp 1)) :=
    M.continuous.comp (hX.prodMk continuous_const)
  have he (t : I) : (M (X t, D.includeCover p hp 1)).val.2 = (X t).val.2 := by
    simp only [M, multiplication_snd, includeCover_one_snd, mul_one]
  have h₀ : M (X 0, D.includeCover p hp 1) = X 0 := by
    simp only [M, X, deformCover_zero _ _ hp, multiplication_includeCover, mul_one]
  simpa only [M, X, deformCover_one] using D.eq_of_deformed_paths p hp hf hX he h₀

private theorem multiplication_inv_left (x : T) :
    D.multiplication p hp (D.inversion p hp x, x) = D.includeCover p hp 1 := by
  let X (t : I) := D.deformCover p (t, x)
  let M := D.multiplication p hp
  let V := D.inversion p hp
  have hX : Continuous X := D.continuous_deformCover_at p x
  have hf : Continuous (fun t => M (V (X t), X t)) :=
    M.continuous.comp ((V.continuous.comp hX).prodMk hX)
  have he (t : I) : (M (V (X t), X t)).val.2 = (D.includeCover p hp 1).val.2 := by
    simp only [M, V, multiplication_snd, inversion_snd, includeCover_one_snd, inv_mul_cancel]
  have h₀ : M (V (X 0), X 0) = D.includeCover p hp 1 := by
    simp only [M, V, X, deformCover_zero _ _ hp, inversion_includeCover, multiplication_includeCover, inv_mul_cancel]
  simpa only [M, V, X, deformCover_one] using
    D.eq_of_deformed_paths p hp hf continuous_const he h₀

/-- The covering group extending the given group of lifts above the retract. -/
@[instance_reducible]
noncomputable def extendedGroup : Group T where
  one := D.includeCover p hp 1
  mul x y := D.multiplication p hp (x, y)
  inv := D.inversion p hp
  mul_assoc := D.multiplication_assoc p hp
  one_mul := D.multiplication_one_left p hp
  mul_one := D.multiplication_one_right p hp
  inv_mul_cancel := D.multiplication_inv_left p hp

/-- The operations of the extended covering group are continuous. -/
theorem isTopologicalGroup_extendedGroup : @IsTopologicalGroup T _ (D.extendedGroup p hp) := by
  let : Group T := D.extendedGroup p hp
  change IsTopologicalGroup T
  exact {
    continuous_mul := (D.multiplication p hp).continuous
    continuous_inv := (D.inversion p hp).continuous }

/-- The extended covering homomorphism. -/
noncomputable def extendedProjection :
    letI : Group T := D.extendedGroup p hp
    T →* G := by
  letI : Group T := D.extendedGroup p hp
  change T →* G
  exact {
    toFun := CoveringFibreProduct.projection
    map_one' := D.includeCover_one_snd p hp
    map_mul' := D.multiplication_snd p hp }

/-- The covering homomorphism restricts to the original cover above the retract. -/
noncomputable def includeCoverHom :
    letI : Group T := D.extendedGroup p hp
    P →* T := by
  letI : Group T := D.extendedGroup p hp
  change P →* T
  exact {
    toFun := D.includeCover p hp
    map_one' := rfl
    map_mul' := fun x y => (D.multiplication_includeCover p hp x y).symm }

/-- The extended covering projection is still a covering map. -/
theorem isCoveringMap_extendedProjection : IsCoveringMap (D.extendedProjection p hp) :=
  D.isCoveringMap_totalProjection p hp

/-- The extended covering projection is surjective when the original one is. -/
theorem extendedProjection_surjective (hs : Function.Surjective p) :
    Function.Surjective (D.extendedProjection p hp) := by
  intro g
  obtain ⟨x, hx⟩ := hs (D.retract g)
  exact ⟨⟨(x, g), hx⟩, rfl⟩

/-- The kernel is identified with the original covering kernel. -/
noncomputable def extendedKernelEquiv :
    letI : Group T := D.extendedGroup p hp
    (D.extendedProjection p hp).ker ≃* p.ker := by
  letI : Group T := D.extendedGroup p hp
  change (D.extendedProjection p hp).ker ≃* p.ker
  refine (show p.ker ≃* (D.extendedProjection p hp).ker from ?_).symm
  refine {
    toFun := fun x => ⟨D.includeCoverHom p hp x.val, ?_⟩
    invFun := fun y => ⟨y.val.val.1, ?_⟩
    left_inv := fun _ => rfl
    right_inv := ?_
    map_mul' := fun x y => Subtype.ext (map_mul (D.includeCoverHom p hp) x.val y.val) }
  · change i (p x.val) = 1
    rw [MonoidHom.mem_ker.mp x.property, map_one]
  · have hy : y.val.val.2 = 1 := MonoidHom.mem_ker.mp y.property
    change p y.val.val.1 = 1
    rw [y.val.property, hy, ← i.map_one, D.retract_inclusion]
  · intro y
    apply Subtype.ext
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change i (p y.val.val.1) = y.val.val.2
    rw [show y.val.val.2 = 1 from MonoidHom.mem_ker.mp y.property,
      y.val.property, show y.val.val.2 = 1 from MonoidHom.mem_ker.mp y.property,
      ← i.map_one, D.retract_inclusion]

/-- Extending the cover preserves centrality of its kernel. -/
theorem extendedKernel_central (hc : p.ker ≤ Subgroup.center P) :
    let : Group T := D.extendedGroup p hp
    (D.extendedProjection p hp).ker ≤ Subgroup.center T := by
  let : Group T := D.extendedGroup p hp
  change (D.extendedProjection p hp).ker ≤ Subgroup.center T
  intro z hz
  apply Subgroup.mem_center_iff.mpr
  intro x
  let y := D.extendedKernelEquiv p hp ⟨z, hz⟩
  have hzk : D.includeCover p hp y.val = z :=
    congrArg Subtype.val ((D.extendedKernelEquiv p hp).symm_apply_apply ⟨z, hz⟩)
  have hz' : z.val.2 = 1 := MonoidHom.mem_ker.mp hz
  let X (t : I) := D.deformCover p (t, x)
  let M := D.multiplication p hp
  have hX : Continuous X := D.continuous_deformCover_at p x
  have hf : Continuous (fun t => M (X t, z)) := M.continuous.comp (hX.prodMk continuous_const)
  have hg : Continuous (fun t => M (z, X t)) := M.continuous.comp (continuous_const.prodMk hX)
  have he (t : I) : (M (X t, z)).val.2 = (M (z, X t)).val.2 := by
    simp only [M, multiplication_snd, hz', mul_one, one_mul]
  have h₀ : M (X 0, z) = M (z, X 0) := by
    rw [← hzk]
    simp only [M, X, deformCover_zero _ _ hp, multiplication_includeCover]
    exact congrArg (D.includeCover p hp) ((Subgroup.mem_center_iff.mp (hc y.property)) x.val.1)
  change M (x, z) = M (z, x)
  simpa only [M, X, deformCover_one] using D.eq_of_deformed_paths p hp hf hg he h₀

end Operations

end CoveringGroupRetraction

end Langlands
