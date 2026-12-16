import Langlands.Endoscopy.DualWeylStabilizer
import Langlands.Geometry.Building.AffineWeylPointStabilizer
import Langlands.LinearAlgebra.DominantTriangularInvariants
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Topology.Instances.AddCircle.Real

/-! # The reflection subgroup fixing a point of the dual torus -/

noncomputable section

namespace Langlands.Endoscopy.DualWeylStabilizer

open Multiplicative Filter Set
open scoped Topology

universe u v w z

section Circle

variable {G : Type*} [AddCommGroup G]

private abbrev circleMap : ℝ →+ UnitAddCircle :=
  QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))

/-- The torsion of a finitely generated subgroup of field units embeds in the circle. -/
private theorem separate_torsion [Module.Finite ℤ G] {K : Type*} [Field K]
    (ι : Multiplicative G →* Kˣ) (hι : Function.Injective ι) :
    ∃ f : G →+ UnitAddCircle, ∀ x ∈ Submodule.torsion ℤ G, f x = 0 → x = 0 := by
  let T := Submodule.torsion ℤ G
  let i := T.subtype.toAddMonoidHom
  have : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  have hc : IsAddCyclic T := isCyclic_multiplicative_iff.mp
    (isCyclic_of_injective_ringHom ((Units.coeHom K).comp (ι.comp i.toMultiplicative))
      (Units.val_injective.comp (hι.comp (show Function.Injective i.toMultiplicative from
        fun _ _ h => Subtype.ext h))))
  let e := (zmodAddCyclicAddEquiv hc).symm
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
    i Subtype.val_injective (ZMod.toAddCircle.comp e.toAddMonoidHom)
  refine ⟨f, fun x hx hfx => ?_⟩
  let y : T := ⟨x, hx⟩
  change f.comp i y = 0 at hfx
  rw [hf, AddMonoidHom.comp_apply, ZMod.toAddCircle_eq_zero] at hfx
  exact congrArg Subtype.val ((map_eq_zero_iff e e.injective).mp hfx)

private theorem real_at_nontorsion {x : G} (hx : x ∉ Submodule.torsion ℤ G) :
    ∃ g : G →+ ℝ, g x = 1 := by
  have hi : Function.Injective (zmultiplesHom G x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro n hn
    by_contra hn'
    exact hx ((Submodule.mem_torsion_iff _).mpr ⟨⟨n, mem_nonZeroDivisors_of_ne_zero hn'⟩, hn⟩)
  obtain ⟨g, hg⟩ := (Module.Baer.of_divisible ℝ).extension_property_addMonoidHom
    _ hi (Int.castAddHom ℝ)
  exact ⟨g, by simpa using DFunLike.congr_fun hg 1⟩

/-- Perturb the character to separate finitely many elements while keeping the torsion part. -/
private theorem separate_finite (s : Finset G) (f : G →+ UnitAddCircle)
    (hf : ∀ x ∈ Submodule.torsion ℤ G, f x = 0 → x = 0) :
    ∃ χ : G →+ UnitAddCircle, (∀ x ∈ Submodule.torsion ℤ G, χ x = 0 → x = 0) ∧
      ∀ x ∈ s, χ x = 0 → x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨f, hf, by simp⟩
  | @insert x s _ ih =>
    obtain ⟨χ, ht, hs⟩ := ih
    by_cases hx : χ x = 0 → x = 0
    · exact ⟨χ, ht, by simpa only [Finset.forall_mem_insert] using And.intro hx hs⟩
    push Not at hx
    obtain ⟨g, hg⟩ := real_at_nontorsion (fun h => hx.2 (ht x h hx.1))
    let χ' (t : ℝ) := χ + circleMap.comp (t • g)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ (s : Set G), χ' t y = 0 → y = 0 := by
      apply (eventually_all_finite s.finite_toSet).mpr
      intro y hy
      by_cases hy0 : y = 0
      · exact Eventually.of_forall fun _ _ => hy0
      have hc : Continuous (fun t : ℝ => χ' t y) :=
        continuous_const.add ((AddCircle.continuous_mk' (1 : ℝ)).comp
          (continuous_id.smul (continuous_const (y := g y))))
      have h0 : χ' 0 y ≠ 0 := by simpa [χ'] using mt (hs y hy) hy0
      exact (hc.continuousAt.eventually_ne h0).mono fun t ht' he => (ht' he).elim
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htp, hts, ht1⟩ := (hpos.and
      ((hev.and (eventually_lt_nhds zero_lt_one)).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨χ' t, ?_, ?_⟩
    · intro y hy
      obtain ⟨n, hn⟩ := (Submodule.mem_torsion_iff y).mp hy
      have hgy : g y = 0 := by
        have hny : (n.val : ℤ) • g y = 0 := by rw [← map_zsmul, show n.val • y = 0 from hn, map_zero]
        exact (smul_eq_zero.mp hny).resolve_left (nonZeroDivisors.ne_zero n.property)
      simpa [χ', hgy] using ht y hy
    · rw [Finset.forall_mem_insert]
      refine ⟨fun he => False.elim ?_, hts⟩
      have hzero : (t : UnitAddCircle) = 0 := by simpa [χ', hx.1, hg, circleMap] using he
      have h := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
        (x := t) (y := 0) ⟨le_of_lt htp, by simpa using ht1⟩ ⟨le_rfl, by simp⟩).mp hzero
      exact (ne_of_gt htp) h

/-- On a finite family, the original character is detected by integral values of a
real linear form. The whole kernel still maps to integers. -/
private theorem detect [Module.Finite ℤ G] [Module.Free ℤ G] {K : Type*} [Field K]
    (κ : Multiplicative G →* Kˣ) {I : Type*} [Finite I] (r : I → G) :
    ∃ p : G →+ ℝ, (∀ y, κ (ofAdd y) = 1 → ∃ n : ℤ, (n : ℝ) = p y) ∧
      (∀ i (n : ℤ), (n : ℝ) = p (r i) → κ (ofAdd (r i)) = 1) := by
  classical
  let q : G →+ Additive κ.range := MonoidHom.toAdditiveRight κ.rangeRestrict
  have : Module.Finite ℤ (Additive κ.range) :=
    Module.Finite.of_surjective q.toIntLinearMap (fun y => by
      obtain ⟨x, hx⟩ := κ.rangeRestrict_surjective y.toMul
      exact ⟨x.toAdd, congrArg Additive.ofMul hx⟩)
  let ι : Multiplicative (Additive κ.range) →* Kˣ := κ.range.subtype
  obtain ⟨f, hf⟩ := separate_torsion ι Subtype.val_injective
  obtain ⟨χ, -, hχ⟩ := separate_finite (Set.finite_range (fun i => q (r i))).toFinset f hf
  obtain ⟨p, hp⟩ := Module.projective_lifting_property circleMap.toIntLinearMap
    (χ.comp q).toIntLinearMap (QuotientAddGroup.mk'_surjective _)
  have h (y : G) : (∃ n : ℤ, (n : ℝ) = p y) ↔ χ (q y) = 0 := by
    rw [← show circleMap (p y) = χ (q y) from DFunLike.congr_fun hp y]
    change _ ↔ (p y : UnitAddCircle) = 0
    simp only [AddCircle.coe_eq_zero_iff, zsmul_eq_mul, mul_one]
  refine ⟨p.toAddMonoidHom, fun y hy => (h y).mpr ?_, fun i n hn => ?_⟩
  · rw [show q y = 0 from congrArg Additive.ofMul (Subtype.ext hy : κ.rangeRestrict (ofAdd y) = 1),
      map_zero]
  · exact congrArg ι (congrArg ofAdd (hχ (q (r i)) (by simp) ((h _).mp ⟨n, hn⟩)))

end Circle

open Nonstandard Langlands.Geometry.Building.AffineRootSystem
open Langlands.LinearAlgebra.DominantTriangular

variable (D : BasedDatum.{u,v,w})

/-! Work in the image of restriction to the coroots, so that the affine
arrangement has spanning derivatives even when the centre has positive rank. -/

private def restriction : (D.Y →+ ℝ) →ₗ[ℝ] (D.I → ℝ) where
  toFun p i := p (D.datum.coroot i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private abbrev Space := LinearMap.range (restriction D)

private def pt : (D.Y →+ ℝ) →ₗ[ℝ] Space D := (restriction D).rangeRestrict

private def integralForm (x : D.X) : D.Y →+ ℝ :=
  (Int.castAddHom ℝ).comp (D.datum.toLinearMap x).toAddMonoidHom

private def vec (x : D.X) : Space D := pt D (integralForm D x)

private def coord (i : D.I) : Module.Dual ℝ (Space D) :=
  (LinearMap.proj i).comp (Space D).subtype

private def wall (i : D.I) (n : ℤ) : Space D →ᵃ[ℝ] ℝ where
  toFun v := v.val i + n
  linear := coord D i
  map_vadd' _ _ := add_assoc _ _ _

private def walls : Set (Space D →ᵃ[ℝ] ℝ) := {ψ | ∃ i n, ψ = wall D i n}

private theorem wall_mem (i : D.I) (n : ℤ) : wall D i n ∈ walls D := ⟨i, n, rfl⟩

private theorem coord_vec (i j : D.I) :
    coord D j (vec D (D.datum.root i)) = (D.datum.pairing i j : ℝ) := rfl

private theorem coord_refl (i j : D.I) (v : Space D) :
    v.val (D.datum.reflectionPerm i j) = v.val j - (D.datum.pairing i j : ℝ) * v.val i := by
  obtain ⟨_, ⟨p, rfl⟩⟩ := v
  change p (D.datum.coroot _) = p (D.datum.coroot j) - _ * p (D.datum.coroot i)
  rw [RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot,
    map_sub, map_zsmul, zsmul_eq_mul]

private theorem isCoroot (i : D.I) (n : ℤ) :
    IsCoroot (walls D) (wall D i n) (vec D (D.datum.root i)) := by
  constructor
  · change coord D i _ = _
    rw [coord_vec, RootPairing.pairing_same, Int.cast_ofNat]
  · rintro _ ⟨j, m, rfl⟩
    refine ⟨D.datum.reflectionPerm i j, m - D.datum.pairing i j * n, ?_⟩
    ext v
    change v.val j + (m : ℝ) - coord D j (vec D (D.datum.root i)) * (v.val i + n) =
      v.val (D.datum.reflectionPerm i j) + ↑(m - D.datum.pairing i j * n)
    rw [coord_vec, coord_refl, Int.cast_sub, Int.cast_mul]
    ring

private theorem arrangement : IsLocallyFiniteReflectionArrangement (walls D) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply Submodule.span_eq_top_of_ne_zero
    intro v hv
    by_contra! h
    apply hv
    exact Subtype.ext (funext fun i => h _ (linear_mem_derivativeRoots (wall_mem D i 0)))
  · rintro _ ⟨i, n, rfl⟩ h
    have ht := (isCoroot D i n).1
    rw [h, LinearMap.zero_apply] at ht
    norm_num at ht
  · refine (Set.finite_range (coord D)).subset ?_
    rintro _ ⟨_, ⟨i, n, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  · rintro _ ⟨i, n, rfl⟩
    exact ⟨_, isCoroot D i n⟩
  · intro x bound
    let S (i : D.I) := Set.Icc ⌈-bound (coord D i) - x.val i⌉ ⌊bound (coord D i) - x.val i⌋
    refine (Set.finite_iUnion (fun i => (show (S i).Finite from Set.finite_Icc _ _).image
      (wall D i))).subset ?_
    rintro _ ⟨⟨i, n, rfl⟩, hn⟩
    change |x.val i + (n : ℝ)| ≤ bound (coord D i) at hn
    obtain ⟨hl, hu⟩ := abs_le.mp hn
    exact Set.mem_iUnion.mpr ⟨i, n, ⟨Int.ceil_le.mpr (by linarith),
      Int.le_floor.mpr (by linarith)⟩, rfl⟩

/-! ### Reading off finite Weyl group elements from affine maps -/

private abbrev Aff := Space D ≃ᵃ[ℝ] Space D
private abbrev W := D.datum.weylGroup

private def pull (s : W D) (p : D.Y →+ ℝ) : D.Y →+ ℝ :=
  p.comp s.val.coweightEquiv.toLinearMap.toAddMonoidHom

private theorem pull_mul (s t : W D) (p : D.Y →+ ℝ) :
    pull D (s * t) p = pull D s (pull D t p) := rfl

private theorem pull_one (p : D.Y →+ ℝ) : pull D 1 p = p := rfl

private def Realizes (e : Aff D) (s : W D) : Prop :=
  ∀ p, e.linear (pt D p) = pt D (pull D s p)

private theorem realizes_one : Realizes D 1 1 := fun _ => rfl

private theorem realizes_mul {e f : Aff D} {s t : W D}
    (he : Realizes D e s) (hf : Realizes D f t) : Realizes D (e * f) (s * t) := by
  intro p
  change e.linear (f.linear (pt D p)) = _
  rw [hf, he, pull_mul]

private theorem realizes_inv {e : Aff D} {s : W D}
    (he : Realizes D e s) : Realizes D e⁻¹ s⁻¹ := by
  intro p
  apply e.linear.injective
  change e.linear (e.linear.symm (pt D p)) = _
  rw [LinearEquiv.apply_symm_apply, he, ← pull_mul, mul_inv_cancel, pull_one]

private theorem realizes_reflection (i : D.I) (n : ℤ) :
    Realizes D (affineReflection (wall D i n) (isCoroot D i n).1)
      (RootPairing.weylGroup.ofIdx D.datum i) := by
  intro p
  rw [affineReflection_linear, Module.reflection_apply]
  apply Subtype.ext
  funext j
  change p (D.datum.coroot j) - p (D.datum.coroot i) * coord D j (vec D (D.datum.root i)) =
    p (D.datum.coreflection i (D.datum.coroot j))
  rw [coord_vec, RootPairing.coreflection_apply_coroot, map_sub, map_zsmul,
    zsmul_eq_mul, mul_comm]

private theorem in_flip_group (s : W D) :
    s.val.coweightEquiv ∈ reflectionGroup D.datum.flip := by
  obtain ⟨s, hs⟩ := s
  change s.coweightEquiv ∈ _
  induction hs using RootPairing.weylGroup.induction with
  | mem i =>
    rw [RootPairing.Equiv.reflection_coweightEquiv, RootPairing.coreflection_eq_flip_reflection]
    exact Subgroup.subset_closure ⟨i, rfl⟩
  | one =>
    have h : (1 : RootPairing.Aut D.datum).coweightEquiv = 1 :=
      congrArg MulOpposite.unop (map_one (RootPairing.Equiv.coweightHom D.datum))
    rw [h]
    exact one_mem _
  | mul a b _ _ ha hb =>
    have h : (a * b).coweightEquiv = b.coweightEquiv * a.coweightEquiv :=
      congrArg MulOpposite.unop (map_mul (RootPairing.Equiv.coweightHom D.datum) a b)
    rw [h]
    exact mul_mem hb ha

private theorem realizes_faithful {s : W D} (h : Realizes D 1 s) : s = 1 := by
  have hc : s.val.coweightEquiv = 1 := by
    apply eq_one_of_mem_reflectionGroup (in_flip_group D s)
    intro i
    apply D.datum.flip.toPerfPair.injective
    ext x
    have hx := congrArg (fun v : Space D => v.val i) (h (integralForm D x))
    change (D.datum.toLinearMap x (D.datum.coroot i) : ℝ) =
      (D.datum.toLinearMap x (s.val.coweightEquiv (D.datum.coroot i)) : ℝ) at hx
    exact Int.cast_injective (α := ℝ) hx.symm
  apply Subtype.ext
  apply RootPairing.Equiv.coweightHom_injective D.datum
  rw [Subgroup.coe_one, map_one]
  exact congrArg MulOpposite.op hc

@[elab_as_elim] private theorem weyl_induction {P : W D → Prop}
    (mem : ∀ i, P (RootPairing.weylGroup.ofIdx D.datum i)) (one : P 1)
    (mul : ∀ a b, P a → P b → P (a * b)) (s : W D) : P s :=
  RootPairing.weylGroup.induction D.datum (pred := fun a ha => P ⟨a, ha⟩)
    mem one (fun a b ha hb => mul ⟨a, ha⟩ ⟨b, hb⟩) s.property

private theorem lift_weyl (s : W D) :
    ∃ e ∈ affineWeylGroup (walls D), Realizes D e s ∧ e 0 = 0 := by
  induction s using weyl_induction D with
  | mem i =>
    refine ⟨_, affineReflection_mem_affineWeylGroup (wall_mem D i 0) (isCoroot D i 0),
      realizes_reflection D i 0, affineReflection_apply_of_mem _ _ ?_⟩
    change (0 : ℝ) + ↑(0 : ℤ) = 0
    simp
  | one => exact ⟨1, one_mem _, realizes_one D, rfl⟩
  | mul a b ia ib =>
    obtain ⟨e, he, hre, he0⟩ := ia
    obtain ⟨f, hf, hrf, hf0⟩ := ib
    refine ⟨e * f, mul_mem he hf, realizes_mul D hre hrf, ?_⟩
    change e (f 0) = 0
    rw [hf0, he0]

/-! ### Translations and the affine point stabilizer -/

private def vecHom : D.X →+ Space D := AddMonoidHom.mk' (vec D) (by
  intro x y
  apply Subtype.ext
  funext i
  change (D.datum.toLinearMap (x + y) (D.datum.coroot i) : ℝ) =
    (D.datum.toLinearMap x (D.datum.coroot i) : ℝ) + (D.datum.toLinearMap y (D.datum.coroot i) : ℝ)
  rw [map_add, LinearMap.add_apply, Int.cast_add])

private def shift : Multiplicative D.X →* Aff D :=
  (AffineEquiv.constVAddHom ℝ (Space D)).comp (vecHom D).toMultiplicative

private theorem shift_root (i : D.I) :
    shift D (ofAdd (D.datum.root i)) ∈ affineWeylGroup (walls D) := by
  let r (n : ℤ) := affineReflection (wall D i n) (isCoroot D i n).1
  have hr (n : ℤ) : r n ∈ affineWeylGroup (walls D) :=
    affineReflection_mem_affineWeylGroup (wall_mem D i n) (isCoroot D i n)
  have he : shift D (ofAdd (D.datum.root i)) = r 0 * (r 1)⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    apply AffineEquiv.ext
    intro v
    let a := vec D (D.datum.root i)
    change a + (-(v.val i + ↑(1 : ℤ)) • a + v) = -(v.val i + ↑(0 : ℤ)) • a + v
    rw [Int.cast_one, Int.cast_zero, add_zero, neg_add, add_smul, neg_smul (1 : ℝ), one_smul]
    abel
  rw [he]
  exact mul_mem (hr 0) (inv_mem (hr 1))

private theorem shift_mem {x : D.X} (hx : x ∈ D.datum.rootSpan ℤ) :
    shift D (ofAdd x) ∈ affineWeylGroup (walls D) := by
  change x ∈ (Submodule.span ℤ (Set.range D.datum.root)).toAddSubgroup at hx
  rw [Submodule.span_int_eq_addSubgroupClosure] at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x h => obtain ⟨i, rfl⟩ := h; exact shift_root D i
  | zero => rw [ofAdd_zero, map_one]; exact one_mem _
  | add x y _ _ a b => rw [ofAdd_add, map_mul]; exact mul_mem a b
  | neg x _ a => rw [ofAdd_neg, map_inv]; exact inv_mem a

variable {K : Type z} [Field K] (κ : Multiplicative D.Y →* Kˣ)

private theorem realize_stabilizer {p : D.Y →+ ℝ}
    (hp : ∀ i (n : ℤ), (n : ℝ) = p (D.datum.coroot i) → κ (ofAdd (D.datum.coroot i)) = 1)
    {e : Aff D} (he : e ∈ Subgroup.closure (pointReflections (walls D) (pt D p))) :
    ∃ s ∈ dualRootWeyl D κ, Realizes D e s := by
  induction he using Subgroup.closure_induction with
  | mem e he =>
    obtain ⟨_, ⟨i, n, rfl⟩, h, v, hv, rfl⟩ := he
    have heq := GalleryGeometry.isCoroot_unique (arrangement D) hv (isCoroot D i n)
    subst v
    refine ⟨_, Subgroup.subset_closure ⟨i, ?_, rfl⟩, realizes_reflection D i n⟩
    change p (D.datum.coroot i) + (n : ℝ) = 0 at h
    apply hp i (-n)
    rw [Int.cast_neg]
    exact (eq_neg_of_add_eq_zero_left h).symm
  | one => exact ⟨1, one_mem _, realizes_one D⟩
  | mul e f _ _ a b =>
    obtain ⟨s, hs, hse⟩ := a
    obtain ⟨t, ht, htf⟩ := b
    exact ⟨s * t, mul_mem hs ht, realizes_mul D hse htf⟩
  | inv e _ a =>
    obtain ⟨s, hs, hse⟩ := a
    exact ⟨s⁻¹, inv_mem hs, realizes_inv D hse⟩

/-! ### The displacement belongs to the root lattice -/

private theorem fixed_on_annihilator (s : W D) (y : D.Y)
    (h : ∀ i, D.datum.root' i y = 0) : s.val.coweightEquiv y = y := by
  induction s using weyl_induction D with
  | one => rfl
  | mem i =>
    change D.datum.coreflection i y = y
    rw [RootPairing.coreflection_apply, h, zero_smul, sub_zero]
  | mul a b ia ib =>
    change b.val.coweightEquiv (a.val.coweightEquiv y) = y
    rw [ia, ib]

private theorem in_root_lattice [Module.IsTorsionFree ℤ (D.X ⧸ D.datum.rootSpan ℤ)]
    (x : D.X) (h : ∀ y, (∀ i, D.datum.root' i y = 0) → D.datum.toLinearMap x y = 0) :
    x ∈ D.datum.rootSpan ℤ := by
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℤ]
  intro φ
  obtain ⟨y, hy⟩ := D.datum.flip.toPerfPair.surjective (φ.comp (D.datum.rootSpan ℤ).mkQ)
  have ht (z : D.X) : D.datum.toLinearMap z y = φ (Submodule.Quotient.mk z) :=
    DFunLike.congr_fun hy z
  rw [← ht]
  apply h
  intro i
  change D.datum.toLinearMap (D.datum.root i) y = 0
  rw [ht, (Submodule.Quotient.mk_eq_zero (D.datum.rootSpan ℤ)).mpr
    (Submodule.subset_span (Set.mem_range_self i)), map_zero]

private theorem displacement [Module.IsTorsionFree ℤ (D.X ⧸ D.datum.rootSpan ℤ)]
    (s : W D) (hs : FixesDualPoint D κ s) (p : D.Y →+ ℝ)
    (hp : ∀ y, κ (ofAdd y) = 1 → ∃ n : ℤ, (n : ℝ) = p y) :
    ∃ x ∈ D.datum.rootSpan ℤ, vec D x + pt D (pull D s p) = pt D p := by
  have hd (y : D.Y) : ∃ n : ℤ, (n : ℝ) = (p - pull D s p) y := by
    obtain ⟨n, hn⟩ := hp (y - s.val.coweightEquiv y) (by rw [ofAdd_sub, map_div, hs, div_self'])
    rw [map_sub] at hn
    exact ⟨n, hn⟩
  choose d hd using hd
  let f : D.Y →+ ℤ := AddMonoidHom.mk' d (by
    intro a b
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_add, hd, hd, hd, map_add])
  obtain ⟨x, hx⟩ := D.datum.toPerfPair.surjective f.toIntLinearMap
  have he (y : D.Y) : (D.datum.toLinearMap x y : ℝ) = (p - pull D s p) y := by
    rw [show D.datum.toLinearMap x y = d y from DFunLike.congr_fun hx y, hd]
  refine ⟨x, in_root_lattice D x (fun y hy => ?_), ?_⟩
  · apply Int.cast_injective (α := ℝ)
    rw [he, Int.cast_zero]
    change p y - p (s.val.coweightEquiv y) = 0
    rw [fixed_on_annihilator D s y hy, sub_self]
  · have hm : integralForm D x = p - pull D s p := AddMonoidHom.ext he
    rw [vec, hm, map_sub, sub_add_cancel]

private theorem mem_of_fixed [Module.IsTorsionFree ℤ (D.X ⧸ D.datum.rootSpan ℤ)]
    (s : W D) (hs : FixesDualPoint D κ s) : s ∈ dualRootWeyl D κ := by
  obtain ⟨p, hp, hp'⟩ := detect κ D.datum.coroot
  obtain ⟨x, hx, heq⟩ := displacement D κ s hs p hp
  obtain ⟨e, he, hre, he0⟩ := lift_weyl D s
  let f := shift D (ofAdd x) * e
  have hf : f ∈ affineWeylGroup (walls D) := mul_mem (shift_mem D hx) he
  have hfix : f (pt D p) = pt D p := by
    have h := e.map_vadd (0 : Space D) (pt D p)
    rw [vadd_eq_add, vadd_eq_add, he0, add_zero, add_zero, hre] at h
    change vec D x + e (pt D p) = _
    rw [h, heq]
  have hpt := mem_closure_pointReflections_of_apply_eq (arrangement D) ⟨f, hf⟩ hfix
  obtain ⟨t, ht, ht'⟩ := realize_stabilizer D κ hp' hpt
  have hfs : Realizes D f s := hre
  have hi := realizes_mul D (realizes_inv D ht') hfs
  change Realizes D (f⁻¹ * f) (t⁻¹ * s) at hi
  rw [inv_mul_cancel] at hi
  rw [← inv_mul_eq_one.mp (realizes_faithful D hi)]
  exact ht

private theorem fixed_of_mem {s : W D} (hs : s ∈ dualRootWeyl D κ) :
    FixesDualPoint D κ s := by
  induction hs using Subgroup.closure_induction with
  | mem s h =>
    obtain ⟨i, hi, rfl⟩ := h
    change κ (ofAdd (D.datum.coroot i)) = 1 at hi
    intro y
    change κ (ofAdd (D.datum.coreflection i y)) = _
    rw [RootPairing.coreflection_apply, ofAdd_sub, map_div, ofAdd_zsmul, map_zpow, hi,
      one_zpow, div_one]
  | one => exact fun _ => rfl
  | mul s t _ _ a b =>
    intro y
    exact (b (s.val.coweightEquiv y)).trans (a y)
  | inv s _ a =>
    intro y
    have h := a ((s⁻¹).val.coweightEquiv y)
    have he : s.val.coweightEquiv ((s⁻¹).val.coweightEquiv y) = y := by
      change (s⁻¹ * s).val.coweightEquiv y = y
      rw [inv_mul_cancel]
      rfl
    rw [he] at h
    exact h.symm

end Langlands.Endoscopy.DualWeylStabilizer

namespace Langlands.Endoscopy

open DualWeylStabilizer

/-- For a saturated root lattice, the Weyl stabilizer of a dual torus point
is the reflection subgroup of the dual roots trivial at that point. -/
theorem dualWeylStabilizer : DualWeylStabilizerStatement := by
  intro D _ K _ κ s
  exact ⟨mem_of_fixed D κ s, fixed_of_mem D κ⟩

end Langlands.Endoscopy
