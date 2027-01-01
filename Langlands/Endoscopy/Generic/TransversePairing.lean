import Langlands.Endoscopy.LieTrace.NullTripleProof
import Langlands.Endoscopy.Generic.SemisimpleTwistedChart
import Langlands.Algebra.AdjointCentralizerTransverseAction
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Orthogonal splitting and triples for the fixed subalgebra -/

noncomputable section
namespace Langlands.Endoscopy.Generic.Transverse
open Langlands.Algebra LieAlgebra Module

variable {F : Type} [Field F]

private theorem symmetricForm (F V : Type) [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] : ∃ B : LinearMap.BilinForm F V, B.IsSymm ∧ B.Nondegenerate := by
  let b := finBasis F V
  let M : Matrix (Fin (finrank F V)) (Fin (finrank F V)) F := 1
  refine ⟨M.toBilin b,(Matrix.isSymm_toBilin_iff_isSymm b).mpr ?_,
    (Matrix.nondegenerate_toBilin_iff b).mpr ?_⟩
  · exact Matrix.isSymm_one
  · rw [Matrix.nondegenerate_iff_det_ne_zero]; simp [M]

private theorem adapted {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {U W : Submodule F V} (hs : IsCompl U W) :
    ∃ B : LinearMap.BilinForm F V, B.IsSymm ∧ B.Nondegenerate ∧ ∀ x ∈ U, ∀ y ∈ W, B x y = 0 := by
  obtain ⟨A,hA,ha⟩ := symmetricForm F U
  obtain ⟨D,hD,hd⟩ := symmetricForm F W
  let p := U.projectionOnto W hs
  let q := W.projectionOnto U hs.symm
  let B := A.compl₁₂ p p + D.compl₁₂ q q
  have he (x y : V) : B x y = A (p x) (p y) + D (q x) (q y) := rfl
  refine ⟨B,⟨fun x y => by rw [he,he,hA.eq (p x),hD.eq (q x)]⟩,?_,?_⟩
  · apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    have hp : p x = 0 := by
      apply ha.1
      intro u
      simpa only [he, p,q,Submodule.projectionOnto_apply_left,
        Submodule.projectionOnto_apply_right,map_zero,add_zero] using hx (u : V)
    have hq : q x = 0 := by
      apply hd.1
      intro w
      simpa only [he,p,q,Submodule.projectionOnto_apply_left,
        Submodule.projectionOnto_apply_right,map_zero,zero_add] using hx (w : V)
    exact (Submodule.disjoint_def.mp hs.disjoint) x
      ((Submodule.projectionOnto_apply_eq_zero_iff hs.symm).mp hq)
      ((Submodule.projectionOnto_apply_eq_zero_iff hs).mp hp)
  · intro x hx y hy
    rw [he,show p y = 0 from (Submodule.projectionOnto_apply_eq_zero_iff hs).mpr hy,
      show q x = 0 from (Submodule.projectionOnto_apply_eq_zero_iff hs.symm).mpr hx]
    simp

variable {L : Type} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L] [CharZero F]
  [HasCentralRadical F L]

local notation "Z" => (center F L : Submodule F L)
local notation "c" => centerDerivedProjection (k := F) (L := L)
local notation "K" => killingForm F L

private theorem centerProjection (T : L ≃ₗ⁅F⁆ L) (x : L) : (c (T x) : L) = T (c x) := by
  have hZ (z : L) (hz : z ∈ Z) : T z ∈ Z := by
    rw [← killingOrthogonal_top_eq_center] at hz ⊢
    intro y _
    obtain ⟨y,rfl⟩ := T.surjective y
    change K (T y) (T z) = 0
    rw [killingForm_of_equiv_apply]
    exact hz y Submodule.mem_top
  obtain ⟨z,hz,y,hy,rfl⟩ := Submodule.mem_sup.mp
    (show x ∈ Z ⊔ (derivedSeries F L 1 : Submodule F L) by
      rw [isCompl_center_derived.sup_eq_top]; exact Submodule.mem_top)
  have hy' : T y ∈ (derivedSeries F L 1 : Submodule F L) := by
    apply LieIdeal.derivedSeries_map_le (f := T.toLieHom) 1
    exact LieIdeal.mem_map (f := T.toLieHom) hy
  rw [map_add,map_add,map_add c,(centerDerivedProjection_apply_eq_zero_iff _).mpr hy',
    (centerDerivedProjection_apply_eq_zero_iff _).mpr hy,add_zero,add_zero,
    show c z = ⟨z,hz⟩ from centerDerivedProjection_apply_center ⟨z,hz⟩,
    show c (T z) = ⟨T z,hZ z hz⟩ from centerDerivedProjection_apply_center ⟨T z,hZ z hz⟩]

variable (T : L ≃ₗ⁅F⁆ L)
local notation "X" => LinearMap.range (T.toLinearMap - 1)
local notation "Y" => lieEquivFixedSubalgebra T

private theorem splitCenter (hs : IsCompl X (Y).toSubmodule) :
    IsCompl ((X).map c) ((Y).toSubmodule.map c) := by
  have hX (z : Z) (hz : z ∈ (X).map c) : z.val ∈ X := by
    obtain ⟨_,⟨x,rfl⟩,rfl⟩ := hz
    refine ⟨(c x : L),?_⟩
    change T (c x) - (c x : L) = (c (T x - x) : L)
    rw [map_sub,Submodule.coe_sub,centerProjection]
  have hY (z : Z) (hz : z ∈ (Y).toSubmodule.map c) : z.val ∈ (Y).toSubmodule := by
    obtain ⟨y,hy,rfl⟩ := hz
    apply (mem_lieEquivFixedSubalgebra_iff T _).mpr
    rw [← centerProjection,(mem_lieEquivFixedSubalgebra_iff T _).mp hy]
  constructor
  · exact Submodule.disjoint_def.mpr fun z hx hy => Subtype.ext
      (Submodule.disjoint_def.mp hs.disjoint _ (hX z hx) (hY z hy))
  · rw [codisjoint_iff,← Submodule.map_sup,hs.sup_eq_top,Submodule.map_top]
    exact LinearMap.range_eq_top.mpr fun z => ⟨z,centerDerivedProjection_apply_center z⟩

omit [CharZero F] [HasCentralRadical F L] in
private theorem restrictNondegenerate {U W : Submodule F L} (hs : IsCompl U W)
    {B : LinearMap.BilinForm F L} (hn : B.Nondegenerate)
    (h : ∀ x ∈ U, ∀ y ∈ W, B x y = 0) : (B.restrict U).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  apply Subtype.ext
  apply hn.1
  intro y
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp
    (show y ∈ U ⊔ W by rw [hs.sup_eq_top]; exact Submodule.mem_top)
  rw [map_add,show B x u = 0 from hx ⟨u,hu⟩,h x x.property v hv,add_zero]

/-- Extend the Killing form on the derived ideal by an orthogonal sum on the
center. All Lie automorphisms fixing the center pointwise preserve this form. -/
theorem pairing (hs : IsCompl X (Y).toSubmodule) :
    ∃ B : LinearMap.BilinForm F L, B.IsSymm ∧ B.Nondegenerate ∧ B.lieInvariant L ∧
      (∀ e : L ≃ₗ⁅F⁆ L, (∀ z ∈ Z, e z = z) → ∀ x y, B (e x) (e y) = B x y) ∧
      (∀ x ∈ X, ∀ y ∈ (Y).toSubmodule, B x y = 0) ∧
      (B.restrict X).Nondegenerate ∧ (B.restrict (Y).toSubmodule).Nondegenerate := by
  obtain ⟨D,hD,hd,hxy⟩ := adapted (splitCenter T hs)
  let B := K + D.compl₁₂ c c
  have he (x y : L) : B x y = K x y + D (c x) (c y) := rfl
  have hK (x y : L) : K x y = K y x := LieModule.traceForm_comm F L L x y
  have hb : B.IsSymm := ⟨fun x y => by rw [he,he,hK x y,hD.eq (c x)]⟩
  have hn : B.Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro x hx
    have hc : c x = 0 := by
      apply hd.1
      intro z
      have hz : (z : L) ∈ (K).orthogonal ⊤ := by rw [killingOrthogonal_top_eq_center]; exact z.2
      have h := hx (z : L)
      rwa [he,hz x Submodule.mem_top,zero_add,centerDerivedProjection_apply_center] at h
    have hx' : x ∈ Z := by
      rw [← killingOrthogonal_top_eq_center]
      intro y _
      have h := hx y
      rwa [he,hc,map_zero,LinearMap.zero_apply,add_zero,hK] at h
    exact congrArg Subtype.val ((centerDerivedProjection_apply_center (⟨x,hx'⟩ : Z)).symm.trans hc)
  have ho : ∀ x ∈ X, ∀ y ∈ (Y).toSubmodule, B x y = 0 := by
    intro x hx y hy
    have h0 : K y x = 0 := bilinForm_lieEquivFixed_range_zero T K (killingForm_of_equiv_apply T)
      ⟨y,hy⟩ hx
    rw [he,hK,h0,hxy _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩,add_zero]
  refine ⟨B,hb,hn,?_,?_,ho,restrictNondegenerate hs hn ho,restrictNondegenerate hs.symm hn
    (fun y hy x hx => (hb.eq y x).trans (ho x hx y hy))⟩
  · have h (x y : L) : c ⁅x,y⁆ = 0 := by
      apply (centerDerivedProjection_apply_eq_zero_iff _).mpr
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) (LieSubmodule.mem_top y)
    intro x y z
    rw [he,he,h,h,map_zero,LinearMap.zero_apply,map_zero,add_zero,add_zero]
    exact LieModule.traceForm_lieInvariant F L L x y z
  · intro e h x y
    rw [he,he,killingForm_of_equiv_apply,centerDerivedProjection_apply_equiv e h,
      centerDerivedProjection_apply_equiv e h]

omit [CharZero F] [HasCentralRadical F L] in
/-- The semisimple splitting at eigenvalue one. -/
theorem splitting (h : Module.End.IsSemisimple T.toLinearMap) : IsCompl X (Y).toSubmodule := by
  have h' : Module.End.IsSemisimple (T.toLinearMap - algebraMap F (End F L) (1 : F)) :=
    End.isSemisimple_sub_algebraMap_iff.mpr h
  rw [map_one] at h'
  exact (isCompl_ker_range_of_isSemisimple h').symm

theorem fixedRadical (hs : IsCompl X (Y).toSubmodule) : HasCentralRadical F Y := by
  have : IsKilling F (L ⧸ LieAlgebra.center F L) := isKilling_centerQuotient
    (HasCentralRadical.radical_eq_center (R := F) (L := L))
  exact hasCentralRadical_lieEquivFixedSubalgebra T hs

open private Langlands.Endoscopy.LieTrace.NullDirection.triple_of_derived from
  Langlands.Endoscopy.LieTrace.NullTripleProof

/-- Project the semisimple member of an ambient triple onto the fixed
subalgebra. This puts the nilpotent member in its derived ideal. -/
theorem fixedTriple (hs : IsCompl X (Y).toSubmodule) (y : Y) (hy : y ≠ 0)
    (hn : IsNilpotent (ad F L (y : L))) {h w : L} (ht : IsSl2Triple h (y : L) w) :
    ∃ h' w' : Y, IsSl2Triple h' y w' := by
  have : HasCentralRadical F Y := fixedRadical T hs
  apply Langlands.Endoscopy.LieTrace.NullDirection.triple_of_derived (F := F) hy _
    ((Y).isNilpotent_ad_of_isNilpotent_ad hn)
  obtain ⟨x,hx,z,hz,rfl⟩ := Submodule.mem_sup.mp
    (show h ∈ X ⊔ (Y).toSubmodule by rw [hs.sup_eq_top]; exact Submodule.mem_top)
  have hxy : ⁅x,(y : L)⁆ ∈ X := by
    obtain ⟨v,rfl⟩ := hx
    refine ⟨⁅v,(y : L)⁆,?_⟩
    change T ⁅v,(y : L)⁆ - ⁅v,(y : L)⁆ = ⁅T v - v,(y : L)⁆
    rw [T.map_lie,(mem_lieEquivFixedSubalgebra_iff T _).mp y.property,sub_lie]
  have hh := IsSl2Triple.lie_h_e_smul F ht
  rw [add_lie] at hh
  have hxy' : ⁅x,(y : L)⁆ ∈ (Y).toSubmodule := by
    rw [eq_sub_of_add_eq hh]
    exact (Y).toSubmodule.sub_mem ((Y).toSubmodule.smul_mem _ y.property)
      ((Y).lie_mem hz y.property)
  rw [Submodule.disjoint_def.mp hs.disjoint _ hxy hxy',zero_add] at hh
  let z' : Y := ⟨z,hz⟩
  have h' : ⁅z',y⁆ = (2 : F) • y := Subtype.ext hh
  have hmem : ⁅z',y⁆ ∈ derivedSeries F Y 1 :=
    LieSubmodule.lie_mem_lie (LieSubmodule.mem_top z') (LieSubmodule.mem_top y)
  have hmem' := (derivedSeries F Y 1).smul_mem (2 : F)⁻¹ hmem
  rwa [h',inv_smul_smul₀ two_ne_zero] at hmem'

omit [CharZero F] [HasCentralRadical F L] in
/-- The inverse of the moving block of the derivative of twisted conjugation. -/
theorem movingInverse (hs : IsCompl X (Y).toSubmodule) :
    ∃ A : X ≃ₗ[F] X, ∀ x : X, (A x : L) - T (A x) = x := by
  let D : X →ₗ[F] X := -((T.toLinearMap - 1).rangeRestrict.comp (X).subtype)
  have he (x : X) : (D x : L) = (x : L) - T x := neg_sub _ _
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro x hx
    have h : T x = x := (sub_eq_zero.mp ((he x).symm.trans (congrArg Subtype.val hx))).symm
    exact Subtype.ext (Submodule.disjoint_def.mp hs.disjoint (x : L) x.2
      ((mem_lieEquivFixedSubalgebra_iff T x).mpr h))
  let E := LinearEquiv.ofInjectiveEndo D hi
  exact ⟨E.symm,fun x => (he _).symm.trans (congrArg Subtype.val (E.apply_symm_apply x))⟩

omit [CharZero F] [HasCentralRadical F L] in
/-- Commuting automorphisms act separately on the two summands. -/
theorem onAxes (S : L ≃ₗ⁅F⁆ L) (h : ∀ v, T (S v) = S (T v)) :
    ∃ (a : X ≃ₗ[F] X) (g : Y ≃ₗ⁅F⁆ Y), (∀ x : X, (a x : L) = S x) ∧ ∀ y : Y, (g y : L) = S y := by
  have hX : ∀ x ∈ X, S x ∈ X := by
    rintro _ ⟨x,rfl⟩
    refine ⟨S x,?_⟩
    change T (S x) - S x = S (T x - x)
    rw [h,map_sub]
  have hY : ∀ y ∈ (Y).toSubmodule, S y ∈ (Y).toSubmodule := by
    intro y hy
    apply (mem_lieEquivFixedSubalgebra_iff T _).mpr
    rw [h,(mem_lieEquivFixedSubalgebra_iff T _).mp hy]
  let a := LinearEquiv.ofInjectiveEndo (S.toLinearMap.restrict hX)
    (fun _ _ he => Subtype.ext (S.injective (congrArg Subtype.val he)))
  let e := LinearEquiv.ofInjectiveEndo (S.toLinearMap.restrict hY)
    (fun _ _ he => Subtype.ext (S.injective (congrArg Subtype.val he)))
  let g : Y ≃ₗ⁅F⁆ Y := { e with map_lie' := fun {x y} => Subtype.ext (S.map_lie (x : L) y) }
  exact ⟨a,g,fun _ => rfl,fun _ => rfl⟩

end Langlands.Endoscopy.Generic.Transverse
