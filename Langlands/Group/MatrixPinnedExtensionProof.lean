import Langlands.Group.MatrixPinnedExtensionStatement
import Langlands.Group.MatrixTorusExtensionProof
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.Stabilization.StandardModel.MatrixRootLine
import Langlands.Stabilization.StandardModel.MatrixRootSubgroupGenerationProof
import Langlands.Stabilization.Elliptic.DualRealization.Transport
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PolynomialCurve
import Langlands.GroupScheme.Torus.RationalCocharacterLift
import Langlands.GroupScheme.Rational.PositiveRootStabilizerAveraging
import Langlands.LinearAlgebra.RootDatumWeylChambers
import Langlands.Topology.ComplexCharacterExtension

/-! # Conjugating pinned families through a central inclusion -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open Langlands.Endoscopy.Parameter Langlands.Stabilization Langlands.GroupScheme
open Langlands.Stabilization.StandardModel Langlands.Stabilization.Elliptic.DualRealization
open Langlands.Stabilization.Elliptic.DualModelConstruction (PolyCurve)
open Langlands.Endoscopy.Weighted.LatticeExponential (Dual)
open MulAut (conj)
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Langlands.Group.MatrixTorusExtension
open DiagonalTorusLie

namespace Pinning

variable {G : Type} [Group G]

theorem conj_prod (a b x : G) : conj (a * b) x = conj a (conj b x) := by
  simp only [MulAut.conj_apply, mul_inv_rev, mul_assoc]

theorem undo (a x : G) : conj a⁻¹ (conj a x) = x := by
  rw [← conj_prod, inv_mul_cancel, map_one, MulAut.one_apply]

theorem redo (a x : G) : conj a (conj a⁻¹ x) = x := by
  rw [← conj_prod, mul_inv_cancel, map_one, MulAut.one_apply]

theorem conjugate_action (a b x : G) : conj (conj a b) (conj a x) = conj a (conj b x) := by
  rw [MulAut.conj_apply (conj a b), MulAut.conj_apply b, map_mul, map_mul, map_inv]

theorem mem_conj {K : Subgroup G} {a x : G} (ha : a ∈ K) (hx : x ∈ K) : conj a x ∈ K :=
  K.mul_mem (K.mul_mem ha hx) (K.inv_mem ha)

theorem norm_conj {K : Subgroup G} {a x : G} (ha : a ∈ Subgroup.normalizer (K : Set G))
    (hx : x ∈ K) : conj a x ∈ K := (Subgroup.mem_normalizer_iff.mp ha x).mp hx

variable {n : ℕ} {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
  {H : Subgroup (ComplexGL n)} {j : Dual Y →* ComplexGL n} {k : Dual X →* ComplexGL n}

structure Curve (H : Subgroup (ComplexGL n)) (j : Dual Y →* ComplexGL n) (y : Y)
    (u : ℂ → ComplexGL n) : Prop where
  ne : y ≠ 0
  inj : Function.Injective u
  mem : ∀ r, u r ∈ H
  poly : PolyCurve u
  weight : ∀ z r, conj (j z) (u r) = u ((z (ofAdd y) : ℂ) * r)

theorem Curve.root {y : Y} {u : ℂ → ComplexGL n} (h : Curve H j y u) : IsCurveRoot H j y :=
  ⟨h.ne, u, h.inj, h.poly.add, h.mem, h.poly.poly, h.weight⟩

theorem Curve.unique {x y : Y} {u : ℂ → ComplexGL n}
    (h : Curve H j x u) (h' : Curve H j y u) : x = y := by
  apply eq_of_forall_char
  intro z
  apply Units.ext
  simpa only [mul_one] using h.inj ((h.weight z 1).symm.trans (h'.weight z 1))

theorem Curve.transport {x : X} {u : ℂ → ComplexGL n} (h : Curve H k x u)
    {a : ComplexGL n} (ha : a ∈ H) (e : X ≃+ Y)
    (he : ∀ z, conj a (k (z.comp e.toAddMonoidHom.toMultiplicative)) = j z) :
    Curve H j (e x) (fun r => conj a (u r)) := by
  refine ⟨(map_ne_zero_iff e e.injective).mpr h.ne, (conj a).injective.comp h.inj,
    fun r => mem_conj ha (h.mem r), ⟨fun r s => ?_,conj_entries_polynomial a u h.poly.poly⟩,?_⟩
  · rw [h.poly.add, map_mul]
  · intro z r
    rw [← he, conjugate_action, h.weight]
    rfl

theorem transport_root {x : X} (h : IsCurveRoot H k x) {a : ComplexGL n} (ha : a ∈ H)
    (e : X ≃+ Y) (he : ∀ z, conj a (k (z.comp e.toAddMonoidHom.toMultiplicative)) = j z) :
    IsCurveRoot H j (e x) := by
  obtain ⟨hne,u,hi,hadd,hm,hp,hw⟩ := h
  exact ((show Curve H k x u from ⟨hne,hi,hm,⟨hadd,hp⟩,hw⟩).transport ha e he).root

/-- A base and parametrized simple roots in the indicated chart. -/
structure Data (H : Subgroup (ComplexGL n)) (j : Dual Y →* ComplexGL n) where
  D : Type
  α : D → Y
  u : D → ℂ → ComplexGL n
  indep : LinearIndependent ℤ α
  curve : ∀ d, Curve H j (α d) (u d)
  signed : ∀ y, IsCurveRoot H j y → y ∈ AddSubmonoid.closure (Set.range α) ∨
    -y ∈ AddSubmonoid.closure (Set.range α)

structure Carries (p q : Data H j) (a : ComplexGL n) : Prop where
  norm : a ∈ Subgroup.normalizer (j.range : Set _)
  maps : ∀ d, ∃ e, ∀ r, conj a (p.u d r) = q.u e r

theorem Carries.mul {p q t : Data H j} {a b : ComplexGL n}
    (ha : Carries q t a) (hb : Carries p q b) : Carries p t (a * b) := by
  refine ⟨Subgroup.mul_mem _ ha.norm hb.norm, fun d => ?_⟩
  obtain ⟨e,he⟩ := hb.maps d
  obtain ⟨f,hf⟩ := ha.maps e
  exact ⟨f,fun r => by rw [conj_prod, he, hf]⟩

theorem closure_map {D : Type} {α : D → X} (f : X →ₗ[ℤ] Y) {x : X}
    (h : x ∈ AddSubmonoid.closure (Set.range α)) :
    f x ∈ AddSubmonoid.closure (Set.range (f ∘ α)) := by
  rw [Set.range_comp]
  change f x ∈ AddSubmonoid.closure (f.toAddMonoidHom '' Set.range α)
  rw [← AddMonoidHom.map_mclosure f.toAddMonoidHom]
  exact ⟨x,h,rfl⟩

theorem maxTorus [Module.Free ℤ Y] [Module.Finite ℤ Y] (hj : IsChart H j) :
    IsMaximalMatrixTorus H j.range := by
  obtain ⟨p,w,hw⟩ := hj.2.2.2.2.2.1
  exact isMaximalMatrixTorus_of_centralizer
    (isMatrixTorus_range (Module.finBasis ℤ Y) j p w hw) hj.2.2.2.2.2.2

variable [Module.Free ℤ Y] [Module.Finite ℤ Y]

theorem normalize (hj : IsChart H j) {I : Type} {s : I → ComplexGL n} (hs : Pinned H s) :
    ∃ a ∈ H, ∃ p : Data H j, ∀ σ, Carries p p (conj a (s σ)) ∧ Carries p p (conj a (s σ))⁻¹ := by
  obtain ⟨_,X,_,hfin,hfree,k,Δ,u,hk,hli,hspan,hroot,hact⟩ := hs
  obtain ⟨a,ha,hat⟩ := matrixMaximalTorusConjugacy H hj.1 hj.2.1 _ _ (maxTorus hk) (maxTorus hj)
  obtain ⟨v,l,hl⟩ := hk.2.2.2.2.2.1
  obtain ⟨v',l',hl'⟩ := hj.2.2.2.2.2.1
  obtain ⟨e,he⟩ := exists_latticeEquiv_of_conj k j hk.2.2.2.1 hj.2.2.2.1 v v' l l' hl hl' a hat
  let α : Δ → Y := fun x => e x.val
  have hcurve (x : Δ) : Curve H j (α x) (fun r => conj a (u x r)) := by
    obtain ⟨hr,hi,hadd,hm,hp,hw⟩ := hroot x x.property
    exact (show Curve H k x.val (u x) from ⟨hr.1,hi,hm,⟨hadd,hp⟩,hw⟩).transport ha e he
  have hsign (y) (hy : IsCurveRoot H j y) : y ∈ AddSubmonoid.closure (Set.range α) ∨
      -y ∈ AddSubmonoid.closure (Set.range α) := by
    have hx := transport_root hy (H.inv_mem ha) e.symm (conj_symm k j a e he)
    obtain ⟨c,hc,hc'⟩ := hspan _ hx
    have hm : c.sum (fun x m => m • x) ∈ AddSubmonoid.closure (Set.range (fun x : Δ => x.val)) := by
      apply AddSubmonoid.sum_mem
      intro x h
      apply AddSubmonoid.nsmul_mem
      apply AddSubmonoid.subset_closure
      exact ⟨⟨x,hc h⟩,rfl⟩
    have hm' : e (c.sum (fun x m => m • x)) ∈ AddSubmonoid.closure (Set.range α) :=
      closure_map e.toIntLinearEquiv.toLinearMap hm
    rcases hc' with h | h
    · left; rwa [← h,e.apply_symm_apply] at hm'
    · right; rwa [← h,map_neg,e.apply_symm_apply] at hm'
  let p : Data H j := ⟨Δ,α,fun x r => conj a (u x r),
    hli.map_injOn e.toIntLinearEquiv.toLinearMap e.injective.injOn,hcurve,hsign⟩
  refine ⟨a,ha,p,fun σ => ?_⟩
  obtain ⟨d,hd,ht,hu⟩ := hact σ
  have hn : s σ ∈ Subgroup.normalizer (k.range : Set _) := by
    refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨?_,?_⟩
    · rintro ⟨z,rfl⟩
      exact ⟨_,(ht z).symm⟩
    · rintro ⟨z,hz⟩
      refine ⟨z.comp d.toAddMonoidHom.toMultiplicative, (conj (s σ)).injective ?_⟩
      rw [← show k z = conj (s σ) x from hz, MulAut.conj_apply, ht]
      congr 1
      exact MonoidHom.ext fun y => congrArg (fun b => z (ofAdd b)) (d.apply_symm_apply y.toAdd)
  have hn' : conj a (s σ) ∈ Subgroup.normalizer (j.range : Set _) := by
    apply Subgroup.mem_normalizer_iff.mpr
    intro y
    obtain ⟨x,rfl⟩ := (conj a).surjective y
    change conj a x ∈ j.range ↔ conj (conj a (s σ)) (conj a x) ∈ j.range
    rw [conjugate_action]
    exact (hat x).symm.trans ((Subgroup.mem_normalizer_iff.mp hn x).trans (hat _))
  have hm (x : Δ) (r : ℂ) : conj (conj a (s σ)) (p.u x r) = conj a (u (d x) r) := by
    change conj (conj a (s σ)) (conj a (u x r)) = _
    rw [conjugate_action, MulAut.conj_apply (s σ), hu x x.property]
  refine ⟨⟨hn',fun x => ⟨⟨d x,hd.subset (Set.mem_image_of_mem d x.property)⟩,hm x⟩⟩,
    ⟨Subgroup.inv_mem _ hn',fun y => ?_⟩⟩
  obtain ⟨x,hx,heq⟩ := show y.val ∈ d '' Δ by rw [hd]; exact y.property
  refine ⟨⟨x,hx⟩, fun r => ?_⟩
  have h := hm ⟨x,hx⟩ r
  change conj (conj a (s σ)) _ = conj a (u (d x) r) at h
  rw [heq] at h
  change conj _ (conj a (u y.val r)) = _
  rw [← h, undo]

structure Height (p : Data H j) where
  ψ : Y →ₗ[ℤ] ℤ
  m : ℤ
  pos : 0 < m
  simple : ∀ d, ψ (p.α d) = m

omit [Module.Free ℤ Y] in
theorem height (p : Data H j) : Nonempty (Height p) := by
  classical
  let b := Module.Basis.span p.indep
  let φ := b.constr ℤ (fun _ => (1 : ℤ))
  obtain ⟨m,ψ,hm,hψ⟩ := RationalCocharacterLift.exists_extension_smul _ φ
  have h (d) : ψ (p.α d) = m := by
    have h := hψ (b d)
    rw [show φ (b d) = 1 by simp [φ],mul_one] at h
    simpa only [b, Module.Basis.coe_span_apply] using h
  rcases lt_or_gt_of_ne hm with hneg | hpos
  · exact ⟨-ψ,-m,neg_pos.mpr hneg,fun d => by rw [LinearMap.neg_apply,h]⟩
  · exact ⟨ψ,m,hpos,h⟩

variable {p q : Data H j}

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem bound (f : Y →ₗ[ℤ] ℤ) (m : ℤ) (hm : 0 < m) (hf : ∀ d, m ≤ f (p.α d))
    {y : Y} (hy : y ∈ AddSubmonoid.closure (Set.range p.α)) :
    y = 0 ∨ m ≤ f y ∧ (y ∈ Set.range p.α ∨ 2 * m ≤ f y) := by
  induction hy using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨d,rfl⟩ := hx
    exact Or.inr ⟨hf d,Or.inl ⟨d,rfl⟩⟩
  | zero => exact Or.inl rfl
  | add x y _ _ hx hy =>
    rcases hx with rfl | ⟨hx,hx'⟩
    · rwa [zero_add]
    rcases hy with rfl | ⟨hy,_⟩
    · rw [add_zero]; exact Or.inr ⟨hx,by assumption⟩
    rw [map_add]
    exact Or.inr ⟨by omega,Or.inr (by omega)⟩

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem Height.test (b : Height p) {y : Y} (hy : IsCurveRoot H j y) :
    (b.m ≤ b.ψ y ∧ y ∈ AddSubmonoid.closure (Set.range p.α)) ∨ b.ψ y ≤ -b.m := by
  have h {x : Y} := bound (y := x) b.ψ b.m b.pos (p := p) (fun d => (b.simple d).ge)
  rcases p.signed y hy with h₁ | h₁
  · exact Or.inl ⟨((h h₁).resolve_left hy.1).1,h₁⟩
  · have h₂ := ((h h₁).resolve_left (neg_ne_zero.mpr hy.1)).1
    rw [map_neg] at h₂
    exact Or.inr (by omega)

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem Height.regular (b : Height p) {y : Y} (hy : IsCurveRoot H j y) : b.ψ y ≠ 0 := by
  have := b.pos
  rcases b.test hy with h | h <;> omega

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem Height.lift (A : Model H j) (b : Height p) :
    ∃ ν : cocharacterLattice A.S, IsGenericCocharacter A.i ν ∧
      ∀ y, latticePairing A.S (A.X y) ν = b.ψ y := by
  obtain ⟨ν,hν⟩ := A.hS.isPerfPair_latticePairing.bijective_right.surjective
    (b.ψ.comp A.X.symm.toLinearMap)
  have h (y) : latticePairing A.S (A.X y) ν = b.ψ y := by
    have ht := LinearMap.congr_fun hν (A.X y)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, A.X.symm_apply_apply] at ht
    exact ht
  refine ⟨ν,?_,h⟩
  intro α hα
  obtain ⟨y,rfl⟩ := A.X.surjective α
  rw [h]
  exact b.regular ((A.hroot y).mpr hα)

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem action (hj : IsChart H j) (A : Model H j) (a : normalizerPoints A.i) :
    ∃ e : Y ≃+ Y,
      (∀ z : Dual Y, conj (A.ρ.rationalMatrix a.val)
        (j (z.comp e.toAddMonoidHom.toMultiplicative)) = j z) ∧
      ∀ y, A.X (e y) = weylAction A.i a (A.X y) := by
  obtain ⟨v,l,hl⟩ := hj.2.2.2.2.2.1
  obtain ⟨e,he⟩ := exists_latticeEquiv_of_conj j j hj.2.2.2.1 hj.2.2.2.1 v v l l hl hl _
    (Subgroup.mem_normalizer_iff.mp ((A.hn a.val).mp a.property))
  refine ⟨e,he,fun y => ?_⟩
  apply A.X.symm.injective
  rw [A.X.symm_apply_apply]
  apply eq_of_forall_char
  intro z
  exact (A.action a y z (z.comp e.toAddMonoidHom.toMultiplicative)
    ((mul_inv_eq_iff_eq_mul).mp (he z))).symm

open Langlands.LinearAlgebra.RootDatumWeylChambers

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
/-- Align the signs of two heights by conjugation in the torus normalizer. -/
theorem align (hj : IsChart H j) (A : Model H j) (b : Height p) (c : Height q) :
    ∃ a ∈ H, ∃ e : Y ≃+ Y,
      (∀ z : Dual Y, conj a (j (z.comp e.toAddMonoidHom.toMultiplicative)) = j z) ∧
      ∀ y, IsCurveRoot H j y → (0 < b.ψ y ↔ 0 < c.ψ (e y)) := by
  classical
  obtain ⟨J,hJ,P,hP,_⟩ := rootDatumExistenceIndependent ℂ _ A.hG _ A.hS _ A.hi
  have hw := (GroupScheme.weylGroup ℂ _ A.hG _ A.hS _ A.hi J P hP).1
  let := weylImageFintypeOfClosedSplitTorus _ _ A.hS _ A.hi.2.1
  have hw' (w : P.Aut) (h : w ∈ P.weylGroup) : w.weightEquiv ∈ weylImage A.i := by
    rw [hw]
    exact ⟨w,h,rfl⟩
  let : Finite P.weylGroup := Finite.of_injective
    (fun w : P.weylGroup => (⟨w.val.weightEquiv,hw' _ w.property⟩ : weylImage A.i))
    (fun _ _ h => Subtype.ext (RootPairing.Equiv.weightHom_injective P (congrArg Subtype.val h)))
  let := Fintype.ofFinite J
  obtain ⟨ν,hν,hb⟩ := b.lift A
  obtain ⟨ν',hν',hc⟩ := c.lift A
  have reg {ν₀ : cocharacterLattice A.S} (h : IsGenericCocharacter A.i ν₀) (i : J) :
      P.root' i ν₀ ≠ 0 := by
    change P.toLinearMap (P.root i) ν₀ ≠ 0
    rw [hP.1]
    exact h _ (show P.root i ∈ GroupScheme.roots A.i by rw [← hP.2.1]; exact ⟨i,rfl⟩)
  obtain ⟨w,hs⟩ := exists_same_signs P Set.univ (reg hν) (reg hν')
  obtain ⟨a,ha⟩ := hw' w.val (reflectionSubgroup_le P _ w.property)
  obtain ⟨e,he,he'⟩ := action hj A a
  refine ⟨_,A.hrange.le ⟨a.val,rfl⟩,e,he,fun y hy => ?_⟩
  have hr := (A.hroot y).mp hy
  rw [← hP.2.1] at hr
  obtain ⟨i,hi⟩ := hr
  rw [← hb,← hc,he',ha,← hi,show w.val.weightEquiv (P.root i) = P.root (w.val.indexEquiv i)
    from w.val.root_weightMap_apply P P i]
  have h := hs i (Set.mem_univ _)
  have h' := w.val.root'_coweightEquiv i (w.val.coweightEquiv ν')
  simp only [LinearEquiv.symm_apply_apply] at h'
  rw [← h'] at h
  change 0 < P.toLinearMap (P.root i) ν ↔ 0 < P.toLinearMap (P.root (w.val.indexEquiv i)) ν' at h
  rwa [hP.1] at h

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem simple_image (b : Height p) (c : Height q) (e : Y ≃+ Y)
    (hr : ∀ y, IsCurveRoot H j y → IsCurveRoot H j (e y))
    (hr' : ∀ y, IsCurveRoot H j y → IsCurveRoot H j (e.symm y))
    (hs : ∀ y, IsCurveRoot H j y → (0 < b.ψ y ↔ 0 < c.ψ (e y))) (d : p.D) :
    ∃ d', q.α d' = e (p.α d) := by
  have hb := b.pos
  have hc := c.pos
  have hd := (p.curve d).root
  have hpos := (hs _ hd).mp (by rwa [b.simple])
  have hmem := (c.test (hr _ hd)).resolve_right (by omega)
  let f := b.ψ.comp e.symm.toIntLinearEquiv.toLinearMap
  have hf (i) : b.m ≤ f (q.α i) := by
    have hi := hr' _ (q.curve i).root
    have h := (hs _ hi).mpr (by rw [e.apply_symm_apply,c.simple]; exact hc)
    exact ((b.test hi).resolve_right (by omega)).1
  have h := ((bound f b.m hb (p := q) hf hmem.2).resolve_left (hr _ hd).1).2
  apply h.resolve_right
  change ¬ 2 * b.m ≤ b.ψ (e.symm (e (p.α d)))
  rw [e.symm_apply_apply,b.simple]
  omega

open MatrixRootLine

/-- Any two polynomial root maps of the same weight differ by rescaling. -/
theorem compare (hj : IsChart H j) {y : Y} {u u' : ℂ → ComplexGL n}
    (h : Curve H j y u) (h' : Curve H j y u') :
    ∃ a : ℂˣ, ∀ r : ℂ, u ((a : ℂ) * r) = u' r := by
  obtain ⟨⟨c⟩,hle,hmax⟩ := isMaximalMatrixTorus_iff_chart.mp (maxTorus hj)
  obtain ⟨v,L,hv,hL⟩ := exists_coordinates hj c
  have hm {w} (hw : Curve H j y w) : hw.poly.velocity ∈ weight hj.1 c (L y) := by
    rw [mem]
    constructor
    · apply (TangentExp.tangent_iff hj.1).mpr
      intro r
      rw [show TangentExp.curve hw.poly.velocity r = w r by
        apply Units.ext
        rw [TangentExp.curve_val,hw.poly.val_eq_exp]]
      exact hw.mem r
    · intro z
      obtain ⟨t,rfl⟩ := v.surjective z
      rw [hv,hL]
      have hc := Langlands.Endoscopy.Cover.RootsForward.velocity_conj hw.poly (j t) _ (hw.weight t)
      have he := congrArg (fun A => A * (j t).val) hc
      simpa only [Matrix.smul_mul,Matrix.mul_assoc,
        show ((j t)⁻¹).val * (j t).val = 1 from (j t).inv_val,mul_one] using he
  have hy : IsRoot H c (L y) := (root_iff hj.1 c _).mpr
    ⟨(map_ne_zero_iff L L.injective).mpr h.ne,
      by rw [Submodule.ne_bot_iff]; exact ⟨_,hm h,h.poly.velocity_ne_zero h.inj⟩⟩
  have hd := (line matrixScheme matrixRootScheme hj.reductive hj.neutral c hle hmax hy).2
  let V : weight hj.1 c (L y) := ⟨_,hm h⟩
  have hn : V ≠ 0 := fun he => h.poly.velocity_ne_zero h.inj (congrArg Subtype.val he)
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_nonzero' V hn).mp hd ⟨_,hm h'⟩
  have he : a • h.poly.velocity = h'.poly.velocity := congrArg Subtype.val ha
  have ha' : a ≠ 0 := by
    intro h0
    rw [h0,zero_smul] at he
    exact h'.poly.velocity_ne_zero h'.inj he.symm
  refine ⟨Units.mk0 a ha',fun r => Units.ext ?_⟩
  change (u (a * r)).val = _
  rw [h.poly.val_eq_exp,h'.poly.val_eq_exp,← he, mul_comm a r,mul_smul]

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem prescribe (p : Data H j) (v : p.D → ℂˣ) :
    ∃ z : Dual Y, ∀ d, z (ofAdd (p.α d)) = v d := by
  classical
  let B := Module.Basis.span p.indep
  let f := B.constr ℤ fun i => Additive.ofMul (v i)
  let k := (Submodule.span ℤ (Set.range p.α)).subtype.toAddMonoidHom.toMultiplicative
  have hk : Function.Injective k := fun _ _ h => congrArg ofAdd (Subtype.ext (congrArg toAdd h))
  obtain ⟨t,ht⟩ := Langlands.Topology.exists_complex_character_extension k hk
    f.toAddMonoidHom.toMultiplicativeLeft
  refine ⟨t,fun d => ?_⟩
  rw [← Module.Basis.coe_span_apply p.indep d]
  change (t.comp k) (ofAdd (B d)) = _
  rw [ht]
  change (f (B d)).toMul = _
  rw [show f _ = _ from B.constr_basis ℤ _ d]
  rfl

/-- Two pinnings at the same torus are conjugate under its normalizer in the group. -/
theorem match_data (hj : IsChart H j) (A : Model H j) (p q : Data H j) :
    ∃ a ∈ H, Carries p q a ∧ Carries q p a⁻¹ := by
  classical
  obtain ⟨b⟩ := height p
  obtain ⟨c⟩ := height q
  obtain ⟨a,ha,e,he,hs⟩ := align hj A b c
  have hr (y) (hy : IsCurveRoot H j y) := transport_root hy ha e he
  have hr' (y) (hy : IsCurveRoot H j y) :=
    transport_root hy (H.inv_mem ha) e.symm (conj_symm j j a e he)
  choose f hf using simple_image b c e hr hr' hs
  have hsur : Function.Surjective f := by
    intro i
    obtain ⟨d,hd⟩ := simple_image c b e.symm hr' hr (fun y hy => by
      have h := hs _ (hr' _ hy)
      rwa [e.apply_symm_apply,iff_comm] at h) i
    refine ⟨d,q.indep.injective ?_⟩
    rw [hf,hd,e.apply_symm_apply]
  have hcomp (d) : ∃ t : ℂˣ, ∀ r : ℂ, conj a (p.u d ((t : ℂ) * r)) = q.u (f d) r := by
    have h := q.curve (f d)
    rw [hf] at h
    exact compare hj ((p.curve d).transport ha e he) h
  choose t ht using hcomp
  obtain ⟨z,hz⟩ := prescribe p t
  have ha' : a ∈ Subgroup.normalizer (j.range : Set _) := by
    refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨?_,?_⟩
    · rintro ⟨s,rfl⟩
      have h := conj_symm j j a e he s
      exact ⟨s.comp e.symm.toAddMonoidHom.toMultiplicative,by rw [← h,inv_inv]; group⟩
    · rintro ⟨s,hs'⟩
      exact ⟨_,(conj a).injective ((he s).trans hs')⟩
  have hz' : j z ∈ j.range := ⟨z,rfl⟩
  have hn := Subgroup.mul_mem _ ha' (Subgroup.le_normalizer hz')
  have hm (d r) : conj (a * j z) (p.u d r) = q.u (f d) r := by
    rw [conj_prod,(p.curve d).weight,hz,ht]
  refine ⟨_,H.mul_mem ha (hj.2.2.2.2.1 hz'),⟨hn,fun d => ⟨f d,hm d⟩⟩,
    ⟨Subgroup.inv_mem _ hn, fun i => ?_⟩⟩
  obtain ⟨d,rfl⟩ := hsur i
  exact ⟨d,fun r => by rw [← hm,undo]⟩

omit [Module.Free ℤ Y] [Module.Finite ℤ Y] in
theorem propagate (p : Data H j) (P : Y → Prop) (h0 : P 0) (hadd : ∀ x y, P x → P y → P (x + y))
    (hneg : ∀ x, P (-x) → P x) (hs : ∀ d, P (p.α d)) {y} (hy : IsCurveRoot H j y) : P y := by
  have h {x} (hx : x ∈ AddSubmonoid.closure (Set.range p.α)) : P x := by
    induction hx using AddSubmonoid.closure_induction with
    | mem a ha =>
      obtain ⟨d,rfl⟩ := ha
      exact hs d
    | zero => exact h0
    | add x y _ _ hx hy => exact hadd x y hx hy
  exact (p.signed _ hy).elim h (fun h' => hneg _ (h h'))

omit [Module.Free ℤ Y] in
theorem stabilizer_torus (hj : IsChart H j) (A : Model H j) {a : ComplexGL n}
    (ha : a ∈ H) (hp : Carries p p a) : a ∈ j.range := by
  obtain ⟨b⟩ := height p
  obtain ⟨ν,hν,hb⟩ := b.lift A
  obtain ⟨u,rfl⟩ := A.hrange.ge ha
  let v : normalizerPoints A.i := ⟨u,(A.hn _).mpr hp.norm⟩
  obtain ⟨e,he,he'⟩ := action hj A v
  have hs (d) : b.ψ (e (p.α d)) = b.ψ (p.α d) := by
    obtain ⟨i,hi⟩ := hp.maps d
    have h := (p.curve d).transport ha e he
    change Curve H j _ (fun r => conj (A.ρ.rationalMatrix u) (p.u d r)) at h
    rw [funext hi] at h
    rw [h.unique (p.curve i),b.simple,b.simple]
  have heq : (QuotientGroup.mk v : relativeWeylGroup A.i) = 1 := by
    apply hasTrivialPositiveRootStabilizer A.i A.hG (A.hi.isMaximalSplitTorus A.hS) hν
    intro α hα
    obtain ⟨y,rfl⟩ := A.X.surjective α
    have h := propagate p (fun x => b.ψ (e x) = b.ψ x) (by rw [map_zero])
      (fun x y hx hy => by rw [map_add,map_add,map_add,hx,hy])
      (fun x hx => by simpa only [map_neg,neg_inj] using hx) hs ((A.hroot y).mpr hα)
    rw [relativeWeylCharacterAction_mk,← he',hb,hb,h]
  have hw : weylAction A.i v = 1 := by
    rw [← relativeWeylCharacterAction_mk,heq,map_one]
  have hid (y) : e y = y := A.X.injective ((he' y).trans (by rw [hw]; rfl))
  rw [← hj.2.2.2.2.2.2]
  refine ⟨ha,Subgroup.mem_centralizer_iff.mpr ?_⟩
  rintro _ ⟨z,rfl⟩
  have h := he z
  rw [show z.comp e.toAddMonoidHom.toMultiplicative = z from
    MonoidHom.ext fun y => congrArg (fun x => z (ofAdd x)) (hid y.toAdd), MulAut.conj_apply] at h
  exact (mul_inv_eq_iff_eq_mul.mp h).symm

/-- An inner automorphism preserving a pinning is trivial. -/
theorem stabilizer (hj : IsChart H j) (A : Model H j) {a : ComplexGL n}
    (ha : a ∈ H) (hp : Carries p p a) (x : ComplexGL n) (hx : x ∈ H) : conj a x = x := by
  obtain ⟨z,rfl⟩ := stabilizer_torus hj A ha hp
  have hs (d) : z (ofAdd (p.α d)) = 1 := by
    obtain ⟨i,hi⟩ := hp.maps d
    have h := (p.curve d).transport ha (AddEquiv.refl Y) (fun t => by
      change j z * j t * (j z)⁻¹ = j t
      rw [← map_mul,mul_comm z,map_mul,mul_inv_cancel_right])
    rw [funext hi] at h
    have he : d = i := p.indep.injective (h.unique (p.curve i))
    subst i
    apply Units.ext
    simpa only [mul_one,Units.val_one] using (p.curve d).inj
      (((p.curve d).weight z 1).symm.trans (hi 1))
  have hz (y) (hy : IsCurveRoot H j y) : z (ofAdd y) = 1 :=
    propagate p (fun a => z (ofAdd a) = 1) (map_one z)
      (fun a b h₁ h₂ => by rw [ofAdd_add,map_mul,h₁,h₂,one_mul])
      (fun a h => by simpa only [ofAdd_neg,map_inv,inv_eq_one] using h) hs hy
  let K := H ⊓ Subgroup.centralizer ({j z} : Set _)
  have hK : K = H := by
    apply matrixRootSubgroupGeneration Y H K hj.1 hj.2.1 hj.2.2.1 inf_le_left j hj.2.2.2.1
      _ hj.2.2.2.2.2.1 hj.2.2.2.2.2.2
    · intro y hy
      have h := hz y hy
      obtain ⟨hn,u,hi,hadd,hm,hpoly,hw⟩ := hy
      refine ⟨hn,u,hi,hadd,fun r => ⟨hm r,Subgroup.mem_centralizer_iff.mpr ?_⟩,hpoly,hw⟩
      rintro _ rfl
      apply mul_inv_eq_iff_eq_mul.mp
      rw [hw,h,Units.val_one,one_mul]
    · rintro _ ⟨t,rfl⟩
      refine ⟨hj.2.2.2.2.1 ⟨t,rfl⟩,Subgroup.mem_centralizer_iff.mpr ?_⟩
      rintro _ rfl
      rw [← map_mul,← map_mul,mul_comm z t]
  have hk : x ∈ K := hK.ge hx
  exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hk.2 (j z) rfl)

variable {n₁ : ℕ} {Y₁ : Type} [AddCommGroup Y₁]
  {H₁ : Subgroup (ComplexGL n₁)} {j₁ : Dual Y₁ →* ComplexGL n₁}
  {f : Y₁ →ₗ[ℤ] Y} {A : Model H j} {B : Model H₁ j₁}

omit [Module.Finite ℤ Y] in
theorem independent [Module.Free ℤ Y₁] [Module.Finite ℤ Y₁]
    (A : Model H j) (B : Model H₁ j₁) (hj : IsChart H j) (hf : Function.Surjective f)
    (hr : Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y})
    (hn : ∀ w₁ ∈ H₁, w₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
      ∃ w ∈ H, Compatible j j₁ f w w₁) (t : Data H₁ j₁) :
    LinearIndependent ℤ (f ∘ t.α) := by
  obtain ⟨r,d,hd,hker,_,hzero⟩ := A.projection B hj hf hr hn
  let g := A.restrict B f
  have hi := (complete_map g (A.restrict_surjective B hf) r (LinearEquiv.refl ℤ _) d hd hker).1
  have h : Submodule.span ℤ (Set.range t.α) ≤ LinearMap.ker (r.comp B.X.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact hzero _ ((B.hroot _).mp (t.curve i).root)
  apply t.indep.map_injOn
  intro x hx y hy he
  apply B.X.injective
  apply hi
  refine Prod.ext ?_ ((show r (B.X x) = 0 from h hx).trans (show r (B.X y) = 0 from h hy).symm)
  change A.X (f (B.X.symm (B.X x))) = A.X (f (B.X.symm (B.X y)))
  rw [B.X.symm_apply_apply,B.X.symm_apply_apply,he]

section Restriction
omit [Module.Free ℤ Y] [Module.Finite ℤ Y]

/-- Conjugation by the second matrix on the image induces conjugation by the first. -/
structure Acts (i : H →* ComplexGL n₁) (g : ComplexGL n) (g₁ : ComplexGL n₁) : Prop where
  norm : g ∈ Subgroup.normalizer (H : Set _)
  eq : ∀ x y : H, conj g x.val = y.val → conj g₁ (i x) = i y

variable {i : H →* ComplexGL n₁} {g h : ComplexGL n} {g₁ h₁ : ComplexGL n₁}

theorem Acts.mul (hg : Acts i g g₁) (hh : Acts i h h₁) : Acts i (g * h) (g₁ * h₁) := by
  refine ⟨Subgroup.mul_mem _ hg.norm hh.norm,fun x y he => ?_⟩
  let u : H := ⟨_,norm_conj hh.norm x.property⟩
  rw [conj_prod] at he
  rw [conj_prod,hh.eq x u rfl,hg.eq u y he]

theorem Acts.inv (hg : Acts i g g₁) : Acts i g⁻¹ g₁⁻¹ := by
  refine ⟨Subgroup.inv_mem _ hg.norm,fun x y he => ?_⟩
  have h := hg.eq y x (by rw [← he,redo])
  rw [← h,undo]

theorem Acts.image (i : H →* ComplexGL n₁) (x : H) : Acts i x.val (i x) := by
  refine ⟨Subgroup.le_normalizer x.property,fun y z he => ?_⟩
  rw [← show conj x y = z from Subtype.ext he]
  simp only [MulAut.conj_apply,map_mul,map_inv]

theorem Acts.conjugate (hg : Acts i g g₁) (hh : Acts i h h₁) :
    Acts i (conj g h) (conj g₁ h₁) := (hg.mul hh).mul hg.inv

variable (P : Cover A B f)

theorem inside (x : H) : P.matrix x ∈ H₁ := B.hrange.le ⟨_,rfl⟩

theorem from_target (a : ComplexGL n₁) (ha : a ∈ H₁) :
    ∃ v : H, Acts P.matrix v.val a := by
  obtain ⟨c,v,rfl⟩ := P.matrix_generate a ha
  refine ⟨v,Subgroup.le_normalizer v.property,fun x y he => ?_⟩
  rw [conj_prod,(Acts.image P.matrix v).eq _ _ he,MulAut.conj_apply]
  exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp c.property.2 _ (inside P y)).symm

theorem reflects_torus (hj : IsChart H j) (hf : Function.Surjective f) (x : H) :
    P.matrix x ∈ j₁.range ↔ x.val ∈ j.range := by
  constructor
  · rintro ⟨z,hz⟩
    rw [← hj.2.2.2.2.2.2]
    refine ⟨x.property,Subgroup.mem_centralizer_iff.mpr ?_⟩
    rintro _ ⟨t,rfl⟩
    let y : H := ⟨j t,hj.2.2.2.2.1 ⟨t,rfl⟩⟩
    suffices y * x = x * y from congrArg Subtype.val this
    apply (P.matrix_closed hf).injective
    rw [map_mul,map_mul,← hz,show P.matrix y = _ from P.matrix_torus t _,← map_mul,← map_mul,
      mul_comm _ z]
  · rintro ⟨z,hz⟩
    let y : H := ⟨j z,hj.2.2.2.2.1 ⟨z,rfl⟩⟩
    rw [← show y = x from Subtype.ext hz]
    exact ⟨_,(P.matrix_torus z y.property).symm⟩

open Langlands.Stabilization.Elliptic.QuasiSplitRealization

/-- Lift a root curve through the inclusion, retaining polynomiality and its restricted weight. -/
theorem pull_curve [Module.Free ℤ Y] (hj : IsChart H j) (hf : Function.Surjective f)
    {y : Y₁} {u : ℂ → ComplexGL n₁} (hu : Curve H₁ j₁ y u) (hy : f y ≠ 0) :
    ∃ v : ℂ → H, Curve H j (f y) (fun r => (v r).val) ∧ ∀ r, P.matrix (v r) = u r := by
  obtain ⟨z,hz⟩ := exists_char_apply_eq hy (Units.mk0 2 (by norm_num))
  let a : H := ⟨j z,hj.2.2.2.2.1 ⟨z,rfl⟩⟩
  have hm (r) : ∃ x : H, P.matrix x = u r := by
    obtain ⟨b,hb⟩ := from_target P _ (hu.mem r)
    have h := hb.eq a (conj b a) rfl
    have h₂ : conj (P.matrix a) (u r) = u r * u r := by
      rw [show P.matrix a = _ from P.matrix_torus z _,hu.weight]
      change u ((z (ofAdd (f y)) : ℂ) * r) = _
      rw [hz,Units.val_mk0,two_mul,hu.poly.add]
    refine ⟨a * (conj b a)⁻¹,?_⟩
    rw [map_mul,map_inv,← h,MulAut.conj_apply,mul_inv_rev,mul_inv_rev,inv_inv,
      ← mul_assoc,← mul_assoc,← MulAut.conj_apply,h₂,mul_inv_cancel_right]
  choose v hv using hm
  have hi := (P.matrix_closed hf).injective
  refine ⟨v,⟨hy,fun r s he => hu.inj (by rw [← hv,← hv,show v r = v s from Subtype.ext he]),
    fun r => (v r).property,?_,?_⟩,hv⟩
  · let w := A.equiv.symm ∘ v
    have hw : (B.ρ.restrict P.emb).rationalMatrix ∘ w = u := by
      funext r
      exact (B.ρ.rationalMatrix_restrict P.emb _).trans (hv r)
    have hpoly := polynomialSubgroup_of_polyCurve (B.ρ.restrict P.emb) ((P.closed hf).comp B.hρ)
      (u := w) (by rw [hw]; exact hu.poly)
    have hw' : A.ρ.rationalMatrix ∘ w = (fun r => (v r).val) :=
      funext fun r => A.matrix_symm _
    rw [← hw']
    exact polyCurve_of_polynomialSubgroup A.ρ hpoly
  · intro t r
    let b : H := ⟨j t,hj.2.2.2.2.1 ⟨t,rfl⟩⟩
    suffices conj b (v r) = v ((t (ofAdd (f y)) : ℂ) * r) from congrArg Subtype.val this
    apply hi
    rw [MulAut.conj_apply,map_mul,map_mul,map_inv,hv,hv,show P.matrix b = _ from P.matrix_torus t _,
      ← MulAut.conj_apply,hu.weight]
    rfl

theorem pull_data [Module.Free ℤ Y] (hj : IsChart H j) (hf : Function.Surjective f)
    (hr : Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y})
    (t : Data H₁ j₁) (hi : LinearIndependent ℤ (f ∘ t.α)) :
    ∃ q : Data H j, ∀ g g₁, Acts P.matrix g g₁ → Carries t t g₁ → Carries q q g := by
  have hc (d) := pull_curve P hj hf (t.curve d)
    (show IsCurveRoot H j (f (t.α d)) from hr.mapsTo (t.curve d).root).1
  choose v hv he using hc
  have hs (y) (hy : IsCurveRoot H j y) :
      y ∈ AddSubmonoid.closure (Set.range (f ∘ t.α)) ∨
      -y ∈ AddSubmonoid.closure (Set.range (f ∘ t.α)) := by
    obtain ⟨x,hx,rfl⟩ := hr.surjOn hy
    rcases t.signed x hx with h | h
    · exact Or.inl (closure_map f h)
    · rw [← map_neg]
      exact Or.inr (closure_map f h)
  let q : Data H j := ⟨t.D,f ∘ t.α,fun d r => (v d r).val,hi,hv,hs⟩
  refine ⟨q,fun g g₁ hg ht => ⟨Subgroup.mem_normalizer_iff.mpr ?_,fun d => ?_⟩⟩
  · intro x
    by_cases hx : x ∈ H
    · let a : H := ⟨x,hx⟩
      let b : H := ⟨_,norm_conj hg.norm hx⟩
      change a.val ∈ j.range ↔ b.val ∈ j.range
      rw [← reflects_torus P hj hf,← reflects_torus P hj hf,← hg.eq a b rfl]
      exact Subgroup.mem_normalizer_iff.mp ht.norm _
    · exact iff_of_false (fun h => hx (hj.2.2.2.2.1 h))
        (fun h => hx ((Subgroup.mem_normalizer_iff.mp hg.norm x).mpr (hj.2.2.2.2.1 h)))
  · obtain ⟨e,he'⟩ := ht.maps d
    refine ⟨e,fun r => ?_⟩
    let b : H := ⟨_,norm_conj hg.norm (v d r).property⟩
    have h := hg.eq (v d r) b rfl
    rw [he,he',← he] at h
    exact congrArg Subtype.val ((P.matrix_closed hf).injective h.symm)

theorem twisted (i : H →* ComplexGL n₁) (hg : g ∈ Subgroup.normalizer (H : Set _)) (v : H)
    (ht : ∀ x y : H, conj g x.val = y.val → conj g₁ (i x) = i (v * y * v⁻¹)) :
    Acts i (v.val * g) g₁ := by
  refine ⟨Subgroup.mul_mem _ (Subgroup.le_normalizer v.property) hg,fun x y he => ?_⟩
  let a : H := ⟨_,norm_conj hg x.property⟩
  rw [conj_prod] at he
  exact (ht x a rfl).trans (congrArg i (Subtype.ext he))

end Restriction

theorem simultaneous [Module.Free ℤ Y₁] [Module.Finite ℤ Y₁]
    (P : Cover A B f) (hj : IsChart H j) (hj₁ : IsChart H₁ j₁) (hf : Function.Surjective f)
    (hr : Set.BijOn f {y | IsCurveRoot H₁ j₁ y} {y | IsCurveRoot H j y})
    (hn : ∀ w₁ ∈ H₁, w₁ ∈ Subgroup.normalizer (j₁.range : Set _) →
      ∃ w ∈ H, Compatible j j₁ f w w₁)
    {I : Type} (s : I → ComplexGL n) (t : I → ComplexGL n₁) (hs : Pinned H s) (ht : Pinned H₁ t)
    (htw : ∀ σ, ∃ v : H, ∀ x y : H, conj (s σ) x.val = y.val →
      conj (t σ) (P.matrix x) = P.matrix (v * y * v⁻¹)) :
    ∃ u ∈ H₁, ∀ σ, Acts P.matrix (s σ) (conj u (t σ)) := by
  obtain ⟨a,ha,p,hp⟩ := normalize hj hs
  obtain ⟨b,hb,r,hr'⟩ := normalize hj₁ ht
  obtain ⟨q,hq⟩ := pull_data P hj hf hr r (independent A B hj hf hr hn r)
  obtain ⟨c,hc,hqp,hpq⟩ := match_data hj A q p
  obtain ⟨b',hb'⟩ := from_target P b hb
  let a' : H := ⟨a,ha⟩
  let c' : H := ⟨c,hc⟩
  let e := c' * b'
  let u := P.matrix c' * b
  have hu : Acts P.matrix e.val u := (Acts.image P.matrix c').mul hb'
  refine ⟨P.matrix a'⁻¹ * u,H₁.mul_mem (inside P _) (H₁.mul_mem (inside P _) hb),fun σ => ?_⟩
  obtain ⟨v,hv⟩ := htw σ
  have hw := twisted P.matrix (hs.1 σ) v hv
  let w := conj e.val (v.val * s σ)
  let k := conj a (s σ)
  have hw' : Acts P.matrix w (conj u (t σ)) := hu.conjugate hw
  have hpres : Carries p p w := by
    have h := hq _ _ (hb'.conjugate hw) (hr' σ).1
    change Carries p p (conj (c * b'.val) (v.val * s σ))
    rw [conj_prod]
    exact (hqp.mul h).mul hpq
  have hdiff : w * k⁻¹ ∈ H := by
    have h := H.mul_mem (H.mul_mem (H.mul_mem e.property v.property)
      (norm_conj (hs.1 σ) (H.mul_mem (H.inv_mem e.property) ha))) (H.inv_mem ha)
    convert h using 1
    simp only [w,k,MulAut.conj_apply,mul_inv_rev,inv_inv,mul_assoc]
  have hk : k ∈ Subgroup.normalizer (H : Set _) :=
    mem_conj (Subgroup.le_normalizer ha) (hs.1 σ)
  have ht' : Acts P.matrix k (conj u (t σ)) := by
    refine ⟨hk,fun x y he => hw'.eq _ _ ?_⟩
    have h := stabilizer hj A hdiff (hpres.mul (hp σ).2) _ (norm_conj hk x.property)
    rw [conj_prod,undo,he] at h
    exact h
  rw [conj_prod]
  have h := (Acts.image P.matrix a'⁻¹).conjugate ht'
  change Acts _ (conj a⁻¹ (conj a (s σ))) _ at h
  rwa [undo] at h

end Pinning

open Pinning in
/-- The cover gives one inclusion with both compatible conjugacy and simultaneous pinned conjugacy. -/
theorem pinnedExtension : PinnedExtensionStatement := by
  intro n n₁ Y Y₁ _ _ _ _ _ _ H H₁ j j₁ hj hj₁ f hf hr hn
  obtain ⟨A⟩ := hj.model
  obtain ⟨B⟩ := hj₁.model
  obtain ⟨P⟩ := A.cover B hj hf hr hn
  refine ⟨P.matrix,P.matrix_closed hf,?_,P.matrix_torus,P.matrix_generate,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact inside P x
  · exact fun g g₁ hg ht hg₁ _ => P.matrix_conjugate hj g g₁ hg ht hg₁
  · intro I s t hs ht htw
    obtain ⟨u,hu,hu'⟩ := simultaneous P hj hj₁ hf hr hn s t hs ht htw
    exact ⟨u,hu,fun σ => (hu' σ).eq⟩

end Langlands.Group.MatrixTorusExtension
