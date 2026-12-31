import Langlands.Endoscopy.Weighted.FacetSlopeDescent

/-! # Detecting a further fixer by preservation of slopes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Iwahori

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Ngo
open scoped CategoryTheory.MonObj GeometricLie RationalLie Langlands.GroupScheme.Lie.FieldLie
open FixesRational

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] Facet.affineBaseChange Facet.relationsFinite Facet.rootsFinite

variable {D : BasedDatum.{i,x,y}} {R I : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {v p : ToralPoint D ℚ} {d e s : ℚ}
  {W : Words I} {N : ℕ}

local notation "Ω" => SeparableClosure F
local notation "𝔤" => Additive (lieKernel C.G Ω)
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

variable {t : Transport R k} {f : C.Coordinates} {σ : Gal(Ω/F)} {τ : TameOperator k}

variable {q : ToralPoint D ℚ}

/-- At an interior point of a segment, whether a cut increases in the forward
step depends only on the slope toward the backward endpoint. -/
lemma cut_fiber (hv : v ∈ openSegment ℚ p q) (s d : ℚ) (a b : Option R)
    (hab : slope v p a = slope v p b) :
    cuts R a (v,s) < cuts R a (q,d) ↔ cuts R b (v,s) < cuts R b (q,d) := by
  obtain ⟨u,w,hu,hw,huw,hv⟩ := hv
  have eq (i : Option R) : w * (coordShift q i - coordShift v i) = -u * slope v p i := by
    have hc : u * coordShift p i + w * coordShift q i = coordShift v i := by
      rw [← hv]
      cases i <;> simp [coordShift]
    unfold slope
    linear_combination hc - coordShift v i * huw
  have cut (i : Option R) : cuts R i (v,s) < cuts R i (q,d) ↔ -u * slope v p i < w * (d-s) := by
    rw [← eq,mul_lt_mul_iff_right₀ hw]
    cases i with
    | none => change s < d ↔ 0 - (0 : ℚ) < d-s; constructor <;> intro <;> linarith
    | some a =>
      change s - v (D.datum.root a) < d - q (D.datum.root a) ↔
        q (D.datum.root a) - v (D.datum.root a) < d - s
      constructor <;> intro <;> linarith
  rw [cut,cut,hab]

lemma allowed_iff_project_zero (ht : C.Realizes t)
    {S : Set (Option R)} (hs : ∀ τ a, some a ∈ S ↔ some (t.index τ a) ∈ S)
    (X : f.lattice v s) :
    project C v s S (embed f v s X) = 0 ↔
    (none ∈ S → (f.leading v s X).1 = 0) ∧ (∀ a, some a ∈ S → (f.leading v s X).2 a = 0) := by
  classical
  let Z := (GeometricLie.extend Ω C.G X.val).val
  have hb : C.splitBound v s Z := (f.splitBound_iff _ _ _).mpr X.property
  have hfix (σ : Gal(Ω/F)) : σ • mask C S Z = mask C S Z := by
    obtain ⟨τ,hσ⟩ := WeightImage.exists_realizedBy B σ
    rw [smul_mask ht hσ Iff.rfl (hs τ),show σ • Z = Z from (GeometricLie.extend Ω C.G X.val).property σ]
  obtain ⟨Y,hY⟩ := exists_lattice f (bound_mask S hb) hfix
  have hred : project C v s S (embed f v s X) = embed f v s Y :=
    congrArg (reduce C v s) (Subtype.ext hY.symm)
  have hc := congrArg C.expand.symm ((f.spec Y.val).trans hY)
  rw [LinearEquiv.symm_apply_apply,mask_apply,show Z = _ from (f.spec X.val).symm,
    LinearEquiv.symm_apply_apply] at hc
  have ht' (χ : D.X) : (f.leading v s Y).1 χ =
      if none ∈ S then (f.leading v s X).1 χ else 0 := by
    have he := LinearMap.congr_fun (congrArg Prod.fst hc) χ
    change P.graded.reduce _ (f.toralPiece v s Y χ) =
      if none ∈ S then P.graded.reduce _ (f.toralPiece v s X χ) else 0
    split_ifs with ha
    · apply congrArg
      apply Subtype.ext
      apply Subtype.ext
      simp only [Set.indicator,ha,↓reduceIte] at he
      exact he
    · rw [← map_zero (P.graded.reduce s)]
      apply congrArg
      apply Subtype.ext
      apply Subtype.ext
      simp only [Set.indicator,ha,↓reduceIte,LinearMap.zero_apply] at he
      exact he
  have hr' (a : R) : (f.leading v s Y).2 a =
      if some a ∈ S then (f.leading v s X).2 a else 0 := by
    have he := congrFun (congrArg Prod.snd hc) a
    change P.graded.reduce (rootDepth v s a) ⟨_,Y.property.2 a⟩ =
      if some a ∈ S then P.graded.reduce (rootDepth v s a) ⟨_,X.property.2 a⟩ else 0
    split_ifs with ha
    · apply congrArg
      apply Subtype.ext
      apply Subtype.ext
      simp only [Set.indicator,ha,↓reduceIte] at he
      exact he
    · rw [← map_zero (P.graded.reduce (rootDepth v s a))]
      apply congrArg
      apply Subtype.ext
      apply Subtype.ext
      simp only [Set.indicator,ha,↓reduceIte] at he
      exact he
  rw [hred,embed_zero,Prod.ext_iff,LinearMap.ext_iff,funext_iff]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun ha => LinearMap.ext fun χ => ?_,fun a ha => ?_⟩
    · simpa only [ht',ite_eq_left ha] using! h₁ χ
    · simpa only [hr',ite_eq_left ha] using! h₂ a
  · rintro ⟨h₁,h₂⟩
    constructor
    · intro χ
      by_cases ha : none ∈ S
      · rw [ht',ite_eq_left ha,h₁ ha]; rfl
      · rw [ht',ite_eq_right ha]; rfl
    · intro a
      by_cases ha : some a ∈ S
      · rw [hr',ite_eq_left ha,h₂ a ha]; rfl
      · rw [hr',ite_eq_right ha]; rfl

lemma project_pure {S : Set (Option R)} {r : ℚ} {x : Layer C v s}
    (hx : (slices C v p s).Pure r x) (h : ∀ a, slope v p a = r → a ∈ S) :
    project C v s S x = x := by
  change project C v s {a | slope v p a = r} x = x at hx
  rw [← hx,project_inter,Set.inter_eq_right.mpr (show {a | slope v p a = r} ⊆ S from fun a => h a)]

lemma project_zero_of_disjoint {S : Set (Option R)} {r : ℚ} {x : Layer C v s}
    (hx : (slices C v p s).Pure r x) (h : ∀ a, slope v p a = r → a ∉ S) :
    project C v s S x = 0 := by
  change project C v s {a | slope v p a = r} x = x at hx
  rw [← hx,project_inter,show S ∩ {a | slope v p a = r} = ∅ from
    Set.eq_empty_of_forall_notMem fun a ha => h a ha.2 ha.1,project_empty]

lemma project_zero_action {S : Set (Option R)} (hs : ∀ a b, slope v p a = slope v p b →
    (a ∈ S ↔ b ∈ S)) {g : rationalPoints C.G} (hg : g ∈ C.fixer v)
    (hpres : ∀ {r} {y : Layer C v s}, (slices C v p s).Pure r y →
      (slices C v p s).Pure r (onLayer hg s y)) (x : Layer C v s)
    (hx : project C v s S x = 0) : project C v s S (onLayer hg s x) = 0 := by
  let L := slices C v p s
  rw [← L.sum x,map_sum,map_sum]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases h : ∃ a ∈ S, slope v p a = r
  · obtain ⟨a,ha,har⟩ := h
    have hm (b) (hb : slope v p b = r) : b ∈ S := (hs a b (har.trans hb.symm)).mp ha
    have he : L.proj r x = 0 := by
      rw [← project_pure (L.pure_proj r x) hm]
      change project C v s S (project C v s {a | slope v p a = r} x) = 0
      rw [project_inter,Set.inter_comm,← project_inter,hx,map_zero]
    rw [he,map_zero,map_zero]
  · exact project_zero_of_disjoint (hpres (L.pure_proj r x)) fun a har ha => h ⟨a,ha,har⟩

lemma carries_next (ht : C.Realizes t) {e : ℕ} (he : 0 < e) (hgrid : f.Gridded e)
    (hP : t.Position p) (hv : t.Position v) (hseg : v ∈ openSegment ℚ p q)
    (hstep : NoCrossing R e v q) {g : rationalPoints C.G} (hg : g ∈ C.fixer v)
    (hpres : ∀ {s r} {y : Layer C v s}, (slices C v p s).Pure r y →
      (slices C v p s).Pure r (onLayer hg s y))
    {X : RationalLie.Space C.G} (hX : X ∈ f.lattice q d) : g • X ∈ f.lattice q d := by
  obtain ⟨s,hc⟩ := hstep.exists_cut he d
  obtain ⟨hle,hdet⟩ := hgrid.detect hc (ht.leading_range s hv f).le
  let Y : f.lattice v s := ⟨X,hle hX⟩
  let S := {a | cuts R a (v,s) < cuts R a (q,d)}
  have hs (a b : Option R) (h : slope v p a = slope v p b) : a ∈ S ↔ b ∈ S :=
    cut_fiber hseg s d a b h
  have heq (Z : f.lattice v s) : Z.val ∈ f.lattice q d ↔ project C v s S (embed f v s Z) = 0 :=
    (hdet Z).trans (allowed_iff_project_zero ht
      (S := S) (fun τ a => hs _ _ (slope_index hv hP τ a).symm) Z).symm
  apply (heq ⟨g • X,f.smul_mem_lattice hg Y.property⟩).mpr
  rw [embed_action hg Y]
  exact project_zero_action hs hg hpres _ ((heq Y).mp hX)

lemma fixes_of_sample (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (hw : C.NormalizedBy W) (ht : C.Realizes t) {e : ℕ} (he : 0 < e) (hgrid : f.Gridded e)
    (hP : t.Position p) (hv : t.Position v) (hq : t.Position q)
    (hseg : v ∈ openSegment ℚ p q) (hstep : NoCrossing R e v q)
    {g l : rationalPoints C.G} (hg : g ∈ C.fixer v) (hgp : g ∈ C.fixer p)
    (hl : l ∈ C.fixer v) (hlp : l ∈ C.fixer p)
    (hs : ∀ i, 0 < slope v p (some i) → sample hg hgp i = sample hl hlp i) :
    g⁻¹ * l ∈ C.fixer q := by
  have hgl := (C.fixer v).mul_mem ((C.fixer v).inv_mem hg) hl
  have hlg := (C.fixer v).mul_mem ((C.fixer v).inv_mem hl) hg
  refine (FixesRational.fixesRational hp hr hw ht hq _).mpr
    ⟨((C.fixes_iff _ _).mp hgl).1, fun d X => ?_⟩
  rw [f.splitBound_iff,f.splitBound_iff]
  constructor
  · intro h
    have hy := carries_next ht he hgrid hP hv hseg hstep hlg
      (fun {_ _ y} hy => pure_of_sample hp hr hw hl hlp hg hgp
        (fun i hi => (hs i hi).symm) y hy) h
    rw [← mul_smul,show l⁻¹ * g * (g⁻¹ * l) = 1 by group,one_smul] at hy
    exact hy
  · exact carries_next ht he hgrid hP hv hseg hstep hgl
      (fun {_ _ y} hy => pure_of_sample hp hr hw hg hgp hl hlp hs y hy)

private theorem relIndex_bound {G : Type*} [Group G] (H K : Subgroup G)
    {Idx : Type*} [Finite Idx] (l : K → Idx) (hl : ∀ a b, l a = l b → a.val⁻¹ * b.val ∈ H) :
    H.relIndex K ≤ Nat.card Idx := by
  classical
  let Q := K ⧸ H.subgroupOf K
  let rep : Q → K := fun x => x.out
  apply Nat.card_le_card_of_injective (fun x : Q => l (rep x))
  intro x y h
  have hh : (rep x : Q) = (rep y : Q) := QuotientGroup.eq.mpr (hl _ _ h)
  exact (Quotient.out_eq x).symm.trans (hh.trans (Quotient.out_eq y))

/-- A short segment imposes at most one independent coordinate per increasing
root of the depth-zero grade, with descent imposed simultaneously. -/
theorem fixerStepBound_of_lattice (hL : LatticeStepStatement.{i,x,y,r,u}) :
    FixerStepBoundStatement.{i,x,y,r,u} := by
  intro D I R k _ _ F _ _ _ _ A B P C W t N e p v q f hp hr hw ht he hgrid hP hv hq hseg hstep
  classical
  rw [hL ht hgrid hv hq hseg hstep]
  let K := C.fixer v ⊓ C.fixer p
  choose X hX using fun g : K => exists_data f ht hv hP g.property.1 g.property.2
  let S := part t v (toward v p R)
  let : Finite S := by
    let := finiteGrade t v 0
    exact Finite.of_injective (Set.inclusion (show S ⊆ (t.grade v 0 : Set _) from
      fun _ hx => hx.1)) (Set.inclusion_injective _)
  let data : K → S := fun g => ⟨f.leading v 0 (X g),(hX g).1⟩
  apply relIndex_bound _ K data
  intro g l h
  have heq : embed f v 0 (X g) = embed f v 0 (X l) := embed_equal (congrArg Subtype.val h)
  refine fixes_of_sample hp hr hw ht he hgrid hP hv hq hseg hstep
    g.property.1 g.property.2 l.property.1 l.property.2 ?_
  intro i hi
  rw [← (hX g).2 i hi,← (hX l).2 i hi,heq]

end Langlands.Endoscopy.Weighted.Facet.Iwahori
