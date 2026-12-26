import Langlands.Endoscopy.Weighted.FacetPositionDescentInputs
import Langlands.Endoscopy.Weighted.FacetGaloisBound
import Langlands.Endoscopy.Weighted.FacetRationalLift
import Langlands.Endoscopy.Weighted.FacetVertex

/-! # Rational descent of a position in a geometric subsystem: reduction to two inputs -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Plancherel
open scoped CategoryTheory.MonObj RationalLie GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace PositionDescent

attribute [local instance] Chart.rootsFinite

/-- A rational number lying below exactly the same rationals as finitely many values,
each infinite or with denominator prime to `p`, has denominator prime to `p`. -/
theorem tame_of_bounds {p : ℕ} {J : Type*} [Finite J] (κ : J → WithTop ℝ)
    (hκ : ∀ j, κ j = ⊤ ∨ ∃ q : ℚ, ¬ p ∣ q.den ∧ κ j = ((q : ℝ) : WithTop ℝ)) {x : ℚ}
    (h : ∀ d : ℚ, d ≤ x ↔ ∀ j, ((d : ℝ) : WithTop ℝ) ≤ κ j) : ¬ p ∣ x.den := by
  classical
  intro hx
  have hlt : ∀ j, ∃ e : ℚ, x < e ∧ ((e : ℝ) : WithTop ℝ) ≤ κ j := by
    intro j
    rcases hκ j with h' | ⟨q, hq, h'⟩
    · exact ⟨x + 1, by linarith, by rw [h']; exact le_top⟩
    · refine ⟨q, ?_, by rw [h']⟩
      have hle : x ≤ q := by
        have := (h x).mp le_rfl j
        rw [h'] at this
        exact_mod_cast this
      rcases hle.lt_or_eq with hlt | heq
      · exact hlt
      · exact absurd (heq ▸ hx) hq
  choose e he using hlt
  have : Fintype J := Fintype.ofFinite J
  let T : Finset ℚ := insert (x + 1) (Finset.univ.image e)
  have hT : T.Nonempty := Finset.insert_nonempty _ _
  have hxd : x < T.min' hT := by
    refine (Finset.lt_min'_iff T hT).mpr fun y hy => ?_
    rcases Finset.mem_insert.mp hy with rfl | hy
    · linarith
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
      exact (he j).1
  have hd : ∀ j, (((T.min' hT : ℚ) : ℝ) : WithTop ℝ) ≤ κ j := fun j =>
    le_trans (by
      have := T.min'_le (e j) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem e (Finset.mem_univ j)))
      exact_mod_cast this) (he j).2
  exact absurd ((h _).mpr hd) (not_le.mpr hxd)

section Field

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- Nonzero elements of the generated tame field have values with denominators
prime to the residue characteristic. -/
theorem val_tame {z : Ω} (hz : z ∈ B.tameField) (h0 : z ≠ 0) :
    ∃ q : ℚ, ¬ ringChar k ∣ q.den ∧ ν z = ((q : ℝ) : WithTop ℝ) := by
  obtain ⟨e, he⟩ := B.exists_mem_adjoin_root hz
  obtain ⟨n, hn⟩ := Denominator.stage_addValuation B e he h0
  refine ⟨(n : ℚ) / (e.val : ℚ), fun h => e.prop.2 ?_, ?_⟩
  · have h1 := Rat.den_dvd n (e.val : ℤ)
    rw [Rat.divInt_eq_div] at h1
    push_cast at h1
    exact h.trans (Int.natCast_dvd_natCast.mp h1)
  · rw [hn]
    push_cast
    rfl

end Field

section Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- An automorphism fixing the tame field acts on split coordinates coefficientwise. -/
theorem smul_expand_of_fix {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    (g : Gal(Ω/F)) (hg : ∀ x : B.tameField, g x.val = x.val) (X : ToralPoint D Ω) (z : R → Ω) :
    g • C.expand (X, z) = C.expand ((galoisValues g).comp X, fun a => g (z a)) := by
  obtain ⟨τ, σ, hτ, hσ, -⟩ := LiftGrade.exists_realizedBy B g
  have h1 : τ.RealizedBy B 1 := ⟨σ, hτ, fun x => by
    rw [AlgEquiv.one_apply]
    exact (hg x).symm.trans (hσ x)⟩
  have hg' : τ.RealizedBy B g := ⟨σ, hτ, hσ⟩
  have e1 := hC.tangent τ 1 h1 X
  rw [one_smul] at e1
  have hX := congrArg Prod.fst (C.expand.injective e1)
  have hsplit : ∀ (Y : ToralPoint D Ω) (z : R → Ω),
      C.expand (Y, z) = C.expand (Y, 0) + ∑ a, z a • C.root a := by
    intro Y z
    rw [show ∑ a, z a • C.root a = C.expand (0, z) from (C.roots z).symm,
      ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  have htor : changePoint (t.weight τ) (galoisValues g) X = (galoisValues g).comp X := by
    refine LinearMap.ext fun χ => ?_
    have hχ := LinearMap.congr_fun hX χ
    change X χ = (weylPoint (t.weight τ) X) χ at hχ
    change g ((weylPoint (t.weight τ) X) χ) = g (X χ)
    rw [← hχ]
  have hroot : ∀ a, g • (z a • C.root a) = g (z a) • C.root a := fun a => by
    rw [LiftGrade.smul_scalar C.G, hC.tame g hg a]
  rw [hsplit X z, LiftGrade.smul_add' C.G, hC.tangent τ g hg', LiftGrade.smul_sum' C.G, htor,
    hsplit ((galoisValues g).comp X) (fun a => g (z a))]
  simp only [hroot]

/-- A geometric Lie vector fixed by the automorphisms fixing the tame field has
all its split coordinates in the tame field. -/
theorem coords_mem_of_fixed {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {Z : Additive (lieKernel C.G Ω)} (hZ : ∀ σ ∈ B.tameField.fixingSubgroup, σ • Z = Z) :
    (∀ χ, (C.expand.symm Z).1 χ ∈ B.tameField) ∧ ∀ a, (C.expand.symm Z).2 a ∈ B.tameField := by
  have hfix : ∀ σ ∈ B.tameField.fixingSubgroup,
      (∀ χ, σ ((C.expand.symm Z).1 χ) = (C.expand.symm Z).1 χ) ∧
        ∀ a, σ ((C.expand.symm Z).2 a) = (C.expand.symm Z).2 a := by
    intro σ hσ
    have hg : ∀ x : B.tameField, σ x.val = x.val :=
      fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.val x.property
    have e := hZ σ hσ
    rw [← C.expand.apply_symm_apply Z, ← Prod.mk.eta (p := C.expand.symm Z),
      smul_expand_of_fix hC σ hg] at e
    have e' := C.expand.injective e
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · exact LinearMap.congr_fun (congrArg Prod.fst e') χ
    · exact congrFun (congrArg Prod.snd e') a
  have hmem : ∀ y : Ω, (∀ σ ∈ B.tameField.fixingSubgroup, σ y = y) → y ∈ B.tameField := by
    intro y hy
    rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr hy
  exact ⟨fun χ => hmem _ fun σ hσ => (hfix σ hσ).1 χ,
    fun a => hmem _ fun σ hσ => (hfix σ hσ).2 a⟩

/-- A lower bound for the values of a toral point holds on all characters once it
holds on a generating set. -/
theorem toral_bound_iff {s : Set D.X} (hs : Submodule.span ℤ s = ⊤) (Y : ToralPoint D Ω)
    (c : WithTop ℝ) : (∀ χ, c ≤ ν (Y χ)) ↔ ∀ χ ∈ s, c ≤ ν (Y χ) := by
  refine ⟨fun h χ _ => h χ, fun h χ => ?_⟩
  have hχ : χ ∈ Submodule.span ℤ s := by
    rw [hs]
    exact Submodule.mem_top
  rw [← Submodule.mem_toAddSubgroup, Submodule.span_int_eq_addSubgroupClosure] at hχ
  induction hχ using AddSubgroup.closure_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero, AddValuation.map_zero]; exact le_top
  | add x y _ _ hx hy =>
    rw [map_add]
    exact le_trans (le_min hx hy) (AddValuation.map_add _ _ _)
  | neg x _ hx => rw [map_neg, AddValuation.map_neg]; exact hx

/-- The root condition of a depth bound, with the position moved to the other side. -/
theorem rootDepth_le_iff (v : ToralPoint D ℚ) (d : ℚ) (a : R) (y : WithTop ℝ) :
    ((rootDepth v d a : ℝ) : WithTop ℝ) ≤ y ↔
      ((d : ℝ) : WithTop ℝ) ≤ y + ((v (D.datum.root a) : ℝ) : WithTop ℝ) := by
  induction y using WithTop.recTopCoe with
  | top => simp
  | coe y =>
    rw [← WithTop.coe_add, WithTop.coe_le_coe, WithTop.coe_le_coe, rootDepth, Rat.cast_sub]
    constructor <;> intro <;> linarith

/-- If the depths at which a vector fixed by the automorphisms of the tame field
satisfies the bounds of a tame position are those below `x`, then `x` is tame. -/
theorem tame_of_fixed_bound {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} (hv : TamePoint (ringChar k) v) {Z : Additive (lieKernel C.G Ω)}
    (hZ : ∀ σ ∈ B.tameField.fixingSubgroup, σ • Z = Z) {x : ℚ}
    (h : ∀ d : ℚ, d ≤ x ↔ C.splitBound v d Z) : ¬ ringChar k ∣ x.den := by
  classical
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := D.X)
  obtain ⟨h1, h2⟩ := coords_mem_of_fixed hC hZ
  let κ : s ⊕ R → WithTop ℝ := Sum.elim (fun j => ν ((C.expand.symm Z).1 j.val))
    (fun b => ν ((C.expand.symm Z).2 b) + ((v (D.datum.root b) : ℝ) : WithTop ℝ))
  refine tame_of_bounds κ ?_ fun d => (h d).trans ?_
  · rintro (j | b)
    · by_cases h0 : (C.expand.symm Z).1 j.val = 0
      · left
        simp [κ, h0]
      · obtain ⟨q, hq, e⟩ := val_tame (h1 j.val) h0
        exact Or.inr ⟨q, hq, e⟩
    · by_cases h0 : (C.expand.symm Z).2 b = 0
      · left
        simp [κ, h0]
      · obtain ⟨q, hq, e⟩ := val_tame (h2 b) h0
        refine Or.inr ⟨q + v (D.datum.root b), primeDen_add hp hq (hv _), ?_⟩
        simp only [κ, Sum.elim_inr, e]
        push_cast
        rfl
  · rw [Chart.splitBound, toral_bound_iff hs]
    constructor
    · rintro ⟨ht, hr⟩ (j | b)
      · exact ht j.val (Finset.mem_coe.mpr j.property)
      · exact (rootDepth_le_iff v d b _).mp (hr b)
    · intro hall
      exact ⟨fun j hj => hall (Sum.inl ⟨j, Finset.mem_coe.mp hj⟩),
        fun b => (rootDepth_le_iff v d b _).mpr (hall (Sum.inr b))⟩

end Chart

section Galois

variable {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

local notation "Ω" => SeparableClosure F

/-- Galois automorphisms are compatible with the adjoint action. -/
theorem smul_adjoint (σ : Gal(Ω/F)) (h : GeometricLie.Points Ω G)
    (X : Additive (lieKernel G Ω)) :
    σ • adjoint G Ω h X = adjoint G Ω (σ • h) (σ • X) :=
  adjoint_naturality G σ.toAlgHom h X

omit [IsAffineHom G.X.hom] in
/-- The geometric point of a rational point is Galois fixed. -/
theorem smul_rational (n : rationalPoints G) (σ : Gal(Ω/F)) :
    σ • Lie.affineMap G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F G n) =
      Lie.affineMap G (Algebra.ofId F Ω) (AffineWeil.sectionsCoeffEquiv F G n) := by
  change Lie.affineMap G σ.toAlgHom (Lie.affineMap G (Algebra.ofId F Ω) _) = _
  rw [← Lie.affineMap_comp,
    show σ.toAlgHom.comp (Algebra.ofId F Ω) = Algebra.ofId F Ω from Subsingleton.elim _ _]

omit [IsAffineHom G.X.hom] in
/-- The values of rational characters at a geometric point fixed by an automorphism
are fixed by it. -/
theorem character_fixed (h : GeometricLie.Points Ω G) (χ : rationalCharacters G)
    (σ : Gal(Ω/F)) (hσ : σ • h = h) :
    σ (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F Ω) (h ≫ χ.toMul.hom.hom)).val =
      (Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F Ω) (h ≫ χ.toMul.hom.hom)).val := by
  have e := Gm.affineUnitsEquiv_naturality (CommRingCat.of F) (CommAlgCat.ofHom σ.toAlgHom)
    (h ≫ χ.toMul.hom.hom)
  have he : GroupScheme.affinePointMap (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp
      (CommAlgCat.ofHom σ.toAlgHom) (h ≫ χ.toMul.hom.hom) = h ≫ χ.toMul.hom.hom := by
    conv_rhs => rw [← hσ]
    rfl
  rw [he] at e
  exact (congrArg Units.val e).symm

end Galois

end PositionDescent

open PositionDescent in
/-- The descent of positions follows from the subgroup carry and the tame
representative. -/
theorem facetPositionDescentReduction : FacetPositionDescentReductionStatement.{i,x,y,r,u} := by
  intro hA hT D R S U k _ _ N hN hrank F _ _ _ _ A B P C M W t hW hC g hg s hs h i hi hM
    v r hv n hex
  obtain ⟨w, m, hcarry⟩ := hA hN hrank W t hW hC g hg s hs h i hi hM v r hv n hex
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  set n' := rationalPoints.map i m * n with hn'
  set nb := Lie.affineMap C.G (Algebra.ofId F (SeparableClosure F))
    (AffineWeil.sectionsCoeffEquiv F C.G n') with hnb_def
  have hnb : ∀ σ : Gal(SeparableClosure F/F), σ • nb⁻¹ = nb⁻¹ := by
    intro σ
    change Lie.affineMap C.G σ.toAlgHom nb⁻¹ = nb⁻¹
    rw [map_inv]
    exact congrArg (·⁻¹) (smul_rational C.G n' σ)
  have htr : ∀ (d : ℚ) (Y : Additive (lieKernel C.G (SeparableClosure F))),
      (C.rechart g).splitBound w d Y ↔
        C.splitBound v d (adjoint C.G (SeparableClosure F) nb⁻¹ Y) := by
    intro d Y
    have e := hcarry.bounds d (adjoint C.G (SeparableClosure F) nb⁻¹ Y)
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at e
  have hvG : C.GaloisStable v := hC.position_iff.mp hv.1
  have hroot : ∀ a : R, ¬ ringChar k ∣ (w (D.datum.root a)).den := by
    intro a
    have hra : (C.rechart g).root a = adjoint C.G (SeparableClosure F) g (C.root a) := by
      change adjoint C.G (SeparableClosure F) (g * C.g) _ = _
      rw [map_mul, Module.End.mul_apply]
      rfl
    refine tame_of_fixed_bound hC hv.2.1
      (Z := adjoint C.G (SeparableClosure F) nb⁻¹ (adjoint C.G (SeparableClosure F) g (C.root a)))
      ?_ fun d => ?_
    · intro σ hσ
      have hσ' : ∀ x : B.tameField, σ x.val = x.val :=
        fun x => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.val x.property
      rw [smul_adjoint, smul_adjoint, hC.tame σ hσ' a, hg σ hσ, hnb σ]
    · rw [← htr, ← hra, (C.rechart g).splitBound_root_iff]
  have hchar : ∀ χ : rationalCharacters C.G,
      ¬ ringChar k ∣ (w (LeviHeight.restrict C.p C.L χ)).den := by
    intro χ
    have e := hcarry.height χ
    have hmem : ((Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F (SeparableClosure F))
        (g ≫ χ.toMul.hom.hom)).val : SeparableClosure F) ∈ B.tameField := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField]
      exact (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ =>
        character_fixed C.G g χ σ (hg σ hσ)
    obtain ⟨q, hq, hqe⟩ := val_tame hmem (Units.ne_zero _)
    obtain ⟨j, hj⟩ : ∃ j : ℤ, valuationHeight C.G n' χ = (j : ℝ) :=
      ⟨_, by simp [valuationHeight]; exact (Int.cast_neg _).symm⟩
    rw [hqe, hj, ← WithTop.coe_add, WithTop.coe_eq_coe] at e
    have e' : q + j = (w - v) (LeviHeight.restrict C.p C.L χ) := by exact_mod_cast e
    have hwv : w (LeviHeight.restrict C.p C.L χ) =
        (q + j) + v (LeviHeight.restrict C.p C.L χ) := by
      rw [e', LinearMap.sub_apply]
      ring
    rw [hwv]
    refine primeDen_add hp (primeDen_add hp hq ?_) (hv.2.1 _)
    rw [Rat.den_intCast]
    exact hp.not_dvd_one
  obtain ⟨u', hu, hur, huc⟩ := hT hN hrank C w hroot hchar
  have hbu : ∀ d Y, (C.rechart g).splitBound u' d Y ↔ (C.rechart g).splitBound w d Y :=
    (C.rechart g).splitBound_eq_iff.mpr hur
  refine ⟨u', m, ⟨hs.position_iff.mpr fun σ d Y => ?_, hu, hv.2.2⟩,
    ⟨fun χ => ?_, fun d X => (hbu d _).trans (hcarry.bounds d X)⟩⟩
  · have hY : adjoint C.G (SeparableClosure F) nb⁻¹ (σ • Y) =
        σ • adjoint C.G (SeparableClosure F) nb⁻¹ Y := by
      rw [smul_adjoint, hnb σ]
    rw [hbu, hbu, htr, htr, hY]
    exact hvG σ d _
  · have e := hcarry.height χ
    rwa [LinearMap.sub_apply, ← huc χ, ← LinearMap.sub_apply] at e
end Langlands.Endoscopy.Weighted.Facet
