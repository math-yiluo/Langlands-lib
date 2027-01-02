import Langlands.Endoscopy.Weighted.FacetCoverGenerators
import Langlands.Endoscopy.Weighted.FacetChartCoroots
import Langlands.Endoscopy.Weighted.FacetRootLiftProof
import Langlands.Endoscopy.Weighted.FacetTransportGenerationProof
import Langlands.Endoscopy.Weighted.TamePrincipalUnit

/-! # Integral coroot coordinates and the action on the geometric generators -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.CoverComparison

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {I : Type i}
  (β : Module.Basis I ℤ (Chart.corootModule R))

/-- The column of a coroot with entries evaluated in a commutative group. -/
def column {U : Type*} [CommGroup U] (a : R) (v : U) : I → U := fun j =>
  v ^ (β.repr ⟨D.datum.coroot' a, Submodule.subset_span ⟨a.val, a.property, rfl⟩⟩ j)

variable [Finite I]

/-- The coroot columns generate the entire group of torus coordinates. -/
theorem column_induction {U : Type*} [CommGroup U] {p : (I → U) → Prop}
    (h1 : p 1) (hm : ∀ x y, p x → p y → p (x * y))
    (hc : ∀ a v, p (column β a v)) (x : I → U) : p x := by
  let := Fintype.ofFinite I
  have h (z : Chart.corootModule R) (v : U) : p (fun j => v ^ (β.repr z j)) := by
    refine Submodule.span_induction
      (p := fun z hz => ∀ v : U, p (fun j => v ^ (β.repr ⟨z, hz⟩ j)))
      ?_ ?_ ?_ ?_ z.property v
    · rintro _ ⟨a, ha, rfl⟩ u
      exact hc ⟨a, ha⟩ u
    · intro u
      change p (fun j => u ^ (β.repr 0 j))
      simp only [map_zero, Finsupp.zero_apply, zpow_zero]
      exact h1
    · intro z w hz hw h k u
      change p (fun j => u ^ (β.repr (⟨z, hz⟩ + ⟨w, hw⟩) j))
      simp only [map_add, Finsupp.add_apply, zpow_add]
      exact hm _ _ (h u) (k u)
    · intro n z hz h u
      change p (fun j => u ^ (β.repr (n • ⟨z, hz⟩) j))
      simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, zpow_mul]
      exact h (u ^ n)
  let f (j l : I) := x j ^ β.repr (β j) l
  have hprod (s : Finset I) : p (∏ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using h1
    | @insert j s hj ih => rw [Finset.prod_insert hj]; exact hm _ _ (h _ _) ih
  have e : (∏ j, f j) = x := by
    funext l
    rw [Finset.prod_apply, Finset.prod_eq_single l]
    · simp [f]
    · intro j _ hj
      simp [f, Finsupp.single_apply, hj]
    · simp
  exact e ▸ hprod Finset.univ

variable {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {C : Chart R P}
  {J : GroupScheme (Spec (CommRingCat.of F))} {p : J ⟶ C.G}
  {β : Module.Basis I ℤ (Chart.corootModule R)} (S : C.CoverGenerators p β)

local notation "K" => SeparableClosure F
local notation "Γ" => Gal(K/F)

/-- Evaluation of the torus after applying the same homomorphism in every coordinate. -/
def eval {U : Type*} [CommGroup U] (e : U →* Kˣ) : (I → U) →* Points K J where
  toFun x := S.tor (fun j => e (x j))
  map_one' := by simp only [Pi.one_apply, map_one]; exact map_one S.tor
  map_mul' x y := by simp only [Pi.mul_apply, map_mul]; exact map_mul S.tor _ _

omit [Finite I] in
theorem eval_column {U : Type*} [CommGroup U] (e : U →* Kˣ) (a : R) (v : U) :
    eval S e (column β a v) = S.cor a (e v) := by
  rw [S.coord]
  unfold eval column Chart.corootParameter
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, map_zpow]

omit [Finite I] in
theorem eval_inj {U : Type*} [CommGroup U] {e : U →* Kˣ} (he : Function.Injective e) :
    Function.Injective (eval S e) := fun _ _ h => funext fun j => he (congrFun (S.inj h) j)

/-- Embedding of tame units into the separable closure. -/
def tame (B : TameFrame A) : B.tameFieldˣ →* Kˣ := Units.map B.tameField.subtype.toMonoidHom

theorem tame_inj (B : TameFrame A) : Function.Injective (tame B) :=
  fun _ _ h => Units.ext (Subtype.ext (congrArg Units.val h))

abbrev tor := eval S (tame B)
abbrev principal := eval S ((tame B).comp B.principalUnits.subtype)

omit [Finite I] in
theorem galois {t : Transport R k} (hC : C.Realizes t) {τ : TameOperator k}
    {σ : Γ} (hσ : τ.RealizedBy B σ) (a : R) (c : Kˣ)
    (hc : σ • C.root a = c.val • C.root (t.index τ a)) :
    σ • S.lift a = S.cor (t.index τ a) c * S.lift (t.index τ a) ∧
    ∀ v, σ • S.cor a v = S.cor (t.index τ a) (Units.map σ.toMonoidHom v) := by
  have h := S.conjugate σ 1 (t.weight τ) a (t.index τ a) c (by
    simpa using hC.torus τ σ hσ) (t.root τ a) (hC.coroot τ a) (by simpa using hc)
  simpa using h

omit [Finite I] in
theorem wild {t : Transport R k} (hC : C.Realizes t)
    {ρ : Γ} (hρ : ρ ∈ B.tameField.fixingSubgroup) (a : R) :
    ρ • S.lift a = S.lift a ∧ ∀ v, ρ • S.cor a v = S.cor a (Units.map ρ.toMonoidHom v) := by
  let τ : TameOperator k := ⟨1, 1⟩
  have he : ∀ z : B.tameField, ρ z.val = z.val :=
    fun z => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hρ _ z.property
  have hσ : τ.RealizedBy B ρ :=
    (TransportGeneration.realizedBy_congr (B := B) (g := ρ) (g' := 1) he).mpr
      TransportGeneration.realizedBy_one
  have ha := hC.tame ρ he a
  obtain ⟨c, -, hc⟩ := hC.multiplier τ ρ hσ a
  have hi : a = t.index τ a :=
    (TransportGeneration.root_smul_eq C (one_ne_zero : (1 : K) ≠ 0)
      (by rw [one_smul, ← ha]; exact hc : (1 : K) • C.root a =
        c.val.val • C.root (t.index τ a))).1
  have h := galois S hC hσ a 1 (by rw [← hi, ha, Units.val_one, one_smul])
  simpa only [← hi, map_one, one_mul] using h

theorem wild_tor {t : Transport R k} (hC : C.Realizes t)
    {ρ : Γ} (hρ : ρ ∈ B.tameField.fixingSubgroup) (x : I → Kˣ) :
    ρ • S.tor x = S.tor (fun j => Units.map ρ.toMonoidHom (x j)) := by
  let e := Units.map ρ.toMonoidHom
  change ρ • S.tor x = eval S e x
  refine column_induction β (p := fun y => ρ • S.tor y = eval S e y)
    (by rw [map_one, map_one, smul_one]) ?_ ?_ x
  · intro y z hy hz
    rw [map_mul, smul_mul', hy, hz, map_mul]
  · intro a v
    rw [eval_column]
    change ρ • S.tor (Chart.corootParameter β a v) = _
    rw [← S.coord]
    exact (wild S hC hρ a).2 v

/-- The wild-fixed geometric normalizer is generated by the tame torus and the lifts. -/
theorem tame_normalizer {t : Transport R k} (hC : C.Realizes t)
    {M : Subgroup (Points K J)} (ht : ∀ x, tor S x ∈ M) (hl : ∀ a, S.lift a ∈ M)
    (z : Points K J) (hz : ∀ ρ ∈ B.tameField.fixingSubgroup, ρ • z = z)
    (hn : ∀ h, ∃ h', (z ≫ p.hom.hom) * C.point h * (z ≫ p.hom.hom)⁻¹ = C.point h') :
    z ∈ M := by
  obtain ⟨x, l, rfl⟩ := S.generate z hn
  have hfix (j : I) (ρ : Γ) (hρ : ρ ∈ B.tameField.fixingSubgroup) :
      ρ (x j).val = (x j).val := by
    have hw (w : List R) : ρ • (w.map S.lift).prod = (w.map S.lift).prod := by
      induction w with
      | nil => simp only [List.map_nil, List.prod_nil, smul_one]
      | cons a w ih => rw [List.map_cons, List.prod_cons, smul_mul', ih, (wild S hC hρ a).1]
    have e := hz ρ hρ
    rw [smul_mul', hw, wild_tor S hC hρ, mul_left_inj] at e
    exact congrArg Units.val (congrFun (S.inj e) j)
  have hx (j : I) : (x j).val ∈ B.tameField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField]
    exact (IntermediateField.mem_fixedField_iff _ _).mpr (hfix j)
  let y (j : I) : B.tameFieldˣ := Units.mk0 ⟨(x j).val, hx j⟩
    (fun h => (x j).ne_zero (congrArg Subtype.val h))
  have e : tor S y = S.tor x := congrArg S.tor (funext fun j => Units.ext (show
    (tame B (y j)).val = (x j).val from rfl))
  rw [← e]
  apply M.mul_mem (ht _)
  apply M.list_prod_mem
  intro g hg
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
  exact hl a

omit [Finite I] in
theorem conjugate_lift (a b c : R)
    (e : D.datum.reflection a (D.datum.root b) = D.datum.root c) (d : Kˣ)
    (hd : adjoint C.G K (S.lift a ≫ p.hom.hom) (C.root b) = d.val • C.root c) :
    S.lift a * S.lift b * (S.lift a)⁻¹ = S.cor c d * S.lift c ∧
      ∀ v, S.lift a * S.cor b v * (S.lift a)⁻¹ = S.cor c v := by
  have he : D.datum.reflectionPerm a b = c.val :=
    D.datum.root.injective ((D.datum.root_reflectionPerm a b).trans e)
  have h := S.conjugate 1 (S.lift a) (D.datum.reflection a) b c d (by
    intro z
    obtain ⟨z', hz, hv⟩ := rootLiftReflection C a 1 _ (S.root a) z
    refine ⟨z', by rw [one_smul]; exact hz, fun χ => ?_⟩
    rw [hv, D.datum.reflection_same]; rfl) e (by
      intro χ
      rw [← he, D.datum.coroot'_reflectionPerm, LinearMap.comp_apply,
        LinearEquiv.coe_coe, D.datum.reflection_same])
    (by rw [one_smul]; exact hd)
  simp only [one_smul] at h
  refine ⟨h.1, fun v => (h.2 v).trans (congrArg (S.cor c) (Units.ext rfl))⟩

theorem reflection_index (C : Chart R P) (a b : C.p.toSplitPinning.rootIndex) :
    D.datum.reflection (C.L.index a) (D.datum.root (C.L.index b)) =
      D.datum.root (C.L.index (C.p.toSplitPinning.rootDatum.reflectionPerm a b)) := by
  apply C.L.weight.injective
  rw [← C.L.conjugate_apply, C.L.reflection, C.L.root, C.L.root,
    RootPairing.root_reflectionPerm]

omit [Finite I] in
theorem column_neg {U : Type*} [CommGroup U] (a c : R)
    (e : D.datum.reflection a (D.datum.root a) = D.datum.root c) (v : U) :
    column β c v = (column β a v)⁻¹ := by
  have he : D.datum.coroot c = - D.datum.coroot a := by
    rw [D.datum.coroot_eq_coreflection_of_root_eq e.symm, D.datum.coreflection_apply_self]
  have hc : D.datum.coroot' c = - D.datum.coroot' a := by
    ext χ
    change D.datum.toLinearMap χ (D.datum.coroot c) = - D.datum.toLinearMap χ (D.datum.coroot a)
    rw [he, map_neg]
  let z (j : R) : Chart.corootModule R :=
    ⟨D.datum.coroot' j, Submodule.subset_span ⟨j.val, j.property, rfl⟩⟩
  have hz : z c = - z a := Subtype.ext hc
  funext j
  change v ^ (β.repr (z c) j) = (v ^ (β.repr (z a) j))⁻¹
  rw [hz, map_neg, Finsupp.neg_apply, zpow_neg]

omit [Finite I] in
theorem point_root (C : Chart R P) (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (a : R) : adjoint C.G K (C.point h) (C.root a) =
      (Lie.characterValue (C.L.weight (D.datum.root a)) h : K) • C.root a := by
  have hw := mem_weightSpace.mp (C.mem a) K h
  have hid : lieKernelMapLinear ((GroupScheme.baseChange (algebraBaseMap F K)).obj C.G)
      (Algebra.ofId (CommRingCat.of K) K) (C.raw a) = C.raw a :=
    congrArg Additive.ofMul (lieKernelMap_id _ _)
  rw [hid] at hw
  rw [Chart.root, ← Module.End.mul_apply, ← map_mul, Chart.point, inv_mul_cancel_right,
    map_mul, Module.End.mul_apply, ← Lie.kernelBaseChangeLinearEquiv_adjoint, hw, map_smul, map_smul]

end Langlands.Endoscopy.Weighted.Facet.CoverComparison
