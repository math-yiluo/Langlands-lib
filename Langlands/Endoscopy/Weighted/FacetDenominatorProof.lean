import Langlands.Endoscopy.Weighted.FacetDenominator
import Langlands.Endoscopy.Weighted.TameStage
import Langlands.Endoscopy.Weighted.TameOperatorProof
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan

/-! # Uniform denominators for a split chart: proof

`denominatorStatement` proves `DenominatorStatement`. A basis of the rational Lie
algebra extends to a basis of the geometric Lie algebra
(`Lie.kernelBaseChangeBasis`), so it is finite. The coordinates of its vectors on a
generating family of characters and on the root lines are finitely many elements of
the generated tame field. They lie in one stage `U⟮π_m⟯` over the maximal unramified
extension `U`, with `m` prime to the residue characteristic. So do the coordinates of
every rational vector, which are base-field combinations of them, and nonzero
elements of that stage have values in `(1/m)ℤ`. For the shifts, a basis vector with
a nonzero coordinate on a root line `a` gives, by Galois invariance, the relation
`z (index τ a) = σ (z a) · c` with a multiplier `c` of value `shift τ a`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open LocalGalois.Separable Henniart.Laumon
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

attribute [local instance] rootsFinite

namespace Denominator

section Stage

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F} (B : TameFrame A)

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- The single-root stage `U⟮π_e⟯` over the maximal unramified extension `U`. -/
abbrev stage (e : TameIndex (ringChar k)) : IntermediateField (inertiaFixedField F) K :=
  IntermediateField.adjoin (inertiaFixedField F) {B.root e}

/-- Stages increase along divisibility of the indices. -/
theorem stage_mono {e m : TameIndex (ringChar k)} (h : e.val ∣ m.val) :
    stage B e ≤ stage B m :=
  IntermediateField.adjoin_simple_le_iff.mpr (B.root_mem_adjoin_of_dvd h)

/-- Finitely many elements of the generated tame field lie in one single-root stage. -/
theorem exists_common_stage {W : Type*} [Finite W] (z : W → K) (hz : ∀ j, z j ∈ B.tameField) :
    ∃ m : TameIndex (ringChar k), ∀ j, z j ∈ stage B m := by
  classical
  have : Fintype W := Fintype.ofFinite W
  choose e he using fun j => B.exists_mem_adjoin_root (hz j)
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  refine ⟨⟨∏ j, (e j).val, Finset.prod_pos fun j _ => (e j).2.1, fun h => ?_⟩,
    fun j => stage_mono B (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) (he j)⟩
  obtain ⟨j, -, hj⟩ := (hp.prime.dvd_finsetProd_iff _).mp h
  exact (e j).2.2 hj

/-- The nonzero elements of the stage `U⟮π_e⟯` have values in `(1/e)ℤ`. -/
theorem stage_addValuation (e : TameIndex (ringChar k)) {z : K} (hz : z ∈ stage B e)
    (h0 : z ≠ 0) : ∃ n : ℤ, ν z = (((n : ℝ) / e.val : ℝ) : WithTop ℝ) := by
  obtain ⟨c, hc, rfl⟩ := B.exists_sum_of_mem_adjoin_root e hz
  have hne : ∃ j < e.val, c j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact h0 (Finset.sum_eq_zero fun j hj => by rw [hall j (Finset.mem_range.mp hj), zero_mul])
  obtain ⟨j, -, -, n, -, hv, -⟩ := B.exists_leading_sum e c hc hne
  refine ⟨n * e.val + j, ?_⟩
  rw [hv]
  have he : (e.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr e.2.1.ne'
  congr 1
  push_cast
  field_simp

/-- Every tame operator is realized by an automorphism of the separable closure. -/
theorem exists_realizedBy_closure (τ : TameOperator k) : ∃ σ : Gal(K/F), τ.RealizedBy B σ := by
  obtain ⟨s, hs⟩ := B.exists_realizes τ
  exact ⟨s.liftNormal K, s, hs, fun z => AlgEquiv.liftNormal_commutes s K z⟩

end Stage

section Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- Split coordinates of the extension of a rational Lie vector. -/
def vec (X : RationalLie.Space C.G) : ToralPoint D K × (R → K) :=
  C.expand.symm (GeometricLie.extend K C.G X).val

/-- The split coordinates are those of a tame coordinate map. -/
theorem vec_eq (f : C.Coordinates) (X : RationalLie.Space C.G) :
    vec C X = (B.geometricPoint (f.coords X).1, fun a => ((f.coords X).2 a).val) := by
  rw [vec, ← f.spec X, LinearEquiv.symm_apply_apply]

/-- The split coordinates vanish at zero. -/
theorem vec_zero : vec C 0 = 0 := by
  change C.expand.symm (lieKernelMapLinear C.G (Algebra.ofId F K) 0) = 0
  rw [map_zero, map_zero]

/-- The split coordinates are additive. -/
theorem vec_add (X Y : RationalLie.Space C.G) : vec C (X + Y) = vec C X + vec C Y := by
  change C.expand.symm (lieKernelMapLinear C.G (Algebra.ofId F K) (X + Y)) =
    C.expand.symm (lieKernelMapLinear C.G (Algebra.ofId F K) X) +
      C.expand.symm (lieKernelMapLinear C.G (Algebra.ofId F K) Y)
  rw [map_add, map_add]

/-- The split coordinates are linear over the base field. -/
theorem vec_smul (c : F) (X : RationalLie.Space C.G) :
    vec C (c • X) = algebraMap F K c • vec C X := by
  change C.expand.symm (lieKernelMapLinear C.G (Algebra.ofId F K) (c • X)) =
    algebraMap F K c • C.expand.symm (lieKernelMapLinear C.G (Algebra.ofId F K) X)
  rw [LinearMap.map_smulₛₗ, map_smul]
  rfl

/-- The coefficient action of the Galois group is the change of coefficients. -/
theorem galois_smul_eq (σ : Gal(K/F)) (v : Additive (lieKernel C.G K)) :
    σ • v = lieKernelMapLinear C.G σ.toAlgHom v := rfl

/-- The coordinate of a geometric Lie vector on a root line of the chart. -/
def rootCoord (b : R) : Additive (lieKernel C.G K) →ₗ[K] K :=
  (LinearMap.proj b).comp ((LinearMap.snd K _ _).comp C.expand.symm.toLinearMap)

/-- The root coordinate is a coordinate of the inverse of the chart. -/
theorem rootCoord_apply (b : R) (v : Additive (lieKernel C.G K)) :
    rootCoord C b v = (C.expand.symm v).2 b := rfl

open scoped Classical in
/-- The root vectors of the chart have the standard split coordinates. -/
theorem expand_symm_root (a : R) : C.expand.symm (C.root a) = (0, Pi.single a 1) := by
  rw [LinearEquiv.symm_apply_eq, C.roots, Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, one_smul]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, zero_smul]
  · intro h
    exact (h (Finset.mem_univ a)).elim

open scoped Classical in
/-- The root coordinates of the root vectors. -/
theorem rootCoord_root (a b : R) : rootCoord C b (C.root a) = (Pi.single a (1 : K) : R → K) b := by
  rw [rootCoord_apply, expand_symm_root]

open scoped Classical in
/-- The root coordinates are transported by the multipliers of a realization. -/
theorem rootCoord_smul {t : Transport R k} (hC : C.Realizes t) {τ : TameOperator k}
    {σ : Gal(K/F)} (hσ : τ.RealizedBy B σ) (c : (a : R) → P.graded.piece (t.shift τ a))
    (hc : ∀ a, σ • C.root a = (c a).val.val • C.root (t.index τ a))
    (a : R) (v : Additive (lieKernel C.G K)) :
    rootCoord C (t.index τ a) (σ • v) = σ (rootCoord C a v) * (c a).val.val := by
  obtain ⟨⟨Y, z⟩, rfl⟩ := C.expand.surjective v
  have h2 : C.expand (0, z) = ∑ a', z a' • C.root a' := C.roots z
  have hv : C.expand (Y, z) = C.expand (Y, 0) + ∑ a', z a' • C.root a' := by
    rw [← h2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hv, galois_smul_eq, map_add, map_sum, ← galois_smul_eq, hC.tangent τ σ hσ Y]
  simp only [LinearMap.map_smulₛₗ, ← galois_smul_eq, hc]
  rw [map_add, map_sum]
  simp only [map_smul, rootCoord_root]
  simp only [rootCoord_apply, LinearEquiv.symm_apply_apply, smul_eq_mul, Pi.zero_apply, zero_add]
  rw [Finset.sum_eq_single a]
  · rw [Pi.single_eq_same, mul_one, ← hv, LinearEquiv.symm_apply_apply]
    rfl
  · intro b _ hb
    rw [Pi.single_eq_of_ne (fun h => hb ((t.index τ).injective h).symm), mul_zero, mul_zero]
  · intro h
    exact (h (Finset.mem_univ a)).elim

/-- A tame coordinate in a single-root stage `U⟮π_m⟯` has value in `(1/m)ℤ`. -/
theorem val_mul_eq_int {m : TameIndex (ringChar k)} (w : B.tameField) (q : ℚ)
    (hw : w.val ∈ stage B m) (hq : P.graded.val w = q) : ∃ n : ℤ, q * m.val = n := by
  have h0 : w.val ≠ 0 := by
    intro h
    rw [show w = 0 from Subtype.ext h, AddValuation.map_zero] at hq
    exact WithTop.top_ne_coe hq
  obtain ⟨n, hn⟩ := stage_addValuation B m hw h0
  have h1 := P.val_eq w
  rw [hq, hn, WithTop.map_coe, WithTop.coe_eq_coe] at h1
  refine ⟨n, ?_⟩
  have hm : (m.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.2.1.ne'
  have h2 : ((q * m.val : ℚ) : ℝ) = ((n : ℚ) : ℝ) := by
    push_cast
    rw [h1]
    field_simp
  exact_mod_cast h2

/-- If the coordinates of a basis of the rational Lie algebra on a generating family
of characters and on the root lines lie in one stage, then so do all coordinates of all
rational vectors. -/
theorem coords_mem_stage (f : C.Coordinates) {m : TameIndex (ringChar k)} {n : ℕ}
    (s : Fin n → D.X) (hs : Submodule.span ℤ (Set.range s) = ⊤) {J : Type*}
    (e₀ : Module.Basis J F (RationalLie.Space C.G))
    (hm₁ : ∀ j l, ((f.coords (e₀ j)).1 (s l)).val ∈ stage B m)
    (hm₂ : ∀ j a, ((f.coords (e₀ j)).2 a).val ∈ stage B m) (X : RationalLie.Space C.G) :
    (∀ χ, ((f.coords X).1 χ).val ∈ stage B m) ∧ ∀ a, ((f.coords X).2 a).val ∈ stage B m := by
  have key : ∀ X, (∀ χ, (vec C X).1 χ ∈ stage B m) ∧ ∀ a, (vec C X).2 a ∈ stage B m := by
    intro X
    have hX : X ∈ Submodule.span F (Set.range e₀) := by
      rw [e₀.span_eq]
      trivial
    induction hX using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      rw [vec_eq C f]
      refine ⟨fun χ => ?_, fun a => hm₂ j a⟩
      show (B.geometricPoint (f.coords (e₀ j)).1) χ ∈ stage B m
      have hχ : χ ∈ Submodule.span ℤ (Set.range s) := by
        rw [hs]
        trivial
      induction hχ using Submodule.span_induction with
      | mem χ' hχ' =>
        obtain ⟨l, rfl⟩ := hχ'
        exact hm₁ j l
      | zero =>
        rw [map_zero]
        exact zero_mem _
      | add χ₁ χ₂ _ _ h₁ h₂ =>
        rw [map_add]
        exact add_mem h₁ h₂
      | smul n χ' _ h =>
        rw [map_zsmul]
        exact zsmul_mem h n
    | zero =>
      rw [vec_zero]
      exact ⟨fun _ => zero_mem _, fun _ => zero_mem _⟩
    | add X₁ X₂ _ _ h₁ h₂ =>
      rw [vec_add]
      exact ⟨fun χ => add_mem (h₁.1 χ) (h₂.1 χ), fun a => add_mem (h₁.2 a) (h₂.2 a)⟩
    | smul c X' _ h =>
      rw [vec_smul]
      have hc : algebraMap F K c ∈ stage B m :=
        (stage B m).algebraMap_mem
          (⟨algebraMap F K c, (inertiaFixedField F).algebraMap_mem c⟩ : inertiaFixedField F)
      exact ⟨fun χ => mul_mem hc (h.1 χ), fun a => mul_mem hc (h.2 a)⟩
  have h := key X
  rw [vec_eq C f] at h
  exact h

end Chart

end Denominator

open Denominator

open scoped Classical in
/-- One denominator prime to the residue characteristic clears all shifts of a
realized transport and all finite values of the coordinates of rational vectors. -/
theorem denominatorStatement : DenominatorStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t hC f
  let e₀ := Module.Free.chooseBasis F (RationalLie.Space C.G)
  let b := Lie.kernelBaseChangeBasis C.G (SeparableClosure F) e₀
  have hb : ∀ j, b j = (GeometricLie.extend (SeparableClosure F) C.G (e₀ j)).val := fun j =>
    Lie.kernelBaseChangeBasis_apply C.G (SeparableClosure F) e₀ j
  have : Module.Finite (SeparableClosure F) (Additive (lieKernel C.G (SeparableClosure F))) :=
    Module.Finite.equiv C.expand
  have : Finite (Module.Free.ChooseBasisIndex F (RationalLie.Space C.G)) :=
    Module.Finite.finite_basis b
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := ℤ) (M := D.X)
  let z : (Module.Free.ChooseBasisIndex F (RationalLie.Space C.G) × Fin n) ⊕
      (Module.Free.ChooseBasisIndex F (RationalLie.Space C.G) × R) → SeparableClosure F :=
    Sum.elim (fun p => ((f.coords (e₀ p.1)).1 (s p.2)).val)
      (fun p => ((f.coords (e₀ p.1)).2 p.2).val)
  obtain ⟨m, hm⟩ := exists_common_stage B z (fun w => by cases w <;> exact Subtype.property _)
  have hstage := coords_mem_stage C f s hs e₀ (fun j l => hm (.inl (j, l)))
    (fun j a => hm (.inr (j, a)))
  refine ⟨m.val, m.2.1, m.2.2, ?_, fun X χ q h => val_mul_eq_int _ q ((hstage X).1 χ) h,
    fun X a q h => val_mul_eq_int _ q ((hstage X).2 a) h⟩
  intro τ a
  obtain ⟨σ, hσ⟩ := exists_realizedBy_closure B τ
  choose c hcred hcroot using hC.multiplier τ σ hσ
  have hcv : P.graded.val (c a).val = (t.shift τ a : WithTop ℚ) := by
    apply le_antisymm
    · have hne : P.graded.reduce _ (c a) ≠ 0 := by
        rw [hcred a]
        exact (t.residue τ a).ne_zero
      exact not_lt.mp fun h => hne ((P.graded.ker_reduce _ _).mpr h)
    · exact (P.graded.mem_piece _ _).mp (c a).property
  have hcν : LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (c a).val.val =
      (((t.shift τ a : ℚ) : ℝ) : WithTop ℝ) := by
    have h := P.val_eq (c a).val
    rw [hcv, WithTop.map_coe] at h
    exact h.symm
  have hc0 : (c a).val.val ≠ 0 := by
    intro h
    rw [h, AddValuation.map_zero] at hcν
    exact WithTop.top_ne_coe hcν
  obtain ⟨j, hj⟩ : ∃ j, rootCoord C a (b j) ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : rootCoord C a = 0 := b.ext fun j => by rw [hall j, LinearMap.zero_apply]
    have h1 := LinearMap.congr_fun h0 (C.root a)
    rw [rootCoord_root, Pi.single_eq_same, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  have hvec : ∀ a', rootCoord C a' (b j) = ((f.coords (e₀ j)).2 a').val := fun a' => by
    rw [rootCoord_apply, hb j]
    exact congrArg (fun v => v.2 a') (vec_eq C f (e₀ j))
  have hfix : σ • b j = b j := by
    rw [hb j]
    exact (GeometricLie.extend (SeparableClosure F) C.G (e₀ j)).property σ
  have hrel := rootCoord_smul C hC hσ c hcroot a (b j)
  rw [hfix] at hrel
  have hz₂ : rootCoord C (t.index τ a) (b j) ≠ 0 := by
    rw [hrel]
    exact mul_ne_zero ((map_ne_zero σ).mpr hj) hc0
  obtain ⟨n₁, hn₁⟩ := stage_addValuation B m (by rw [hvec]; exact (hstage (e₀ j)).2 a) hj
  obtain ⟨n₂, hn₂⟩ := stage_addValuation B m (by rw [hvec]; exact (hstage (e₀ j)).2 _) hz₂
  have h := congrArg (LocalField.algebraicExtensionAddValuation F (SeparableClosure F)) hrel
  rw [AddValuation.map_mul,
    LocalField.algebraicExtensionAddValuation_invariant F (SeparableClosure F) σ, hn₁, hn₂, hcν,
    ← WithTop.coe_add, WithTop.coe_eq_coe] at h
  refine ⟨n₂ - n₁, ?_⟩
  have hm : (m.val : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.2.1.ne'
  have h3 : ((t.shift τ a * m.val : ℚ) : ℝ) = (((n₂ - n₁ : ℤ) : ℚ) : ℝ) := by
    have h4 : ((t.shift τ a : ℚ) : ℝ) = n₂ / m.val - n₁ / m.val := by linarith
    push_cast
    rw [h4]
    field_simp
  exact_mod_cast h3

end Langlands.Endoscopy.Weighted.Facet
