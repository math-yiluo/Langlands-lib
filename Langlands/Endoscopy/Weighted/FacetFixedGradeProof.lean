import Langlands.Endoscopy.Weighted.FacetDescent
import Langlands.Endoscopy.Weighted.TameEquivarianceProof
import Langlands.Endoscopy.Weighted.TameOperatorProof

/-! # Leading terms of rational Lie vectors satisfy the descent equations -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Henniart.Laumon IsLocalRing

section Graded

universe u v

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

/-- The rationals with denominator prime to the residue characteristic are
closed under addition. -/
theorem not_dvd_den_add {r s : ℚ} (hr : ¬ ringChar k ∣ r.den) (hs : ¬ ringChar k ∣ s.den) :
    ¬ ringChar k ∣ (r + s).den := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  intro h
  rcases (Nat.Prime.dvd_mul hp).mp (h.trans (Rat.add_den_dvd r s)) with h' | h'
  · exact hr h'
  · exact hs h'

/-- The exponent of a rational power of the uniformizer in terms of a root of
order divisible by its denominator. -/
private theorem rootExponent_cast (r : ℚ) {m : ℕ} (hm : r.den ∣ m) :
    (((((m / r.den : ℕ) : ℤ) * r.num : ℤ)) : ℚ) = m * r := by
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hm hd]
  conv_rhs => rw [← Rat.num_div_den r]
  field_simp

/-- A rational power of the uniformizer written with a single chosen root. -/
theorem TameFrame.power_eq_root_zpow (B : TameFrame A) (r : ℚ) (hr : ¬ ringChar k ∣ r.den)
    (m : TameIndex (ringChar k)) (hm : r.den ∣ m.val) :
    B.power r hr = B.root m ^ (((m.val / r.den : ℕ) : ℤ) * r.num) := by
  unfold TameFrame.power
  rw [← B.compatible (tameDen r hr) m hm, zpow_mul, zpow_natCast]
  rfl

/-- The chosen rational powers of the uniformizer are multiplicative. -/
theorem TameFrame.power_add (B : TameFrame A) {r s : ℚ} (hr : ¬ ringChar k ∣ r.den)
    (hs : ¬ ringChar k ∣ s.den) :
    B.power (r + s) (not_dvd_den_add hr hs) = B.power r hr * B.power s hs := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  let m : TameIndex (ringChar k) := ⟨r.den * s.den, Nat.mul_pos r.den_pos s.den_pos,
    fun h => ((Nat.Prime.dvd_mul hp).mp h).elim hr hs⟩
  have hrm : r.den ∣ m.val := Dvd.intro _ rfl
  have hsm : s.den ∣ m.val := Dvd.intro_left _ rfl
  have hrsm : (r + s).den ∣ m.val := Rat.add_den_dvd r s
  rw [B.power_eq_root_zpow r hr m hrm, B.power_eq_root_zpow s hs m hsm,
    B.power_eq_root_zpow (r + s) _ m hrsm, ← zpow_add₀ (B.tameRoot_ne_zero m)]
  congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_add, rootExponent_cast r hrm, rootExponent_cast s hsm,
    rootExponent_cast (r + s) hrsm]
  ring

/-- Products of filtration pieces lie in the piece of the sum of the depths. -/
theorem GradedField.mul_mem_piece {K k : Type*} [Field K] [Field k] (G : GradedField K k)
    {r s : ℚ} {x y : K} (hx : x ∈ G.piece r) (hy : y ∈ G.piece s) :
    x * y ∈ G.piece (r + s) := by
  rw [G.mem_piece] at hx hy ⊢
  rw [G.val.map_mul, WithTop.coe_add]
  exact add_le_add hx hy

/-- Reductions at equal depths of equal elements agree. -/
theorem GradedField.reduce_congr {K k : Type*} [Field K] [Field k] (G : GradedField K k)
    {r r' : ℚ} (h : r = r') {x x' : K} (hx : x ∈ G.piece r) (hx' : x' ∈ G.piece r')
    (he : x = x') : G.reduce r ⟨x, hx⟩ = G.reduce r' ⟨x', hx'⟩ := by
  subst h
  subst he
  rfl

/-- Every tame operator is realized by an absolute Galois element. -/
theorem TameOperator.exists_realizedBy (B : TameFrame A) (τ : TameOperator k) :
    ∃ g : Gal(SeparableClosure F/F), τ.RealizedBy B g := by
  obtain ⟨hn, hreal, -⟩ := tameOperatorStatement.{u,v} B
  obtain ⟨σ, hσ, -⟩ := hreal τ
  obtain ⟨g, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := B.tameField)
    (SeparableClosure F) σ
  exact ⟨g, _, hσ, fun z => (AlgEquiv.restrictNormalHom_apply B.tameField g z).symm⟩

namespace TameGrading

variable {B : TameFrame A} (P : TameGrading B)

/-- An element at a depth outside the tame value group has strictly larger
valuation. -/
theorem lt_val_of_untame {r : ℚ} (hr : ringChar k ∣ r.den) {x : B.tameField}
    (hx : x ∈ P.graded.piece r) : (r : WithTop ℚ) < P.graded.val x :=
  (P.graded.ker_reduce r ⟨x, hx⟩).mp (P.reduce_of_untame r hr ⟨x, hx⟩)

/-- The graded reduction is multiplicative, at all rational depths. -/
theorem reduce_mul {r s : ℚ} {x y : B.tameField} (hx : x ∈ P.graded.piece r)
    (hy : y ∈ P.graded.piece s) :
    P.graded.reduce (r + s) ⟨x * y, P.graded.mul_mem_piece hx hy⟩ =
      P.graded.reduce r ⟨x, hx⟩ * P.graded.reduce s ⟨y, hy⟩ := by
  by_cases hr : ringChar k ∣ r.den
  · rw [P.reduce_of_untame r hr, zero_mul, P.graded.ker_reduce, P.graded.val.map_mul,
      WithTop.coe_add]
    exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top (P.lt_val_of_untame hr hx)
      ((P.graded.mem_piece _ _).mp hy)
  by_cases hs : ringChar k ∣ s.den
  · rw [P.reduce_of_untame s hs, mul_zero, P.graded.ker_reduce, P.graded.val.map_mul,
      WithTop.coe_add, add_comm (r : WithTop ℚ), add_comm (P.graded.val x)]
    exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top (P.lt_val_of_untame hs hy)
      ((P.graded.mem_piece _ _).mp hx)
  obtain ⟨hx', ex⟩ := P.reduce_eq r hr ⟨x, hx⟩
  obtain ⟨hy', ey⟩ := P.reduce_eq s hs ⟨y, hy⟩
  obtain ⟨hxy, exy⟩ :=
    P.reduce_eq (r + s) (not_dvd_den_add hr hs) ⟨x * y, P.graded.mul_mem_piece hx hy⟩
  apply B.residue.symm.injective
  apply (fixedFieldResidueInclusion F).injective
  rw [← exy, map_mul, map_mul, ← ex, ← ey, ← map_mul]
  congr 1
  apply Subtype.ext
  change (x * y : B.tameField).val / B.power (r + s) (not_dvd_den_add hr hs) =
    (x.val / B.power r hr) * (y.val / B.power s hs)
  rw [B.power_add hr hs, IntermediateField.coe_mul, mul_div_mul_comm]

end TameGrading

end Graded

namespace Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F

attribute [local instance] rootsFinite

namespace Chart

variable (C : Chart R P)

/-- The Galois action on split coordinates. The toral part moves by the
tangent equations and the root part by the line multipliers, which permute
the root coordinates. -/
theorem smul_expand {t : Transport R k} (h : C.Realizes t) {τ : TameOperator k}
    {g : Gal(K/F)} (hg : τ.RealizedBy B g) (c : R → K)
    (hc : ∀ a, g • C.root a = c a • C.root (t.index τ a)) (Y : ToralPoint D K) (z : R → K) :
    g • C.expand (Y, z) = C.expand (changePoint (t.weight τ) (galoisValues g) Y,
      fun b => g (z ((t.index τ).symm b)) * c ((t.index τ).symm b)) := by
  have split (Y : ToralPoint D K) (b : R → K) :
      C.expand (Y, b) = C.expand (Y, 0) + C.expand (0, b) := by
    rw [← map_add]
    simp
  rw [split Y z, split (changePoint (t.weight τ) (galoisValues g) Y)]
  change lieKernelMapLinear C.G g.toAlgHom (C.expand (Y, 0) + C.expand (0, z)) = _
  rw [map_add]
  congr 1
  · exact h.tangent τ g hg Y
  · rw [C.roots, C.roots, map_sum]
    conv_rhs => rw [← Equiv.sum_comp (t.index τ)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Equiv.symm_apply_apply, map_smulₛₗ]
    have hca : lieKernelMapLinear C.G g.toAlgHom (C.root a) = c a • C.root (t.index τ a) :=
      hc a
    change g.toAlgHom.toRingHom (z a) • lieKernelMapLinear C.G g.toAlgHom (C.root a) = _
    rw [hca, smul_smul]
    rfl

end Chart

namespace Chart.Coordinates

variable {C : Chart R P} (f : C.Coordinates) (v : ToralPoint D ℚ) (d : ℚ)

/-- The descent equations for the tame coordinates of a single rational
vector, for an absolute Galois element realizing `τ`. -/
theorem coords_galois {t : Transport R k} (h : C.Realizes t) {τ : TameOperator k}
    {g : Gal(K/F)} {σ : Gal(B.tameField/F)} (hσ : τ.Realizes B σ)
    (hg : ∀ z : B.tameField, g z.val = (σ z).val) (X : RationalLie.Space C.G) :
    (∀ χ, (f.coords X).1 (t.weight τ χ) = σ ((f.coords X).1 χ)) ∧
      ∃ c : (a : R) → P.graded.piece (t.shift τ a),
        (∀ a, P.graded.reduce _ (c a) = (t.residue τ a : AlgebraicClosure k)) ∧
        ∀ a, (f.coords X).2 (t.index τ a) = σ ((f.coords X).2 a) * (c a).val := by
  have hR : τ.RealizedBy B g := ⟨σ, hσ, hg⟩
  choose c hc hc' using h.multiplier τ g hR
  let Y := (f.coords X).1
  let z := (f.coords X).2
  have key : C.expand (B.geometricPoint Y, fun a => (z a).val) =
      C.expand (changePoint (t.weight τ) (galoisValues g) (B.geometricPoint Y),
        fun b => g (z ((t.index τ).symm b)).val * (c ((t.index τ).symm b)).val.val) := by
    rw [← C.smul_expand h hR (fun a => (c a).val.val) hc' (B.geometricPoint Y)
      (fun a => (z a).val)]
    rw [f.spec]
    exact ((GeometricLie.extend K C.G X).property g).symm
  have he := Prod.ext_iff.mp (C.expand.injective key)
  refine ⟨fun χ => ?_, c, hc, fun a => ?_⟩
  · have h1 := LinearMap.congr_fun he.1 (t.weight τ χ)
    apply Subtype.ext
    rw [← hg]
    simpa [changePoint, weylPoint, galoisValues, TameFrame.geometricPoint, Y] using h1
  · have h2 := congrFun he.2 (t.index τ a)
    apply Subtype.ext
    dsimp only at h2
    rw [Equiv.symm_apply_apply] at h2
    rw [IntermediateField.coe_mul, ← hg]
    simpa [z] using h2

variable (t : Transport R k)

/-- Leading terms of the rational lattice satisfy the simultaneous descent
equations, including the vanishing at cuts outside the tame value group. -/
theorem leading_mem_grade (h : C.Realizes t) (hv : t.Position v) (X : f.lattice v d) :
    f.leading v d X ∈ t.grade v d := by
  refine ⟨fun hd => ?_, fun a ha => ?_, fun τ χ => ?_, fun τ a => ?_⟩
  · apply LinearMap.ext
    intro χ
    exact P.reduce_of_untame d hd _
  · exact P.reduce_of_untame _ ha _
  · obtain ⟨g, σ, hσ, hg⟩ := TameOperator.exists_realizedBy B τ
    have hY := (f.coords_galois h hσ hg X.val).1 χ
    change P.graded.reduce d (f.toralPiece v d X (t.weight τ χ)) =
      τ.onGrade d (P.graded.reduce d (f.toralPiece v d X χ))
    have hp : f.toralPiece v d X (t.weight τ χ) = P.onPiece σ d (f.toralPiece v d X χ) :=
      Subtype.ext hY
    rw [hp, P.reduce_onPiece tameEquivariance.{u,r} τ σ hσ]
  · obtain ⟨g, σ, hσ, hg⟩ := TameOperator.exists_realizedBy B τ
    obtain ⟨c, hc, hz⟩ := (f.coords_galois h hσ hg X.val).2
    have hr : rootDepth v d (t.index τ a) = rootDepth v d a + t.shift τ a := by
      unfold rootDepth
      linarith [hv τ a]
    let x := P.onPiece σ (rootDepth v d a) ⟨(f.coords X.val).2 a, X.property.2 a⟩
    change P.graded.reduce (rootDepth v d (t.index τ a))
        ⟨(f.coords X.val).2 (t.index τ a), X.property.2 (t.index τ a)⟩ =
      (t.residue τ a : AlgebraicClosure k) * τ.onGrade (rootDepth v d a)
        (P.graded.reduce (rootDepth v d a) ⟨(f.coords X.val).2 a, X.property.2 a⟩)
    rw [P.graded.reduce_congr hr _ (P.graded.mul_mem_piece x.property (c a).property) (hz a),
      P.reduce_mul x.property (c a).property]
    change P.graded.reduce _ x * P.graded.reduce _ (c a) = _
    rw [hc, P.reduce_onPiece tameEquivariance.{u,r} τ σ hσ, mul_comm]

end Chart.Coordinates

/-- The image of the reduction of the rational lattice lies in the common grade. -/
theorem fixedGrade : FixedGradeStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t h f v d hv
  rintro _ ⟨X, rfl⟩
  exact f.leading_mem_grade v d t h hv X

end Facet

end Langlands.Endoscopy.Weighted
