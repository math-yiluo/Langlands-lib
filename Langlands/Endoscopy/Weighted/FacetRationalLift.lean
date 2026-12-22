import Langlands.Endoscopy.Weighted.FacetDescent
import Langlands.Endoscopy.Weighted.TameOperatorProof
import Langlands.Endoscopy.Weighted.TameEquivarianceProof
import Langlands.Galois.Local.SeparableUnramifiedFrobenius
import Langlands.GroupScheme.Lie.GaloisFixedDescent
import Langlands.Endoscopy.Weighted.TameStage
import Langlands.Endoscopy.Weighted.FacetDenominatorProof

/-! # Rational lifts of simultaneous fixed residues

This module proves `Langlands.Endoscopy.Weighted.Facet.LiftGradeStatement` as the theorem
`Langlands.Endoscopy.Weighted.Facet.LiftGrade.liftGrade`: for a chart realizing a transport
table, every element `z` of the common grade `t.grade v d` at an admissible position `v` is
the leading term at `(v, d)` of a rational Lie vector in the lattice `f.lattice v d`.

The proof first chooses coefficients in the framed tame field whose leading terms are exactly
`z` (`exists_lead`), and shows that an absolute Galois automorphism carries such a geometric
vector to another one with the same leading terms (`good_smul`). An average over the `m`
embeddings of a single-root stage `U(ϖ_m)` over the maximal unramified extension `U`, with
`m` prime to the residue characteristic, gives such a vector fixed by inertia
(`exists_good_inertia`). A Frobenius trace weighted by the Teichmüller lift of a trace-one
element of the residue field gives one fixed by every automorphism (`exists_good_fixed`).
Galois descent of geometric Lie vectors (`GeometricLie.fixedEquiv`) makes it rational.
-/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open LocalGalois.Separable Henniart.Laumon IsLocalRing
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace LiftGrade

section Galois

variable {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Ω" => SeparableClosure F

/-- Natural finite coordinates on geometric Lie vectors. -/
def coord : Additive (lieKernel G Ω) ≃ₗ[Ω]
    (Fin (Module.finrank F (Additive (lieKernel G F))) → Ω) :=
  (Lie.finiteCoordinates G).equiv (CommAlgCat.of F Ω)

theorem coord_smul (σ : Gal(Ω/F)) (W : Additive (lieKernel G Ω)) :
    coord G (σ • W) = fun j => σ (coord G W j) :=
  (Lie.finiteCoordinates G).naturality (CommAlgCat.ofHom σ.toAlgHom) W

theorem smul_eq_smul_of_coord {σ σ' : Gal(Ω/F)} {W : Additive (lieKernel G Ω)}
    (h : ∀ j, σ (coord G W j) = σ' (coord G W j)) : σ • W = σ' • W :=
  (coord G).injective ((coord_smul G σ W).trans ((funext h).trans (coord_smul G σ' W).symm))

theorem smul_eq_self_of_coord {σ : Gal(Ω/F)} {W : Additive (lieKernel G Ω)}
    (h : ∀ j, σ (coord G W j) = coord G W j) : σ • W = W :=
  (coord G).injective ((coord_smul G σ W).trans (funext h))

theorem coord_mem_of_fixed (E : IntermediateField F Ω) {W : Additive (lieKernel G Ω)}
    (h : ∀ σ ∈ E.fixingSubgroup, σ • W = W) (j) : coord G W j ∈ E := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup E]
  refine (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ => ?_
  have hc := congrFun (coord_smul G σ W) j
  rw [h σ hσ] at hc
  exact hc.symm

omit [LocallyOfFiniteType G.X.hom] in
theorem smul_scalar (σ : Gal(Ω/F)) (c : Ω) (W : Additive (lieKernel G Ω)) :
    σ • (c • W) = σ c • σ • W :=
  (lieKernelMapLinear G σ.toAlgHom).map_smulₛₗ c W

omit [LocallyOfFiniteType G.X.hom] in
theorem smul_add' (σ : Gal(Ω/F)) (W W' : Additive (lieKernel G Ω)) :
    σ • (W + W') = σ • W + σ • W' :=
  map_add (lieKernelMapLinear G σ.toAlgHom) W W'

omit [LocallyOfFiniteType G.X.hom] in
theorem smul_sum' {α : Type*} (s : Finset α) (σ : Gal(Ω/F))
    (W : α → Additive (lieKernel G Ω)) : σ • ∑ i ∈ s, W i = ∑ i ∈ s, σ • W i :=
  map_sum (lieKernelMapLinear G σ.toAlgHom) W s

end Galois

section Graded

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}

theorem tame_zero : ¬ ringChar k ∣ (0 : ℚ).den := by
  rw [Rat.den_zero]
  intro h
  exact (CharP.char_is_prime k (ringChar k)).one_lt.ne' (Nat.dvd_one.mp h)

theorem power_zero (h : ¬ ringChar k ∣ (0 : ℚ).den) : B.power 0 h = 1 := by
  simp [TameFrame.power]

theorem power_add {r s : ℚ} (hr : ¬ ringChar k ∣ r.den) (hs : ¬ ringChar k ∣ s.den)
    (hrs : ¬ ringChar k ∣ (r + s).den) :
    B.power (r + s) hrs = B.power r hr * B.power s hs := by
  have hp : (ringChar k).Prime := CharP.char_is_prime k (ringChar k)
  let e : TameIndex (ringChar k) := ⟨r.den * s.den, Nat.mul_pos r.den_pos s.den_pos,
    fun h => (hp.dvd_mul.mp h).elim hr hs⟩
  have hre : (tameDen r hr).val ∣ e.val := Dvd.intro _ rfl
  have hse : (tameDen s hs).val ∣ e.val := Dvd.intro_left _ rfl
  have hrse : (tameDen (r + s) hrs).val ∣ e.val := Rat.add_den_dvd r s
  have h0 : B.root e ≠ 0 := B.tameRoot_ne_zero e
  unfold TameFrame.power
  rw [← B.compatible _ _ hre, ← B.compatible _ _ hse, ← B.compatible _ _ hrse,
    ← zpow_natCast, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul,
    ← zpow_add₀ h0]
  congr 1
  have h1 : ((e.val / (r + s).den : ℕ) : ℚ) * ((r + s).den : ℚ) = (r.den : ℚ) * s.den := by
    exact_mod_cast Nat.div_mul_cancel hrse
  have h2 : e.val / r.den = s.den := Nat.mul_div_cancel_left _ r.den_pos
  have h3 : e.val / s.den = r.den := Nat.mul_div_cancel _ s.den_pos
  change ((e.val / (r + s).den : ℕ) : ℤ) * (r + s).num =
    ((e.val / r.den : ℕ) : ℤ) * r.num + ((e.val / s.den : ℕ) : ℤ) * s.num
  rw [h2, h3]
  apply Int.cast_injective (α := ℚ)
  push_cast
  have key : ((e.val / (r + s).den : ℕ) : ℚ) * ((r + s).num : ℚ) =
      (s.den : ℚ) * r.num + (r.den : ℚ) * s.num := by
    rw [← Rat.mul_den_eq_num (r + s), ← Rat.mul_den_eq_num r, ← Rat.mul_den_eq_num s]
    calc ((e.val / (r + s).den : ℕ) : ℚ) * ((r + s) * (r + s).den)
        = (((e.val / (r + s).den : ℕ) : ℚ) * ((r + s).den : ℚ)) * (r + s) := by ring
      _ = (r.den : ℚ) * s.den * (r + s) := by rw [h1]
      _ = _ := by ring
  exact key

variable (P : TameGrading B)

theorem one_mem_piece : (1 : B.tameField) ∈ P.graded.piece 0 := by
  rw [P.graded.mem_piece, AddValuation.map_one]
  exact le_of_eq WithTop.coe_zero

theorem mul_mem_piece {r s t : ℚ} (h : r + s = t) {x y : B.tameField}
    (hx : x ∈ P.graded.piece r) (hy : y ∈ P.graded.piece s) : x * y ∈ P.graded.piece t := by
  rw [P.graded.mem_piece] at hx hy ⊢
  rw [AddValuation.map_mul, ← h, WithTop.coe_add]
  exact add_le_add hx hy

theorem reduce_mul {r s t : ℚ} (h : r + s = t) (x : P.graded.piece r) (y : P.graded.piece s) :
    P.graded.reduce t ⟨x.val * y.val, mul_mem_piece P h x.property y.property⟩ =
      P.graded.reduce r x * P.graded.reduce s y := by
  subst h
  have hx := (P.graded.mem_piece r x.val).mp x.property
  have hy := (P.graded.mem_piece s y.val).mp y.property
  by_cases hxs : (r : WithTop ℚ) < P.graded.val x.val
  · rw [(P.graded.ker_reduce r x).mpr hxs, zero_mul, P.graded.ker_reduce]
    change ((r + s : ℚ) : WithTop ℚ) < P.graded.val (x.val * y.val)
    rw [AddValuation.map_mul, WithTop.coe_add]
    exact WithTop.add_lt_add_of_lt_of_le WithTop.coe_ne_top hxs hy
  by_cases hys : (s : WithTop ℚ) < P.graded.val y.val
  · rw [(P.graded.ker_reduce s y).mpr hys, mul_zero, P.graded.ker_reduce]
    change ((r + s : ℚ) : WithTop ℚ) < P.graded.val (x.val * y.val)
    rw [AddValuation.map_mul, WithTop.coe_add]
    exact WithTop.add_lt_add_of_le_of_lt WithTop.coe_ne_top hx hys
  have hxe : P.graded.val x.val = r := le_antisymm (not_lt.mp hxs) hx
  have hye : P.graded.val y.val = s := le_antisymm (not_lt.mp hys) hy
  have hk : ringChar (AlgebraicClosure k) = ringChar k :=
    (Algebra.ringChar_eq k (AlgebraicClosure k)).symm
  have hr : ¬ ringChar k ∣ r.den := hk ▸ P.graded.tame r x.val hxe
  have hs : ¬ ringChar k ∣ s.den := hk ▸ P.graded.tame s y.val hye
  have hrs : ¬ ringChar k ∣ (r + s).den := hk ▸ P.graded.tame (r + s) (x.val * y.val)
    (by rw [AddValuation.map_mul, hxe, hye, WithTop.coe_add])
  obtain ⟨hx1, ex⟩ := P.reduce_eq r hr x
  obtain ⟨hy1, ey⟩ := P.reduce_eq s hs y
  obtain ⟨hxy1, exy⟩ :=
    P.reduce_eq (r + s) hrs ⟨x.val * y.val, mul_mem_piece P rfl x.property y.property⟩
  apply B.residue.symm.injective
  apply (fixedFieldResidueInclusion F).injective
  rw [← exy, map_mul, map_mul, ← ex, ← ey, ← map_mul]
  congr 1
  apply Subtype.ext
  change (x.val * y.val : B.tameField).val / B.power (r + s) hrs =
    x.val.val / B.power r hr * (y.val.val / B.power s hs)
  rw [power_add hr hs hrs, MulMemClass.coe_mul, mul_div_mul_comm]

theorem reduce_one : P.graded.reduce 0 ⟨1, one_mem_piece P⟩ = 1 := by
  obtain ⟨h1, e1⟩ := P.reduce_eq 0 tame_zero ⟨1, one_mem_piece P⟩
  apply B.residue.symm.injective
  apply (fixedFieldResidueInclusion F).injective
  rw [← e1, map_one, map_one]
  convert map_one (residue (sepClosureIntegers F))
  apply Subtype.ext
  simp [power_zero]

end Graded

section Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

attribute [local instance] rootsFinite

local instance tameNormal : Normal F B.tameField := B.normal_tameField

/-- The geometric Lie vector with given tame toral and root coefficients. -/
def tameExpand (C : Chart R P) (p : ToralPoint D B.tameField × (R → B.tameField)) :
    Additive (lieKernel C.G Ω) :=
  C.expand (B.geometricPoint p.1, fun a => (p.2 a : Ω))

theorem tameExpand_add (C : Chart R P) (p q : ToralPoint D B.tameField × (R → B.tameField)) :
    tameExpand C (p + q) = tameExpand C p + tameExpand C q := by
  unfold tameExpand
  rw [← map_add]
  congr 1

theorem tameExpand_smul (C : Chart R P) (c : B.tameField)
    (p : ToralPoint D B.tameField × (R → B.tameField)) :
    tameExpand C (c • p) = (c : Ω) • tameExpand C p := by
  unfold tameExpand
  rw [← map_smul]
  congr 1

theorem tameExpand_eq_sum (C : Chart R P) (p : ToralPoint D B.tameField × (R → B.tameField)) :
    tameExpand C p = C.expand (B.geometricPoint p.1, 0) + ∑ a, (p.2 a : Ω) • C.root a := by
  unfold tameExpand
  rw [show ((B.geometricPoint p.1, fun a => (p.2 a : Ω)) : ToralPoint D Ω × (R → Ω)) =
    (B.geometricPoint p.1, 0) + (0, fun a => (p.2 a : Ω)) by simp, map_add, C.roots]
  rfl

theorem tameExpand_injective (C : Chart R P) : Function.Injective (tameExpand C) := by
  intro p q h
  have h' := Prod.ext_iff.mp (C.expand.injective h)
  refine Prod.ext ?_ ?_
  · refine LinearMap.ext fun χ => Subtype.val_injective ?_
    exact LinearMap.congr_fun h'.1 χ
  · funext a
    exact Subtype.val_injective (congrFun h'.2 a)

theorem tameExpand_zero (C : Chart R P) : tameExpand C 0 = 0 := by
  have h := tameExpand_add C 0 0
  rw [add_zero] at h
  simpa using h

/-- The coefficients `p` lie in the lattice at `(v, d)`, with leading terms `z`. -/
def Lead (P : TameGrading B) (v : ToralPoint D ℚ) (d : ℚ)
    (p : ToralPoint D B.tameField × (R → B.tameField)) (z : Residues R k) : Prop :=
  (∀ χ, ∃ h : p.1 χ ∈ P.graded.piece d, P.graded.reduce d ⟨_, h⟩ = z.1 χ) ∧
  ∀ a, ∃ h : p.2 a ∈ P.graded.piece (rootDepth v d a), P.graded.reduce _ ⟨_, h⟩ = z.2 a

theorem piece_congr {r s : ℚ} (hrs : r = s) {x y : B.tameField} (hxy : x = y)
    {w w' : AlgebraicClosure k} (hw : w = w')
    (h : ∃ h : x ∈ P.graded.piece r, P.graded.reduce r ⟨x, h⟩ = w) :
    ∃ h : y ∈ P.graded.piece s, P.graded.reduce s ⟨y, h⟩ = w' := by
  subst hrs hxy hw
  exact h

theorem lead_zero (v : ToralPoint D ℚ) (d : ℚ) :
    Lead P v d (0 : ToralPoint D B.tameField × (R → B.tameField)) (0 : Residues R k) :=
  ⟨fun _ => ⟨(P.graded.piece d).zero_mem, map_zero (P.graded.reduce d)⟩,
    fun _ => ⟨(P.graded.piece _).zero_mem, map_zero (P.graded.reduce _)⟩⟩

theorem lead_add {v : ToralPoint D ℚ} {d : ℚ} {p q : ToralPoint D B.tameField × (R → B.tameField)}
    {z w : Residues R k} (hp : Lead P v d p z) (hq : Lead P v d q w) :
    Lead P v d (p + q) (z + w) := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · obtain ⟨h1, e1⟩ := hp.1 χ
    obtain ⟨h2, e2⟩ := hq.1 χ
    refine ⟨(P.graded.piece d).add_mem h1 h2, ?_⟩
    rw [show (⟨(p + q).1 χ, (P.graded.piece d).add_mem h1 h2⟩ : P.graded.piece d) =
      ⟨p.1 χ, h1⟩ + ⟨q.1 χ, h2⟩ from rfl, map_add, e1, e2]
    rfl
  · obtain ⟨h1, e1⟩ := hp.2 a
    obtain ⟨h2, e2⟩ := hq.2 a
    refine ⟨(P.graded.piece _).add_mem h1 h2, ?_⟩
    rw [show (⟨(p + q).2 a, (P.graded.piece _).add_mem h1 h2⟩ :
        P.graded.piece (rootDepth v d a)) = ⟨p.2 a, h1⟩ + ⟨q.2 a, h2⟩ from rfl, map_add, e1, e2]
    rfl

theorem lead_sum {J : Type*} (s : Finset J) {v : ToralPoint D ℚ} {d : ℚ}
    {p : J → ToralPoint D B.tameField × (R → B.tameField)} {z : J → Residues R k}
    (h : ∀ i ∈ s, Lead P v d (p i) (z i)) : Lead P v d (∑ i ∈ s, p i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lead_zero v d
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact lead_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem lead_smul {v : ToralPoint D ℚ} {d : ℚ} {p : ToralPoint D B.tameField × (R → B.tameField)}
    {z : Residues R k} (c : P.graded.piece 0) (hp : Lead P v d p z) :
    Lead P v d (c.val • p) (P.graded.reduce 0 c • z) := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · obtain ⟨h1, e1⟩ := hp.1 χ
    refine ⟨mul_mem_piece P (zero_add d) c.property h1, ?_⟩
    have := reduce_mul P (zero_add d) c ⟨p.1 χ, h1⟩
    rw [e1] at this
    exact this
  · obtain ⟨h1, e1⟩ := hp.2 a
    refine ⟨mul_mem_piece P (zero_add _) c.property h1, ?_⟩
    have := reduce_mul P (zero_add _) c ⟨p.2 a, h1⟩
    rw [e1] at this
    exact this

theorem leading_of_lead {C : Chart R P} (f : C.Coordinates) {v : ToralPoint D ℚ} {d : ℚ}
    {X : RationalLie.Space C.G} {z : Residues R k} (h : Lead P v d (f.coords X) z) :
    ∃ hX : X ∈ f.lattice v d, f.leading v d ⟨X, hX⟩ = z := by
  refine ⟨⟨fun χ => (h.1 χ).1, fun a => (h.2 a).1⟩, Prod.ext ?_ ?_⟩
  · ext χ
    exact (h.1 χ).2
  · funext a
    exact (h.2 a).2

/-- A geometric Lie vector with tame coefficients in the lattice and leading terms `z`. -/
def Good (C : Chart R P) (v : ToralPoint D ℚ) (d : ℚ) (W : Additive (lieKernel C.G Ω))
    (z : Residues R k) : Prop :=
  ∃ p, tameExpand C p = W ∧ Lead P v d p z

theorem good_add {C : Chart R P} {v : ToralPoint D ℚ} {d : ℚ} {W W' : Additive (lieKernel C.G Ω)}
    {z z' : Residues R k} (h : Good C v d W z) (h' : Good C v d W' z') :
    Good C v d (W + W') (z + z') := by
  obtain ⟨p, rfl, hp⟩ := h
  obtain ⟨p', rfl, hp'⟩ := h'
  exact ⟨p + p', tameExpand_add C p p', lead_add hp hp'⟩

theorem good_sum {C : Chart R P} {J : Type*} (s : Finset J) {v : ToralPoint D ℚ} {d : ℚ}
    {W : J → Additive (lieKernel C.G Ω)} {z : J → Residues R k}
    (h : ∀ i ∈ s, Good C v d (W i) (z i)) : Good C v d (∑ i ∈ s, W i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, ?_, by simpa using lead_zero v d⟩
    rw [Finset.sum_empty]
    exact tameExpand_zero C
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact good_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem good_smul_scalar {C : Chart R P} {v : ToralPoint D ℚ} {d : ℚ}
    {W : Additive (lieKernel C.G Ω)} {z : Residues R k} (c : P.graded.piece 0)
    (h : Good C v d W z) : Good C v d ((c.val.val : Ω) • W) (P.graded.reduce 0 c • z) := by
  obtain ⟨p, rfl, hp⟩ := h
  exact ⟨c.val • p, tameExpand_smul C c.val p, lead_smul c hp⟩

/-- Every absolute automorphism restricts to a framed automorphism of the tame field,
realized by a tame operator whose residue part is the residue action. -/
theorem exists_realizedBy (B : TameFrame A) (g : Gal(Ω/F)) :
    ∃ (τ : TameOperator k) (σ : Gal(B.tameField/F)), τ.Realizes B σ ∧
      (∀ x : B.tameField, g x.val = (σ x).val) ∧ τ.gamma = B.residueAut g := by
  have hσ : ∀ x : B.tameField, g x.val = (g.restrictNormal B.tameField x).val :=
    fun x => (AlgEquiv.restrictNormal_commutes g B.tameField x).symm
  obtain ⟨τ, hτ, -⟩ := B.existsUnique_operator (g.restrictNormal B.tameField)
  exact ⟨τ, _, hτ, hσ, ((B.realizes_iff τ _ g fun x => (hσ x).symm).mp hτ).1.symm⟩

/-- Galois transformation of tame coefficients: an absolute automorphism carries a vector
with leading terms in the common grade to one with the same leading terms. -/
theorem good_smul {C : Chart R P} {t : Transport R k} (hC : C.Realizes t) {v : ToralPoint D ℚ}
    (hv : t.Position v) {d : ℚ} {z : Residues R k} (hz : z ∈ t.grade v d) (g : Gal(Ω/F))
    {W : Additive (lieKernel C.G Ω)} (hW : Good C v d W z) : Good C v d (g • W) z := by
  obtain ⟨-, -, hz3, hz4⟩ := hz
  obtain ⟨τ, σ, hτ, hσ, -⟩ := exists_realizedBy B g
  have hg : τ.RealizedBy B g := ⟨σ, hτ, hσ⟩
  choose c hc1 hc2 using hC.multiplier τ g hg
  obtain ⟨p, rfl, hp⟩ := hW
  refine ⟨(((σ : B.tameField ≃ₐ[F] B.tameField).toLinearMap.restrictScalars ℤ).comp
      (p.1.comp (t.weight τ).symm.toLinearMap),
    fun b => (c ((t.index τ).symm b)).val * σ (p.2 ((t.index τ).symm b))), ?_, ?_⟩
  · symm
    rw [tameExpand_eq_sum, tameExpand_eq_sum, smul_add' C.G, hC.tangent τ g hg, smul_sum' C.G]
    congr 1
    · congr 1
      refine Prod.ext ?_ rfl
      refine LinearMap.ext fun χ => ?_
      change g (p.1 ((t.weight τ).symm χ) : Ω) =
        ((σ (p.1 ((t.weight τ).symm χ)) : B.tameField) : Ω)
      exact hσ _
    · conv_rhs => rw [← (t.index τ).sum_comp]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_scalar C.G, hc2 a, smul_smul, hσ]
      congr 1
      dsimp only
      rw [Equiv.symm_apply_apply, MulMemClass.coe_mul, mul_comm]
  · refine ⟨fun χ => ?_, fun b => ?_⟩
    · obtain ⟨h1, e1⟩ := hp.1 ((t.weight τ).symm χ)
      refine ⟨(P.onPiece σ d ⟨_, h1⟩).property, ?_⟩
      have := P.reduce_onPiece tameEquivariance τ σ hτ d ⟨_, h1⟩
      rw [e1, ← hz3, LinearEquiv.apply_symm_apply] at this
      exact this
    · obtain ⟨a, rfl⟩ := (t.index τ).surjective b
      obtain ⟨h1, e1⟩ := hp.2 a
      have hr : t.shift τ a + rootDepth v d a = rootDepth v d (t.index τ a) := by
        unfold rootDepth
        linarith [hv τ a]
      refine piece_congr (P := P) hr (x := (c a).val * σ (p.2 a))
        (by dsimp only; rw [Equiv.symm_apply_apply]) (hz4 τ a).symm
        ⟨mul_mem_piece P rfl (c a).property (P.onPiece σ _ ⟨_, h1⟩).property, ?_⟩
      have := reduce_mul P rfl (c a) (P.onPiece σ _ ⟨_, h1⟩)
      rw [hc1 a, P.reduce_onPiece tameEquivariance τ σ hτ _ _, e1] at this
      exact this

/-- An automorphism fixing the tame field fixes every vector with tame coefficients. -/
theorem smul_tameExpand_of_fix {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    (g : Gal(Ω/F)) (hg : ∀ x : B.tameField, g x.val = x.val)
    (p : ToralPoint D B.tameField × (R → B.tameField)) :
    g • tameExpand C p = tameExpand C p := by
  obtain ⟨τ, σ, hτ, hσ, -⟩ := exists_realizedBy B g
  have h1 : τ.RealizedBy B 1 := ⟨σ, hτ, fun x => by
    rw [AlgEquiv.one_apply]
    exact (hg x).symm.trans (hσ x)⟩
  have hg' : τ.RealizedBy B g := ⟨σ, hτ, hσ⟩
  have e1 := hC.tangent τ 1 h1 (B.geometricPoint p.1)
  rw [one_smul] at e1
  rw [tameExpand_eq_sum, smul_add' C.G, hC.tangent τ g hg', smul_sum' C.G]
  congr 1
  · rw [e1]
    congr 1
    refine Prod.ext ?_ rfl
    refine LinearMap.ext fun χ => ?_
    change g (p.1 ((t.weight τ).symm χ) : Ω) = (p.1 ((t.weight τ).symm χ) : Ω)
    exact hg _
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_scalar C.G, hC.tame g hg a, hg]

/-- Galois action on the Teichmüller section at depth zero. -/
theorem sectionAt_zero_apply (g : Gal(Ω/F)) (y : AlgebraicClosure k) :
    g (P.sectionAt 0 tame_zero y).val.val =
      (P.sectionAt 0 tame_zero (B.residueAut g y)).val.val := by
  obtain ⟨τ, σ, hτ, hσ, hγ⟩ := exists_realizedBy B g
  rw [hσ, tameEquivariance P τ σ hτ 0 tame_zero y, τ.onGrade_apply 0 tame_zero, hγ, Rat.num_zero,
    zpow_zero, one_mul]

theorem sectionAt_zero_mem (y : AlgebraicClosure k) :
    (P.sectionAt 0 tame_zero y).val.val ∈ inertiaFixedField F := by
  rw [P.sectionAt_val, power_zero, one_mul]
  exact ((P.teich y : inertiaFixedField F)).property

/-- Every element of the grade has tame coefficients with exactly these leading terms. -/
theorem exists_lead (v : ToralPoint D ℚ) (d : ℚ) {t : Transport R k} {z : Residues R k}
    (hz : z ∈ t.grade v d) :
    ∃ p : ToralPoint D B.tameField × (R → B.tameField), Lead P v d p z := by
  obtain ⟨hz1, hz2, -, -⟩ := hz
  have h1 : ∃ q : ToralPoint D B.tameField,
      ∀ χ, ∃ h : q χ ∈ P.graded.piece d, P.graded.reduce d ⟨_, h⟩ = z.1 χ := by
    by_cases hd : ringChar k ∣ d.den
    · refine ⟨0, fun χ => ⟨(P.graded.piece d).zero_mem, ?_⟩⟩
      rw [hz1 hd]
      exact map_zero (P.graded.reduce d)
    · obtain ⟨L, hL⟩ := Module.projective_lifting_property (P.graded.reduce d).toIntLinearMap z.1
        (P.reduce_surjective d hd)
      exact ⟨(P.graded.piece d).subtype.toIntLinearMap.comp L,
        fun χ => ⟨(L χ).property, LinearMap.congr_fun hL χ⟩⟩
  obtain ⟨q, hq⟩ := h1
  refine ⟨(q, fun a => if h : ringChar k ∣ (rootDepth v d a).den then 0
    else (P.sectionAt _ h (z.2 a)).val), hq, fun a => ?_⟩
  by_cases h : ringChar k ∣ (rootDepth v d a).den
  · exact piece_congr rfl (x := (0 : B.tameField)) (by simp [h]) (hz2 a h).symm
      ⟨(P.graded.piece _).zero_mem, map_zero (P.graded.reduce _)⟩
  · exact piece_congr rfl (x := (P.sectionAt _ h (z.2 a)).val) (by simp [h]) rfl
      ⟨(P.sectionAt _ h (z.2 a)).property, P.reduce_sectionAt _ h _⟩

end Chart

section Stage

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F} (B : TameFrame A)

local notation "Ω" => SeparableClosure F

/-- The single-root stage `U(ϖ_m)` has exactly `m` embeddings over `U`. -/
theorem card_stage_emb (m : TameIndex (ringChar k)) :
    Nat.card (Denominator.stage B m →ₐ[inertiaFixedField F] Ω) = m.val := by
  have hint : IsIntegral (inertiaFixedField F) (B.root m) :=
    ⟨_, Polynomial.monic_X_pow_sub_C _ m.prop.1.ne', B.aeval_root m⟩
  have hsep : IsSeparable (inertiaFixedField F) (B.root m) := by
    rw [IsSeparable, B.minpoly_root m]
    refine Polynomial.separable_X_pow_sub_C _ ?_ ?_
    · intro h
      apply (A.isUnit_natCast m.prop.2).ne_zero
      apply Subtype.ext
      simpa using h
    · exact (map_ne_zero _).mpr A.baseUniformizer_ne_zero
  rw [IntermediateField.card_algHom_adjoin_integral _ hint hsep
    (IsSepClosed.splits_codomain _ hsep), B.minpoly_root m, Polynomial.natDegree_X_pow_sub_C]

omit [Finite k] in
/-- Every embedding over `U` extends to an absolute automorphism fixing `U`. -/
theorem exists_extend (E : IntermediateField (inertiaFixedField F) Ω)
    (ψ : E →ₐ[inertiaFixedField F] Ω) :
    ∃ g : Gal(Ω/F), (∀ x ∈ inertiaFixedField F, g x = x) ∧ ∀ x : E, g x = ψ x := by
  have : Normal (inertiaFixedField F) Ω := Normal.tower_top_of_normal F (inertiaFixedField F) Ω
  let ψ' : Ω →ₐ[inertiaFixedField F] Ω := ψ.liftNormal Ω
  have hb : Function.Bijective (ψ'.restrictScalars F) := Algebra.IsAlgebraic.algHom_bijective _
  refine ⟨AlgEquiv.ofBijective (ψ'.restrictScalars F) hb, fun x hx => ?_, fun x => ?_⟩
  · exact ψ'.commutes ⟨x, hx⟩
  · rw [AlgEquiv.ofBijective_apply, AlgHom.restrictScalars_apply]
    show ψ.liftNormal Ω x = ψ x
    have e := AlgHom.liftNormal_commutes ψ Ω x
    rw [Algebra.algebraMap_self, RingHom.id_apply, IntermediateField.algebraMap_apply] at e
    exact e

omit [Finite k] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Some positive power of an automorphism fixes finitely many given elements. -/
theorem exists_pow_fix (g : Gal(Ω/F)) {n : ℕ} (c : Fin n → Ω) :
    ∃ f : ℕ, 0 < f ∧ ∀ j, (g ^ f) (c j) = c j := by
  let E := IntermediateField.adjoin F (Set.range c)
  have : FiniteDimensional F E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨a, b, hab, he⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun i : ℕ => (g ^ i).toAlgHom.comp E.val)
  have key : ∀ {a b : ℕ}, a < b → (∀ x : E, (g ^ a) x = (g ^ b) x) →
      ∃ f : ℕ, 0 < f ∧ ∀ j, (g ^ f) (c j) = c j := by
    intro a b hlt hx
    refine ⟨b - a, by omega, fun j => ?_⟩
    have := hx ⟨c j, IntermediateField.subset_adjoin F _ ⟨j, rfl⟩⟩
    rw [show b = a + (b - a) by omega, pow_add, AlgEquiv.mul_apply] at this
    exact ((g ^ a).injective this).symm
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact key h fun x => AlgHom.congr_fun he x
  · exact key h fun x => (AlgHom.congr_fun he x).symm

omit [Finite k] in
/-- Absolute automorphisms preserve the maximal unramified extension. -/
theorem apply_mem_inertiaFixedField (g : Gal(Ω/F)) {x : Ω} (hx : x ∈ inertiaFixedField F) :
    g x ∈ inertiaFixedField F := by
  have e := AlgEquiv.restrictNormal_commutes g (inertiaFixedField F) ⟨x, hx⟩
  rw [IntermediateField.algebraMap_apply, IntermediateField.algebraMap_apply] at e
  rw [← e]
  exact SetLike.coe_mem _

end Stage

/-- A trace-one element for an additive `q`-power map over `f` steps. -/
theorem exists_trace_one {K : Type*} [Field K] [IsAlgClosed K] (s : K →+* K) {q : ℕ}
    (hq : 2 ≤ q) (hs : ∀ y, s y = y ^ q) {f : ℕ} (hf : 0 < f) :
    ∃ θ : K, ∑ i ∈ Finset.range f, θ ^ (q ^ i) = 1 ∧ θ ^ (q ^ f) = θ := by
  obtain ⟨Q, hQ⟩ : ∃ Q : Polynomial K,
      Q = ∑ i ∈ Finset.range f, Polynomial.X ^ (q ^ i) - 1 := ⟨_, rfl⟩
  have hinj : Function.Injective (fun i : ℕ => q ^ i) := Nat.pow_right_injective hq
  have hq0 : q ^ (f - 1) ≠ 0 := (pow_pos (by omega : 0 < q) _).ne'
  have hcoeff : Q.coeff (q ^ (f - 1)) = 1 := by
    rw [hQ, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_one,
      ite_eq_right hq0, sub_zero, Finset.sum_eq_single (f - 1)]
    · rw [Polynomial.coeff_X_pow, ite_eq_left rfl]
    · intro b _ hb
      rw [Polynomial.coeff_X_pow, ite_eq_right fun h => hb (hinj h).symm]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hdeg : Q.degree ≠ 0 := by
    intro h
    rw [Polynomial.eq_C_of_degree_eq_zero h, Polynomial.coeff_C, ite_eq_right hq0] at hcoeff
    exact zero_ne_one hcoeff
  obtain ⟨θ, hθ⟩ := IsAlgClosed.exists_root Q hdeg
  have hsum : ∑ i ∈ Finset.range f, θ ^ (q ^ i) = 1 := by
    have := hθ
    rw [Polynomial.IsRoot.def, hQ, Polynomial.eval_sub, Polynomial.eval_finsetSum,
      Polynomial.eval_one] at this
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at this
    exact sub_eq_zero.mp this
  refine ⟨θ, hsum, ?_⟩
  have hshift : ∑ i ∈ Finset.range f, θ ^ (q ^ (i + 1)) = 1 := by
    have := congrArg s hsum
    rw [map_sum, map_one] at this
    simpa only [hs, ← pow_mul, pow_succ] using this
  have h1 := Finset.sum_range_succ (fun i => θ ^ (q ^ i)) f
  have h2 := Finset.sum_range_succ' (fun i => θ ^ (q ^ i)) f
  rw [hsum] at h1
  rw [hshift, pow_zero, pow_one] at h2
  exact add_left_cancel (h1.symm.trans h2)

section Average

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "Ω" => SeparableClosure F

attribute [local instance] rootsFinite

/-- Averaging over the embeddings of one single-root stage: a lift fixed by inertia. -/
theorem exists_good_inertia {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} (hv : t.Position v) {d : ℚ} {z : Residues R k}
    (hz : z ∈ t.grade v d) :
    ∃ W, Good C v d W z ∧ ∀ h : Gal(Ω/F), (∀ x ∈ inertiaFixedField F, h x = x) → h • W = W := by
  obtain ⟨p, hp⟩ := exists_lead (P := P) v d hz
  have hW₀ : Good C v d (tameExpand C p) z := ⟨p, rfl, hp⟩
  have hcoord : ∀ j, coord C.G (tameExpand C p) j ∈ B.tameField :=
    coord_mem_of_fixed C.G B.tameField fun g hg =>
      smul_tameExpand_of_fix hC g (fun x => (mem_fixingSubgroup_iff _).mp hg x.val x.property) p
  obtain ⟨m, hm⟩ := Denominator.exists_common_stage B (coord C.G (tameExpand C p)) hcoord
  choose gψ hgU hgψ using fun ψ : Denominator.stage B m →ₐ[inertiaFixedField F] Ω =>
    exists_extend (Denominator.stage B m) ψ
  have hcard := card_stage_emb B m
  have : Finite (Denominator.stage B m →ₐ[inertiaFixedField F] Ω) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact m.prop.1.ne')
  let : Fintype (Denominator.stage B m →ₐ[inertiaFixedField F] Ω) := Fintype.ofFinite _
  have hS := good_sum Finset.univ fun ψ _ => good_smul hC hv hz (gψ ψ) hW₀
  have hmk : (m.val : AlgebraicClosure k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
    exact (map_ne_zero _).mpr fun h => m.prop.2 ((ringChar.spec k m.val).mp h)
  let c := P.sectionAt 0 tame_zero ((m.val : AlgebraicClosure k)⁻¹)
  refine ⟨(c.val.val : Ω) • ∑ ψ, gψ ψ • tameExpand C p, ?_, ?_⟩
  · have := good_smul_scalar c hS
    rw [P.reduce_sectionAt, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard,
      ← Nat.cast_smul_eq_nsmul (AlgebraicClosure k), smul_smul, inv_mul_cancel₀ hmk,
      one_smul] at this
    exact this
  · intro h hh
    rw [smul_scalar C.G, hh _ (sectionAt_zero_mem _), smul_sum' C.G]
    congr 1
    let hU : Ω →ₐ[inertiaFixedField F] Ω :=
      { toRingHom := (h : Ω →+* Ω), commutes' := fun x => hh x x.property }
    have hinj : Function.Injective
        (fun ψ : Denominator.stage B m →ₐ[inertiaFixedField F] Ω => hU.comp ψ) :=
      fun ψ ψ' e => AlgHom.ext fun x => h.injective (AlgHom.congr_fun e x)
    conv_rhs => rw [← (Equiv.ofBijective _ hinj.bijective_of_finite).sum_comp]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [smul_smul]
    refine smul_eq_smul_of_coord C.G fun j => ?_
    exact (congrArg h (hgψ ψ ⟨_, hm j⟩)).trans (hgψ (hU.comp ψ) ⟨_, hm j⟩).symm

open ValuativeRel in
/-- Frobenius trace with a Teichmüller weight: a lift fixed by every absolute automorphism. -/
theorem exists_good_fixed {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} (hv : t.Position v) {d : ℚ} {z : Residues R k}
    (hz : z ∈ t.grade v d) : ∃ W, Good C v d W z ∧ ∀ g : Gal(Ω/F), g • W = W := by
  obtain ⟨W₁, hW₁, hfix₁⟩ := exists_good_inertia hC hv hz
  have hU₁ : ∀ j, coord C.G W₁ j ∈ inertiaFixedField F :=
    coord_mem_of_fixed C.G _ fun g hg =>
      hfix₁ g fun x hx => (mem_fixingSubgroup_iff _).mp hg x hx
  obtain ⟨φ, hdense, hres⟩ := exists_fixedField_arithmeticFrobenius F
  let φ' : Gal(Ω/F) := φ.liftNormal Ω
  have hφ' : ∀ x : inertiaFixedField F, φ' x = φ x := fun x =>
    AlgEquiv.liftNormal_commutes φ Ω x
  have hq : 2 ≤ Nat.card 𝓀[F] := Finite.one_lt_card
  have hγ : ∀ y, B.residueAut φ' y = y ^ Nat.card 𝓀[F] := by
    intro y
    obtain ⟨r, rfl⟩ := B.residue.surjective y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    rw [B.residueAut_apply φ' (x := x)
      (y := _root_.Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut F φ x) ?_,
      hres, map_pow]
    rw [_root_.Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut_coe]
    exact (hφ' _).symm
  have hγpow : ∀ (i : ℕ) y, B.residueAut (φ' ^ i) y = y ^ (Nat.card 𝓀[F] ^ i) := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [pow_succ φ' i, map_mul, AlgEquiv.mul_apply, hγ, ih, ← pow_mul, ← pow_succ']
  obtain ⟨f, hf, hfW⟩ := exists_pow_fix φ' (coord C.G W₁)
  obtain ⟨θ, hθ1, hθf⟩ :=
    exists_trace_one (B.residueAut φ' : AlgebraicClosure k →+* AlgebraicClosure k) hq hγ hf
  let θ₀ := P.sectionAt 0 tame_zero θ
  let V := (θ₀.val.val : Ω) • W₁
  have hV : ∀ i : ℕ, φ' ^ i • V =
      ((P.sectionAt 0 tame_zero (θ ^ (Nat.card 𝓀[F] ^ i))).val.val : Ω) • (φ' ^ i • W₁) := by
    intro i
    rw [smul_scalar C.G, sectionAt_zero_apply, hγpow]
  have hgood : Good C v d (∑ i ∈ Finset.range f, φ' ^ i • V)
      (∑ i ∈ Finset.range f, θ ^ (Nat.card 𝓀[F] ^ i) • z) := by
    refine good_sum _ fun i _ => ?_
    rw [hV i]
    have := good_smul_scalar (P.sectionAt 0 tame_zero (θ ^ (Nat.card 𝓀[F] ^ i)))
      (good_smul hC hv hz (φ' ^ i) hW₁)
    rw [P.reduce_sectionAt] at this
    exact this
  rw [← Finset.sum_smul, hθ1, one_smul] at hgood
  refine ⟨_, hgood, ?_⟩
  have hφfix : φ' • ∑ i ∈ Finset.range f, φ' ^ i • V = ∑ i ∈ Finset.range f, φ' ^ i • V := by
    rw [smul_sum' C.G]
    have hVf : φ' ^ f • V = V := by
      rw [hV f, hθf, smul_eq_self_of_coord C.G hfW]
    have h1 := Finset.sum_range_succ (fun i => φ' ^ i • V) f
    have h2 := Finset.sum_range_succ' (fun i => φ' ^ i • V) f
    rw [hVf] at h1
    rw [pow_zero, one_smul] at h2
    simp only [smul_smul, ← pow_succ']
    exact add_right_cancel (h2.symm.trans h1)
  have hcU : ∀ j, coord C.G (∑ i ∈ Finset.range f, φ' ^ i • V) j ∈ inertiaFixedField F := by
    intro j
    rw [map_sum, Finset.sum_apply]
    refine sum_mem fun i _ => ?_
    have e : coord C.G (φ' ^ i • V) j = (φ' ^ i) ((θ₀.val.val : Ω) * coord C.G W₁ j) := by
      rw [coord_smul]
      simp only [V, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [e]
    exact apply_mem_inertiaFixedField (φ' ^ i) (mul_mem (sectionAt_zero_mem θ) (hU₁ j))
  set W₂ := ∑ i ∈ Finset.range f, φ' ^ i • V with hW₂
  intro g
  let c : Fin _ → inertiaFixedField F := fun j => ⟨coord C.G W₂ j, hcU j⟩
  let E' : IntermediateField F (inertiaFixedField F) := IntermediateField.adjoin F (Set.range c)
  have hE' : FiniteDimensional F E' :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨n, hn⟩ := hdense E' hE' (AlgEquiv.restrictNormalHom (inertiaFixedField F) g)
  have hρφ : AlgEquiv.restrictNormalHom (inertiaFixedField F) φ' = φ :=
    AlgEquiv.ext fun x => Subtype.ext (by rw [AlgEquiv.restrictNormalHom_apply]; exact hφ' x)
  have hcfix : ∀ j, (AlgEquiv.restrictNormalHom (inertiaFixedField F) g) (c j) =
      (φ ^ n) (c j) := by
    intro j
    have h := (mem_fixingSubgroup_iff _).mp hn (c j) (IntermediateField.subset_adjoin F _ ⟨j, rfl⟩)
    rw [AlgEquiv.smul_def, AlgEquiv.mul_apply] at h
    calc (AlgEquiv.restrictNormalHom (inertiaFixedField F) g) (c j)
        = (AlgEquiv.restrictNormalHom (inertiaFixedField F) g)
            ((AlgEquiv.restrictNormalHom (inertiaFixedField F) g)⁻¹ ((φ ^ n) (c j))) := by
          rw [h]
      _ = (φ ^ n) (c j) := by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
  have key : ∀ j, g (coord C.G W₂ j) = (φ' ^ n) (coord C.G W₂ j) := by
    intro j
    change g (c j : Ω) = (φ' ^ n) (c j : Ω)
    have e1 := AlgEquiv.restrictNormalHom_apply (inertiaFixedField F) g (c j)
    have e2 := AlgEquiv.restrictNormalHom_apply (inertiaFixedField F) (φ' ^ n) (c j)
    rw [map_zpow, hρφ] at e2
    rw [← e1, hcfix j]
    exact e2
  rw [smul_eq_smul_of_coord C.G key]
  exact MulAction.mem_stabilizer_iff.mp
    (zpow_mem (MulAction.mem_stabilizer_iff.mpr hφfix : φ' ∈ MulAction.stabilizer _ W₂) n)

end Average

/-- Every element of the common grade at an admissible position is the leading term of a
rational Lie vector in the lattice. -/
theorem liftGrade : LiftGradeStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C t hC f v d hv z hz
  obtain ⟨W, ⟨p, hpW, hp⟩, hfix⟩ := exists_good_fixed hC hv hz
  obtain ⟨X, hX⟩ := (GeometricLie.fixedEquiv (SeparableClosure F) C.G).surjective
    ⟨W, fun g => hfix g⟩
  have e : tameExpand C (f.coords X) = tameExpand C p :=
    (f.spec X).trans ((congrArg Subtype.val hX).trans hpW.symm)
  rw [← tameExpand_injective C e] at hp
  obtain ⟨hX', hl⟩ := leading_of_lead f hp
  exact AddMonoidHom.mem_range.mpr ⟨⟨X, hX'⟩, hl⟩

end LiftGrade
end Langlands.Endoscopy.Weighted.Facet
