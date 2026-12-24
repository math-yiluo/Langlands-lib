import Langlands.Endoscopy.Weighted.FacetKP
import Langlands.Endoscopy.Weighted.FacetRationalLift
import Langlands.Endoscopy.Weighted.FacetGaloisBound

/-! # Rational split-bound lattices detect the full fixer

This module proves `Langlands.Endoscopy.Weighted.Facet.FixesRationalStatement` as the theorem
`Langlands.Endoscopy.Weighted.Facet.FixesRational.fixesRational`: at a position `v` of a chart
realizing a transport, a rational point `h` lies in the full fixer (`Chart.Fixes`) exactly when
it has valuation height zero and preserves every rational split-bound lattice.

The forward direction is `Chart.extend_smul`. For the converse, let `T` be the geometric adjoint
action of `h`; it carries Galois-fixed vectors of each geometric lattice `C.splitBound v d` into
that lattice, since Galois-fixed vectors are the extensions of rational ones. This is upgraded
to every geometric vector by exact Galois descent:

* `inertia_preserve`: a vector fixed by inertia is a combination, with coefficients of value
  zero, of Galois-fixed vectors of the same lattice. These are Frobenius orbit sums of the
  vector twisted by the powers of a Teichmüller root of unity whose Frobenius orbit has exactly
  the period of the vector; the coefficients come from the orthogonality of the roots of unity.
* `tame_preserve`: a vector fixed over the framed tame field is `∑ ϖ ^ j • V j` with `ϖ` the
  chosen `m`-th root of the uniformizer and `V j` inertia-fixed vectors of the lattice at depth
  `d - j / m`, obtained by averaging over the embeddings of the stage `U(ϖ)`.
* `preserve`: every vector of a lattice is a combination of the chart's toral basis vectors and
  root vectors, which are fixed over the tame field, with coefficients of matching values.

Applied to `h` and to `h⁻¹`, this gives the equivalence required by `Chart.fixes_iff`. -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open LocalGalois.Separable Henniart.Laumon IsLocalRing
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

namespace FixesRational

open LiftGrade

attribute [local instance] rootsFinite

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

section Bounds

variable (C : Chart R P) (v : ToralPoint D ℚ)

theorem splitBound_zero (d : ℚ) : C.splitBound v d 0 := by
  refine ⟨fun χ => ?_, fun a => ?_⟩ <;> simp

theorem splitBound_add {d : ℚ} {X Y : Additive (lieKernel C.G Ω)}
    (hX : C.splitBound v d X) (hY : C.splitBound v d Y) : C.splitBound v d (X + Y) := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · rw [map_add, Prod.fst_add, LinearMap.add_apply]
    exact le_trans (le_min (hX.1 χ) (hY.1 χ)) (AddValuation.map_add _ _ _)
  · rw [map_add, Prod.snd_add, Pi.add_apply]
    exact le_trans (le_min (hX.2 a) (hY.2 a)) (AddValuation.map_add _ _ _)

theorem splitBound_sum {J : Type*} (s : Finset J) {d : ℚ} {X : J → Additive (lieKernel C.G Ω)}
    (h : ∀ j ∈ s, C.splitBound v d (X j)) : C.splitBound v d (∑ j ∈ s, X j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using splitBound_zero C v d
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact splitBound_add C v (h j (Finset.mem_insert_self j s))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

/-- A scalar of value at least `d' - d` carries depth `d` into depth `d'`. -/
theorem splitBound_smul {d d' : ℚ} {X : Additive (lieKernel C.G Ω)} (c : Ω)
    (hc : (((d' - d : ℚ) : ℝ) : WithTop ℝ) ≤ ν c) (hX : C.splitBound v d X) :
    C.splitBound v d' (c • X) := by
  refine ⟨fun χ => ?_, fun a => ?_⟩
  · rw [map_smul, Prod.smul_fst, LinearMap.smul_apply, smul_eq_mul, AddValuation.map_mul]
    have e : (((d' : ℝ)) : WithTop ℝ) = (((d' - d : ℚ) : ℝ) : WithTop ℝ) + ((d : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_add]
      congr 1
      push_cast
      ring
    rw [e]
    exact add_le_add hc (hX.1 χ)
  · rw [map_smul, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, AddValuation.map_mul]
    have e : ((rootDepth v d' a : ℝ) : WithTop ℝ) =
        (((d' - d : ℚ) : ℝ) : WithTop ℝ) + ((rootDepth v d a : ℝ) : WithTop ℝ) := by
      rw [← WithTop.coe_add]
      congr 1
      unfold rootDepth
      push_cast
      ring
    rw [e]
    exact add_le_add hc (hX.2 a)

end Bounds

section Values

theorem addValuation_eq_zero_of_reduce {x : P.graded.piece 0} (hx : P.graded.reduce 0 x ≠ 0) :
    ν x.val.val = 0 := by
  have h1 := (P.graded.mem_piece 0 x.val).mp x.property
  have h2 : ¬ ((0 : ℚ) : WithTop ℚ) < P.graded.val x.val :=
    fun h => hx ((P.graded.ker_reduce 0 x).mpr h)
  have h3 : P.graded.val x.val = ((0 : ℚ) : WithTop ℚ) := le_antisymm (not_lt.mp h2) h1
  rw [← P.val_eq, h3]
  simp

theorem addValuation_natCast (P : TameGrading B) {n : ℕ} (hn : ¬ ringChar k ∣ n) :
    ν (n : Ω) = 0 := by
  have h1 : (n : B.tameField) ∈ P.graded.piece 0 := by
    rw [← nsmul_one]
    exact (P.graded.piece 0).nsmul_mem (one_mem_piece P) n
  have hred : P.graded.reduce 0 ⟨n, h1⟩ = (n : AlgebraicClosure k) := by
    have e : (⟨n, h1⟩ : P.graded.piece 0) = n • ⟨1, one_mem_piece P⟩ :=
      Subtype.ext (by simp)
    rw [e, map_nsmul, reduce_one, nsmul_one]
  have hnk : (n : AlgebraicClosure k) ≠ 0 := by
    rw [← map_natCast (algebraMap k (AlgebraicClosure k))]
    exact (map_ne_zero _).mpr fun h => hn ((ringChar.spec k n).mp h)
  have := addValuation_eq_zero_of_reduce (P := P) (x := ⟨n, h1⟩) (by rw [hred]; exact hnk)
  simpa using this

theorem ne_zero_of_addValuation_eq_zero {x : Ω} (hx : ν x = 0) : x ≠ 0 := by
  rintro rfl
  rw [AddValuation.map_zero] at hx
  exact WithTop.top_ne_coe hx

/-- `q ^ m - 1` is prime to the characteristic for `q` the order of `k`. -/
theorem natCast_card_pow_sub_one_ne_zero {m : ℕ} (hm : 0 < m) :
    ((Nat.card k ^ m - 1 : ℕ) : k) ≠ 0 := by
  have : Fintype k := Fintype.ofFinite k
  have h0 : ((Nat.card k : ℕ) : k) = 0 := by
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.cast_card_eq_zero k
  have h1 : 1 ≤ Nat.card k ^ m := Nat.one_le_pow _ _ Nat.card_pos
  rw [Nat.cast_sub h1, Nat.cast_pow, h0, zero_pow hm.ne', Nat.cast_one, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

end Values

section Descent

open ValuativeRel in
/-- A lift of the arithmetic Frobenius: it acts as `y ↦ y ^ q` on the residues, and a geometric
Lie vector with unramified coordinates that it fixes is fixed by every automorphism. -/
theorem exists_frobenius (C : Chart R P) : ∃ φ' : Gal(Ω/F),
    (∀ y, B.residueAut φ' y = y ^ Nat.card 𝓀[F]) ∧
    ∀ W : Additive (lieKernel C.G Ω), (∀ j, coord C.G W j ∈ inertiaFixedField F) →
      φ' • W = W → ∀ g : Gal(Ω/F), g • W = W := by
  obtain ⟨φ, hdense, hres⟩ := exists_fixedField_arithmeticFrobenius F
  let φ' : Gal(Ω/F) := φ.liftNormal Ω
  have hφ' : ∀ x : inertiaFixedField F, φ' x = φ x := fun x =>
    AlgEquiv.liftNormal_commutes φ Ω x
  have hγ : ∀ y, B.residueAut φ' y = y ^ Nat.card 𝓀[F] := by
    intro y
    obtain ⟨r, rfl⟩ := B.residue.surjective y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective r
    rw [B.residueAut_apply φ' (x := x)
      (y := _root_.Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut F φ x) ?_,
      hres, map_pow]
    rw [_root_.Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut_coe]
    exact (hφ' _).symm
  refine ⟨φ', hγ, fun W₂ hcU hφfix g => ?_⟩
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

open ValuativeRel in
/-- **Unramified descent of the lattices.** If `T` carries every rational split-bound lattice
into itself, it carries every inertia-fixed vector of a split-bound lattice into that lattice. -/
theorem inertia_preserve {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} (hv : t.Position v) {T : Module.End Ω (Additive (lieKernel C.G Ω))}
    (hT : ∀ W, (∀ g : Gal(Ω/F), g • W = W) → ∀ d, C.splitBound v d W → C.splitBound v d (T W))
    {V : Additive (lieKernel C.G Ω)}
    (hfix : ∀ g : Gal(Ω/F), (∀ x ∈ inertiaFixedField F, g x = x) → g • V = V)
    {d : ℚ} (hV : C.splitBound v d V) : C.splitBound v d (T V) := by
  classical
  have hstab : C.GaloisStable v := hC.position_iff.mp hv
  have hU : ∀ j, coord C.G V j ∈ inertiaFixedField F :=
    coord_mem_of_fixed C.G _ fun g hg => hfix g fun x hx => (mem_fixingSubgroup_iff _).mp hg x hx
  obtain ⟨φ', hγ, hdesc⟩ := exists_frobenius C
  set q := Nat.card 𝓀[F] with hqdef
  have hq : 1 < q := Finite.one_lt_card
  have hqk : q = Nat.card k := A.card
  have hγpow : ∀ (i : ℕ) y, B.residueAut (φ' ^ i) y = y ^ (q ^ i) := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [pow_succ φ' i, map_mul, AlgEquiv.mul_apply, hγ, ih, ← pow_mul, ← pow_succ']
  obtain ⟨f, hf, hfV⟩ := exists_pow_fix φ' (coord C.G V)
  -- a primitive root of unity of order `q ^ f - 1` and its Teichmüller lift
  set n := q ^ f - 1 with hndef
  have hn1 : 1 ≤ q ^ f := Nat.one_le_pow _ _ (by omega)
  have : NeZero ((n : ℕ) : k) := ⟨by rw [hndef, hqk]; exact natCast_card_pow_sub_one_ne_zero hf⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure k) n
  have hn0 : n ≠ 0 := by
    have : 1 < q ^ f := Nat.one_lt_pow hf.ne' hq
    omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hζf : ζ ^ (q ^ f) = ζ := by
    rw [show q ^ f = n + 1 by omega, pow_succ, hζ.pow_eq_one, one_mul]
  have hζi : ∀ i, 0 < i → i < f → ζ ^ (q ^ i) ≠ ζ := by
    intro i hi hif h
    have h1 : 1 < q ^ i := Nat.one_lt_pow hi.ne' hq
    have h2 : q ^ i < q ^ f := Nat.pow_lt_pow_right hq hif
    have h3 : ζ ^ (q ^ i - 1) = 1 := by
      have e : ζ ^ (q ^ i - 1) * ζ = 1 * ζ := by
        rw [← pow_succ, Nat.sub_add_cancel h1.le, one_mul, h]
      exact mul_right_cancel₀ hζ0 e
    have := Nat.le_of_dvd (by omega) (hζ.dvd_of_pow_eq_one _ h3)
    omega
  set α : Ω := (P.sectionAt 0 tame_zero ζ).val.val with hαdef
  have hαi : ∀ i : ℕ, (φ' ^ i) α = (P.sectionAt 0 tame_zero (ζ ^ (q ^ i))).val.val := by
    intro i
    rw [hαdef, sectionAt_zero_apply, hγpow]
  have hαf : (φ' ^ f) α = α := by rw [hαi, hζf]
  have hα0 : ν α = 0 := addValuation_eq_zero_of_reduce (by rw [P.reduce_sectionAt]; exact hζ0)
  have hαne : α ≠ 0 := ne_zero_of_addValuation_eq_zero hα0
  have hαne' : ∀ i, 0 < i → i < f → (φ' ^ i) α ≠ α := by
    intro i hi hif h
    rw [hαi] at h
    apply hζi i hi hif
    have h' : P.sectionAt 0 tame_zero (ζ ^ (q ^ i)) = P.sectionAt 0 tame_zero ζ :=
      Subtype.ext (Subtype.ext h)
    have := congrArg (P.graded.reduce 0) h'
    rwa [P.reduce_sectionAt, P.reduce_sectionAt] at this
  obtain ⟨M, hM, hMζ⟩ := P.teich_order ζ hζ0
  set N := Nat.card k ^ M - 1 with hNdef
  have hαN : α ^ N = 1 := by
    rw [hαdef, P.sectionAt_val, power_zero, one_mul, ← map_pow, ← SubmonoidClass.coe_pow, hMζ,
      OneMemClass.coe_one, map_one]
  have hNk : ¬ ringChar k ∣ N := fun h =>
    natCast_card_pow_sub_one_ne_zero hM ((ringChar.spec k N).mpr h)
  have hNν : ν (N : Ω) = 0 := addValuation_natCast P hNk
  have hN0 : (N : Ω) ≠ 0 := ne_zero_of_addValuation_eq_zero hNν
  -- the Frobenius averages
  let Z : ℕ → Additive (lieKernel C.G Ω) := fun l => ∑ i ∈ Finset.range f, φ' ^ i • (α ^ l • V)
  have hZfix : ∀ l (g : Gal(Ω/F)), g • Z l = Z l := by
    intro l
    refine hdesc (Z l) (fun j => ?_) ?_
    · simp only [Z, map_sum, Finset.sum_apply]
      refine sum_mem fun i _ => ?_
      rw [coord_smul]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul]
      exact apply_mem_inertiaFixedField (φ' ^ i)
        (mul_mem (pow_mem (sectionAt_zero_mem ζ) l) (hU j))
    · have hVf : φ' ^ f • (α ^ l • V) = α ^ l • V := by
        rw [smul_scalar C.G, map_pow, hαf, smul_eq_self_of_coord C.G hfV]
      simp only [Z]
      rw [smul_sum' C.G]
      have h1 := Finset.sum_range_succ (fun i => φ' ^ i • (α ^ l • V)) f
      have h2 := Finset.sum_range_succ' (fun i => φ' ^ i • (α ^ l • V)) f
      rw [hVf] at h1
      rw [pow_zero, one_smul] at h2
      simp only [smul_smul, ← pow_succ']
      exact add_right_cancel (h2.symm.trans h1)
  have hZd : ∀ l, C.splitBound v d (Z l) := by
    intro l
    refine splitBound_sum C v _ fun i _ => (hstab (φ' ^ i) d _).mpr ?_
    refine splitBound_smul C v _ ?_ hV
    rw [AddValuation.map_pow, hα0, smul_zero, sub_self]
    simp
  -- the roots-of-unity identity
  have hterm : ∀ i ∈ Finset.range f, ∑ l ∈ Finset.range N,
      ((α⁻¹) ^ l * (N : Ω)⁻¹) • (φ' ^ i • (α ^ l • V)) = if i = 0 then V else 0 := by
    intro i hi
    have e : ∀ l, ((α⁻¹) ^ l * (N : Ω)⁻¹) • (φ' ^ i • (α ^ l • V)) =
        ((N : Ω)⁻¹ * (α⁻¹ * (φ' ^ i) α) ^ l) • (φ' ^ i • V) := by
      intro l
      rw [smul_scalar C.G, smul_smul, map_pow]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun l _ => e l, ← Finset.sum_smul, ← Finset.mul_sum]
    split_ifs with h0
    · subst h0
      simp only [pow_zero, AlgEquiv.one_apply, inv_mul_cancel₀ hαne, one_pow,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_smul]
      rw [inv_mul_cancel₀ hN0, one_smul]
    · have hif : i < f := Finset.mem_range.mp hi
      have hβ : α⁻¹ * (φ' ^ i) α ≠ 1 := fun h =>
        hαne' i (Nat.pos_of_ne_zero h0) hif ((inv_mul_eq_one₀ hαne).mp h).symm
      have hβN : (α⁻¹ * (φ' ^ i) α) ^ N = 1 := by
        rw [mul_pow, inv_pow, ← map_pow, hαN, map_one, inv_one, one_mul]
      rw [geom_sum_eq hβ, hβN, sub_self, zero_div, mul_zero, zero_smul]
  have hdecomp : ∑ l ∈ Finset.range N, ((α⁻¹) ^ l * (N : Ω)⁻¹) • Z l = V := by
    simp only [Z, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl hterm,
      Finset.sum_ite_eq' (Finset.range f) 0 (fun _ => V)]
    simp [hf]
  rw [← hdecomp, map_sum]
  refine splitBound_sum C v _ fun l _ => ?_
  rw [map_smul]
  refine splitBound_smul C v _ ?_ (hT (Z l) (hZfix l) d (hZd l))
  rw [AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_inv, AddValuation.map_inv, hα0,
    hNν, neg_zero, smul_zero, add_zero, sub_self]
  simp

/-- **Ramified descent of the lattices.** If `T` carries every rational split-bound lattice
into itself, it carries every vector of a split-bound lattice fixed by the automorphisms over
the framed tame field into that lattice. -/
theorem tame_preserve {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} (hv : t.Position v) {T : Module.End Ω (Additive (lieKernel C.G Ω))}
    (hT : ∀ W, (∀ g : Gal(Ω/F), g • W = W) → ∀ d, C.splitBound v d W → C.splitBound v d (T W))
    {W : Additive (lieKernel C.G Ω)}
    (hfix : ∀ g : Gal(Ω/F), (∀ x : B.tameField, g x.val = x.val) → g • W = W)
    {d : ℚ} (hW : C.splitBound v d W) : C.splitBound v d (T W) := by
  classical
  have hstab : C.GaloisStable v := hC.position_iff.mp hv
  have hcoord : ∀ j, coord C.G W j ∈ B.tameField :=
    coord_mem_of_fixed C.G B.tameField fun g hg =>
      hfix g fun x => (mem_fixingSubgroup_iff _).mp hg x.val x.property
  obtain ⟨m, hm⟩ := Denominator.exists_common_stage B (coord C.G W) hcoord
  choose gψ hgU hgψ using fun ψ : Denominator.stage B m →ₐ[inertiaFixedField F] Ω =>
    exists_extend (Denominator.stage B m) ψ
  have hcard := card_stage_emb B m
  have : Finite (Denominator.stage B m →ₐ[inertiaFixedField F] Ω) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact m.prop.1.ne')
  let : Fintype (Denominator.stage B m →ₐ[inertiaFixedField F] Ω) := Fintype.ofFinite _
  set ϖ : Ω := B.root m with hϖdef
  have hϖmem : ϖ ∈ Denominator.stage B m := IntermediateField.mem_adjoin_simple_self _ _
  have hϖ0 : ϖ ≠ 0 := B.root_ne_zero m
  have hmν : ν ((m.val : ℕ) : Ω) = 0 := addValuation_natCast P m.prop.2
  have hm0 : ((m.val : ℕ) : Ω) ≠ 0 := ne_zero_of_addValuation_eq_zero hmν
  let incl : Denominator.stage B m →ₐ[inertiaFixedField F] Ω := (Denominator.stage B m).val
  -- the twisted averages
  let X : ℕ → Additive (lieKernel C.G Ω) := fun j => (ϖ⁻¹) ^ j • W
  have hXc : ∀ j j', coord C.G (X j) j' ∈ Denominator.stage B m := by
    intro j j'
    simp only [X, map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_mem (pow_mem (inv_mem hϖmem) j) (hm j')
  let V : ℕ → Additive (lieKernel C.G Ω) := fun j => ((m.val : Ω)⁻¹) • ∑ ψ, gψ ψ • X j
  have hVfix : ∀ j (h : Gal(Ω/F)), (∀ x ∈ inertiaFixedField F, h x = x) → h • V j = V j := by
    intro j h hh
    simp only [V]
    rw [smul_scalar C.G, map_inv₀, map_natCast, smul_sum' C.G]
    congr 1
    let hU : Ω →ₐ[inertiaFixedField F] Ω :=
      { toRingHom := (h : Ω →+* Ω), commutes' := fun x => hh x x.property }
    have hinj : Function.Injective
        (fun ψ : Denominator.stage B m →ₐ[inertiaFixedField F] Ω => hU.comp ψ) :=
      fun ψ ψ' e => AlgHom.ext fun x => h.injective (AlgHom.congr_fun e x)
    conv_rhs => rw [← (Equiv.ofBijective _ hinj.bijective_of_finite).sum_comp]
    refine Finset.sum_congr rfl fun ψ _ => ?_
    rw [smul_smul]
    refine smul_eq_smul_of_coord C.G fun j' => ?_
    exact (congrArg h (hgψ ψ ⟨_, hXc j j'⟩)).trans (hgψ (hU.comp ψ) ⟨_, hXc j j'⟩).symm
  have hVd : ∀ j : ℕ, C.splitBound v (d - (j : ℚ) / m.val) (V j) := by
    intro j
    have hX : C.splitBound v (d - (j : ℚ) / m.val) (X j) := by
      refine splitBound_smul C v (d := d) _ ?_ hW
      have e : (ϖ⁻¹) ^ j = ϖ ^ (-(j : ℤ)) := by rw [zpow_neg, zpow_natCast, inv_pow]
      rw [e, addValuation_zpow (B.addValuation_root m), WithTop.coe_le_coe]
      refine le_of_eq ?_
      push_cast
      ring
    refine splitBound_smul C v (d := d - (j : ℚ) / m.val) _ ?_
      (splitBound_sum C v _ fun ψ _ => (hstab (gψ ψ) _ _).mpr hX)
    rw [AddValuation.map_inv, hmν, neg_zero, sub_self]
    simp
  -- the character sum
  have hβm : ∀ ψ, (ϖ * (gψ ψ ϖ)⁻¹) ^ m.val = 1 := by
    intro ψ
    rw [mul_pow, inv_pow, ← map_pow, hϖdef, B.root_pow m, AlgEquiv.commutes, ← B.root_pow m,
      mul_inv_cancel₀ (pow_ne_zero _ hϖ0)]
  have hβ : ∀ ψ, ψ ≠ incl → ϖ * (gψ ψ ϖ)⁻¹ ≠ 1 := by
    intro ψ hψ h
    apply hψ
    have h1 : ϖ = gψ ψ ϖ := (mul_inv_eq_one₀ ((map_ne_zero _).mpr hϖ0)).mp h
    refine IntermediateField.adjoin_algHom_ext (inertiaFixedField F) fun x hx => ?_
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact (hgψ ψ ⟨_, hϖmem⟩).symm.trans h1.symm
  have hterm : ∀ ψ, ∑ j ∈ Finset.range m.val, ϖ ^ j • ((m.val : Ω)⁻¹ • gψ ψ • X j) =
      if ψ = incl then W else 0 := by
    intro ψ
    have e : ∀ j, ϖ ^ j • ((m.val : Ω)⁻¹ • gψ ψ • X j) =
        ((m.val : Ω)⁻¹ * (ϖ * (gψ ψ ϖ)⁻¹) ^ j) • (gψ ψ • W) := by
      intro j
      simp only [X]
      rw [smul_scalar C.G, smul_smul, smul_smul, map_pow, map_inv₀]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_smul, ← Finset.mul_sum]
    split_ifs with hψ
    · subst hψ
      have h1 : gψ incl ϖ = ϖ := hgψ incl ⟨ϖ, hϖmem⟩
      rw [h1, mul_inv_cancel₀ hϖ0]
      simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [inv_mul_cancel₀ hm0, one_smul]
      exact smul_eq_self_of_coord C.G fun j => hgψ incl ⟨_, hm j⟩
    · rw [geom_sum_eq (hβ ψ hψ), hβm ψ, sub_self, zero_div, mul_zero, zero_smul]
  have hdecomp : ∑ j ∈ Finset.range m.val, ϖ ^ j • V j = W := by
    simp only [V, Finset.smul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun ψ _ => hterm ψ,
      Finset.sum_ite_eq' Finset.univ incl (fun _ => W)]
    simp
  rw [← hdecomp, map_sum]
  refine splitBound_sum C v _ fun j _ => ?_
  rw [map_smul]
  refine splitBound_smul C v _ ?_ (inertia_preserve hC hv hT (hVfix j) (hVd j))
  rw [← zpow_natCast, addValuation_zpow (B.addValuation_root m), WithTop.coe_le_coe]
  refine le_of_eq ?_
  push_cast
  ring

theorem addValuation_natCast_nonneg (n : ℕ) : 0 ≤ ν (n : Ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (by rw [AddValuation.map_one])) (AddValuation.map_add _ _ _)

theorem addValuation_intCast_nonneg (n : ℤ) : 0 ≤ ν (n : Ω) := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [Int.cast_natCast]
    exact addValuation_natCast_nonneg m
  · rw [Int.cast_neg, AddValuation.map_neg, Int.cast_natCast]
    exact addValuation_natCast_nonneg m

/-- **Preservation of the geometric lattices.** If `T` carries every rational split-bound
lattice into itself, it carries every geometric split-bound lattice into itself. -/
theorem preserve {C : Chart R P} {t : Transport R k} (hC : C.Realizes t)
    {v : ToralPoint D ℚ} (hv : t.Position v) {T : Module.End Ω (Additive (lieKernel C.G Ω))}
    (hT : ∀ W, (∀ g : Gal(Ω/F), g • W = W) → ∀ d, C.splitBound v d W → C.splitBound v d (T W))
    {d : ℚ} {X : Additive (lieKernel C.G Ω)} (hX : C.splitBound v d X) :
    C.splitBound v d (T X) := by
  classical
  let b := Module.finBasis ℤ D.X
  let ε : Fin (Module.finrank ℤ D.X) → ToralPoint D B.tameField := fun i =>
    (Algebra.linearMap ℤ B.tameField).comp (b.coord i)
  have hε : ∀ i, B.geometricPoint (ε i) = (Algebra.linearMap ℤ Ω).comp (b.coord i) := by
    intro i
    ext χ
    simp [TameFrame.geometricPoint, ε]
  have hεv : ∀ i, tameExpand C (ε i, 0) =
      C.expand ((Algebra.linearMap ℤ Ω).comp (b.coord i), 0) := by
    intro i
    unfold tameExpand
    congr 1
  have h0 : ∀ i, C.splitBound v 0 (tameExpand C (ε i, 0)) := by
    intro i
    rw [hεv]
    refine ⟨fun χ => ?_, fun a => ?_⟩
    · rw [LinearEquiv.symm_apply_apply]
      simp only [LinearMap.comp_apply, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast,
        Rat.cast_zero, WithTop.coe_zero]
      exact addValuation_intCast_nonneg _
    · rw [LinearEquiv.symm_apply_apply]
      simp
  set ξ := (C.expand.symm X).1 with hξ
  set z := (C.expand.symm X).2 with hz
  have hξsum : ξ = ∑ i, ξ (b i) • (Algebra.linearMap ℤ Ω).comp (b.coord i) := by
    refine b.ext fun j => ?_
    simp [Finsupp.single_apply]
  have e1 : X = C.expand (ξ, 0) + C.expand (0, z) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, hξ, hz, Prod.mk.eta,
      LinearEquiv.apply_symm_apply]
  have e2 : C.expand (ξ, 0) = ∑ i, ξ (b i) • tameExpand C (ε i, 0) := by
    have e : ∀ i, ξ (b i) • tameExpand C (ε i, 0) =
        C.expand (ξ (b i) • ((Algebra.linearMap ℤ Ω).comp (b.coord i), (0 : R → Ω))) := by
      intro i
      rw [hεv, map_smul]
    rw [Finset.sum_congr rfl fun i _ => e i, ← map_sum]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sum, Prod.smul_fst]
      exact hξsum
    · simp only [Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero]
  have e3 : C.expand (0, z) = ∑ a, z a • C.root a := C.roots z
  rw [e1, e2, e3, map_add, map_sum, map_sum]
  refine splitBound_add C v (splitBound_sum C v _ fun i _ => ?_)
    (splitBound_sum C v _ fun a _ => ?_)
  · rw [map_smul]
    refine splitBound_smul C v (d := 0) _ ?_
      (tame_preserve hC hv hT (fun g hg => smul_tameExpand_of_fix hC g hg (ε i, 0)) (h0 i))
    simpa using hX.1 (b i)
  · rw [map_smul]
    refine splitBound_smul C v (d := v (D.datum.root a)) _ ?_
      (tame_preserve hC hv hT (fun g hg => hC.tame g hg a)
        ((C.splitBound_root_iff v _ a).mpr le_rfl))
    exact hX.2 a

end Descent

/-- **Rational lattices detect the full fixer.** At a position of a chart realizing a
transport, a rational point lies in the full fixer exactly when it has valuation height zero
and preserves every rational split-bound lattice. -/
theorem fixesRational : FixesRationalStatement.{i,x,y,r,u} := by
  intro D S R k _ _ F _ _ _ _ A B P C w t v N _ _ _ hC hv h
  have pres : ∀ g : rationalPoints C.G,
      (∀ (d : ℚ) (X : RationalLie.Space C.G),
        C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G (g • X)).val ↔
          C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val) →
      ∀ d Y, C.splitBound v d Y → C.splitBound v d (C.geometricAdjoint g Y) := by
    intro g hg d Y hY
    refine preserve hC hv (fun W hW d' hWd => ?_) hY
    obtain ⟨X, hX⟩ := (GeometricLie.fixedEquiv (SeparableClosure F) C.G).surjective
      ⟨W, fun g => hW g⟩
    have e : (GeometricLie.extend (SeparableClosure F) C.G X).val = W := congrArg Subtype.val hX
    rw [← e, ← Chart.extend_smul]
    exact (hg d' X).mpr (by rw [e]; exact hWd)
  constructor
  · intro hh
    obtain ⟨h0, hL⟩ := (C.fixes_iff v h).mp hh
    refine ⟨h0, fun d X => ?_⟩
    rw [Chart.extend_smul]
    exact hL d _
  · rintro ⟨h0, hL⟩
    refine (C.fixes_iff v h).mpr ⟨h0, fun d Y => ⟨fun H => ?_, pres h hL d Y⟩⟩
    have hinv : ∀ (d : ℚ) (X : RationalLie.Space C.G),
        C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G (h⁻¹ • X)).val ↔
          C.splitBound v d (GeometricLie.extend (SeparableClosure F) C.G X).val := by
      intro d X
      have := hL d (h⁻¹ • X)
      rw [smul_inv_smul] at this
      exact this.symm
    have := pres h⁻¹ hinv d _ H
    rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this

end FixesRational

end Langlands.Endoscopy.Weighted.Facet
