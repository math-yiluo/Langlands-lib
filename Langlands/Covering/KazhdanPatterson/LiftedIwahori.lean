import Langlands.Covering.KazhdanPatterson.IntegralUnitriangular
import Langlands.Covering.KazhdanPatterson.IntegralTorusLift
import Langlands.Covering.KazhdanPatterson.RootLiftSwap
import Langlands.Covering.KazhdanPatterson.TypeASteinberg

/-! # Lifting an Iwahori-type subgroup to a central cover of `SL_{r+1}` -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection transvection_add)
open GeneralLinear.Iwasawa (diagonalUnits)

/-- Integral data for an Iwahori-type factorization `L · T · U`: a subring `O`, an additive
subgroup `𝔞 ⊆ O` stable under multiplication by `O` (for the entries below the diagonal) and
a subgroup `V` of units of `O` (for the diagonal) containing `1 + 𝔞`. -/
structure IwahoriLevel (F : Type*) [Field F] where
  /-- The integral subring. -/
  O : Subring F
  /-- The additive subgroup containing the entries below the diagonal. -/
  𝔞 : AddSubgroup F
  /-- The subgroup of units containing the diagonal entries. -/
  V : Subgroup Fˣ
  le_O : ∀ x ∈ 𝔞, x ∈ O
  mul_mem : ∀ a ∈ O, ∀ x ∈ 𝔞, a * x ∈ 𝔞
  integral : ∀ v ∈ V, (v : F) ∈ O ∧ ((v⁻¹ : Fˣ) : F) ∈ O
  one_add_mem : ∀ x ∈ 𝔞, ∃ u ∈ V, (u : F) = 1 + x

namespace IwahoriLevel

variable {F : Type*} [Field F] (P : IwahoriLevel F)

/-- The lower unitriangular matrices with entries of `𝔞` below the diagonal. -/
abbrev lower (n : ℕ) : Subgroup (SpecialLinearGroup (Fin n) F) :=
  lowerUnitriangularIn P.le_O P.mul_mem

/-- The upper unitriangular matrices with integral entries. -/
abbrev upper (n : ℕ) : Subgroup (SpecialLinearGroup (Fin n) F) :=
  upperUnitriangularIn (n := n) P.O

end IwahoriLevel

variable {r : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) F}
  (e : ℕ) (hq : Function.Surjective q) (he : (e : F) ≠ 0)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)
  (P : IwahoriLevel F)

/-- The canonical lift of the lower part. -/
def iwahoriLowerLift : P.lower (r + 1) →* W :=
  (splitLowerHom e hq he hc hk).comp (Subgroup.inclusion (lowerUnitriangularIn_le P.le_O P.mul_mem))

/-- The canonical lift of the upper part. -/
def iwahoriUpperLift : P.upper (r + 1) →* W :=
  (splitUpperHom e hq he hc hk).comp (Subgroup.inclusion inf_le_left)

theorem iwahoriLowerLift_projects (a : P.lower (r + 1)) :
    q (iwahoriLowerLift e hq he hc hk P a) = a.val :=
  splitLowerHom_projects e hq he hc hk _

theorem iwahoriUpperLift_projects (b : P.upper (r + 1)) :
    q (iwahoriUpperLift e hq he hc hk P b) = b.val :=
  splitUpperHom_projects' e hq he hc hk _

theorem iwahoriLowerLift_transvection {i j : Fin (r + 1)} (hij : j < i) {t : F} (ht : t ∈ P.𝔞) :
    iwahoriLowerLift e hq he hc hk P
        ⟨transvection hij.ne' t, transvection_mem_lowerUnitriangularIn P.le_O P.mul_mem hij ht⟩ =
      transvectionPowerLift e hq hij.ne' t :=
  splitLowerHom_lowerRootHom e hq he hc hk hij t

theorem iwahoriUpperLift_transvection {i j : Fin (r + 1)} (hij : i < j) {t : F} (ht : t ∈ P.O) :
    iwahoriUpperLift e hq he hc hk P
        ⟨transvection hij.ne t, transvection_mem_upperUnitriangularIn P.O hij ht⟩ =
      transvectionPowerLift e hq hij.ne t :=
  splitUpperHom_upperRootHom e hq he hc hk hij t

variable (hV : HasTrivialCorootDefectsOn e hq he hc hk P.V)

/-- The diagonal entries of the lifted torus element with simple coroot parameters `τ`. -/
abbrev torusEntries (τ : Fin r → P.V) : Fin (r + 1) → Fˣ :=
  ((simpleCorootCoordinates r Fˣ).symm (unitParameters P.V r τ)).val

omit [Group W] in
theorem torusEntries_integral (τ : Fin r → P.V) (i : Fin (r + 1)) :
    ((torusEntries P τ i : Fˣ) : F) ∈ P.O ∧ (((torusEntries P τ i)⁻¹ : Fˣ) : F) ∈ P.O :=
  P.integral _ (simpleCorootCoordinates_symm_apply_mem τ i)

theorem toGL_integralTorusLift_eq (τ : Fin r → P.V) :
    toGL (q (integralTorusLift e hq he hc hk hV τ)) = diagonalUnits (torusEntries P τ) := by
  rw [integralTorusLift_projects, toGL_slDiagonalCorootEquiv]

theorem integralTorusLift_mul_iwahoriLowerLift (τ : Fin r → P.V) (a : P.lower (r + 1)) :
    ∃ a' : P.lower (r + 1), integralTorusLift e hq he hc hk hV τ * iwahoriLowerLift e hq he hc hk P a =
      iwahoriLowerLift e hq he hc hk P a' * integralTorusLift e hq he hc hk hV τ := by
  let g := integralTorusLift e hq he hc hk hV τ
  refine ⟨⟨q g * a.val * (q g)⁻¹, diagonal_conj_mem_lowerUnitriangularIn P.le_O P.mul_mem
    (toGL_integralTorusLift_eq e hq he hc hk P hV τ) (torusEntries_integral P τ) a.property⟩, ?_⟩
  refine (splitLowerHom_mul_eq_mul e hq he hc hk _ _ g ?_).symm
  change q g * a.val * (q g)⁻¹ * q g = q g * a.val
  group

theorem iwahoriUpperLift_mul_integralTorusLift (b : P.upper (r + 1)) (τ : Fin r → P.V) :
    ∃ b' : P.upper (r + 1), iwahoriUpperLift e hq he hc hk P b * integralTorusLift e hq he hc hk hV τ =
      integralTorusLift e hq he hc hk hV τ * iwahoriUpperLift e hq he hc hk P b' := by
  let g := integralTorusLift e hq he hc hk hV τ
  have ht : toGL (q g)⁻¹ = diagonalUnits (torusEntries P τ)⁻¹ := by
    rw [map_inv, toGL_integralTorusLift_eq e hq he hc hk P hV τ, map_inv]
  have hd (i : Fin (r + 1)) : (((torusEntries P τ)⁻¹ i : Fˣ) : F) ∈ P.O ∧
      ((((torusEntries P τ)⁻¹ i)⁻¹ : Fˣ) : F) ∈ P.O := by
    rw [Pi.inv_apply, inv_inv]
    exact (torusEntries_integral P τ i).symm
  refine ⟨⟨(q g)⁻¹ * b.val * (q g)⁻¹⁻¹,
    diagonal_conj_mem_upperUnitriangularIn P.O ht hd b.property⟩, ?_⟩
  refine splitUpperHom_mul_eq_mul e hq he hc hk _ _ g ?_
  change b.val * q g = q g * ((q g)⁻¹ * b.val * (q g)⁻¹⁻¹)
  group

/-- A positive root lift with integral parameter moves past a lifted torus element into the
upper part. -/
theorem transvectionPowerLift_mul_torus_upper {i j : Fin (r + 1)} (hij : i < j) {v : F}
    (hv : v ∈ P.O) (τ : Fin r → P.V) (b : P.upper (r + 1)) :
    ∃ b' : P.upper (r + 1), transvectionPowerLift e hq hij.ne v *
        (integralTorusLift e hq he hc hk hV τ * iwahoriUpperLift e hq he hc hk P b) =
      integralTorusLift e hq he hc hk hV τ * iwahoriUpperLift e hq he hc hk P b' := by
  obtain ⟨b'', hb''⟩ := iwahoriUpperLift_mul_integralTorusLift e hq he hc hk P hV
    ⟨transvection hij.ne v, transvection_mem_upperUnitriangularIn P.O hij hv⟩ τ
  rw [iwahoriUpperLift_transvection e hq he hc hk P hij hv] at hb''
  refine ⟨b'' * b, ?_⟩
  rw [← mul_assoc, hb'', mul_assoc, map_mul]

/-- The products `ℓ(a) · T(τ) · u(b)` of the lifted lower part, torus and upper part. -/
def IsIwahoriProduct (w : W) : Prop :=
  ∃ (a : P.lower (r + 1)) (τ : Fin r → P.V) (b : P.upper (r + 1)),
    w = iwahoriLowerLift e hq he hc hk P a * integralTorusLift e hq he hc hk hV τ *
      iwahoriUpperLift e hq he hc hk P b

theorem isIwahoriProduct_one : IsIwahoriProduct e hq he hc hk P hV 1 :=
  ⟨1, 1, 1, by simp⟩

/-- The elements whose left multiplication preserves the Iwahori products. -/
def iwahoriStabilizer : Submonoid W where
  carrier := {g | ∀ x, IsIwahoriProduct e hq he hc hk P hV x →
    IsIwahoriProduct e hq he hc hk P hV (g * x)}
  one_mem' := fun x hx => by rwa [one_mul]
  mul_mem' := fun ha hb x hx => by
    rw [mul_assoc]
    exact ha _ (hb x hx)

theorem iwahoriLowerLift_mem_stabilizer (a : P.lower (r + 1)) :
    iwahoriLowerLift e hq he hc hk P a ∈ iwahoriStabilizer e hq he hc hk P hV := by
  rintro x ⟨a', τ, b, rfl⟩
  exact ⟨a * a', τ, b, by simp only [map_mul, mul_assoc]⟩

theorem integralTorusLift_mem_stabilizer (σ : Fin r → P.V) :
    integralTorusLift e hq he hc hk hV σ ∈ iwahoriStabilizer e hq he hc hk P hV := by
  rintro x ⟨a, τ, b, rfl⟩
  obtain ⟨a', ha'⟩ := integralTorusLift_mul_iwahoriLowerLift e hq he hc hk P hV σ a
  refine ⟨a', σ * τ, b, ?_⟩
  rw [map_mul, ← mul_assoc, ← mul_assoc, ha']
  group

variable (hD : ∀ (k : Fin r), ∀ u ∈ P.V, (u : F) - 1 ∈ P.𝔞 → ∀ b : Fˣ,
  rootCorootPowerDefect e hq he hc hk (Fin.castSucc_lt_succ (i := k)).ne u b = 1)

include hD in
/-- The lift of a simple root element with integral parameter preserves the Iwahori products:
its entry is cleared against the opposite root by the exact rank-one exchange formula. -/
theorem simpleRoot_mem_stabilizer (k : Fin r) {v : F} (hv : v ∈ P.O) :
    transvectionPowerLift e hq (Fin.castSucc_lt_succ (i := k)).ne v ∈
      iwahoriStabilizer e hq he hc hk P hV := by
  rintro x ⟨a, τ, b, rfl⟩
  have hij : k.castSucc < k.succ := Fin.castSucc_lt_succ
  let L := iwahoriLowerLift e hq he hc hk P
  let T := integralTorusLift e hq he hc hk hV
  let U := iwahoriUpperLift e hq he hc hk P
  let x := transvectionPowerLift e hq hij.ne
  let y := transvectionPowerLift e hq hij.ne'
  let c : F := a.val k.succ k.castSucc
  have hc𝔞 : c ∈ P.𝔞 := a.property.2.2 _ _ hij
  let yc : P.lower (r + 1) :=
    ⟨transvection hij.ne' c, transvection_mem_lowerUnitriangularIn P.le_O P.mul_mem hij hc𝔞⟩
  let yc' : P.lower (r + 1) := ⟨transvection hij.ne' (-c),
    transvection_mem_lowerUnitriangularIn P.le_O P.mul_mem hij (P.𝔞.neg_mem hc𝔞)⟩
  let a' := a * yc'
  have ha : a = a' * yc := by
    apply Subtype.ext
    change a.val = a.val * transvection hij.ne' (-c) * transvection hij.ne' c
    rw [mul_assoc, ← transvection_add, neg_add_cancel,
      Matrix.SpecialLinearGroup.transvection_coeff_zero, mul_one]
  have ha'0 : a'.val k.succ k.castSucc = 0 := by
    change ((a.val : Matrix (Fin (r + 1)) (Fin (r + 1)) F) *
      Matrix.transvection k.succ k.castSucc (-c)) k.succ k.castSucc = 0
    rw [Matrix.mul_transvection_apply_same]
    change c + -c * a.val k.succ k.succ = 0
    rw [a.property.2.1]
    ring
  let a'' : P.lower (r + 1) := ⟨transvection hij.ne v * a'.val * transvection hij.ne (-v),
    transvection_conj_mem_lowerUnitriangularIn P.le_O P.mul_mem k hv a'.property ha'0⟩
  have hx : x v * L a' = L a'' * x v := by
    symm
    apply splitLowerHom_mul_eq_mul
    rw [transvectionPowerLift_projects e hq he]
    change transvection hij.ne v * a'.val * transvection hij.ne (-v) * transvection hij.ne v =
      transvection hij.ne v * a'.val
    rw [mul_assoc _ (transvection hij.ne (-v)), ← transvection_add, neg_add_cancel,
      Matrix.SpecialLinearGroup.transvection_coeff_zero, mul_one]
  have hy : L yc = y c := iwahoriLowerLift_transvection e hq he hc hk P hij hc𝔞
  have hstart : x v * (L a * T τ * U b) = L a'' * (x v * y c) * (T τ * U b) := by
    rw [ha, map_mul, hy]
    calc
      x v * (L a' * y c * T τ * U b) = (x v * L a') * y c * (T τ * U b) := by group
      _ = _ := by rw [hx]; group
  change IsIwahoriProduct e hq he hc hk P hV (x v * (L a * T τ * U b))
  rw [hstart]
  by_cases hc0 : c = 0
  · obtain ⟨b', hb'⟩ := transvectionPowerLift_mul_torus_upper e hq he hc hk P hV hij hv τ b
    refine ⟨a'', τ, b', ?_⟩
    have hy0 : y c = 1 := by
      rw [hc0]
      exact transvectionPowerLift_zero e hq he hc hk hij.ne'
    rw [hy0, mul_one, mul_assoc, hb', ← mul_assoc]
  · have hcv : c * v ∈ P.𝔞 := by
      rw [mul_comm]
      exact P.mul_mem v hv c hc𝔞
    obtain ⟨u, hu, hu1⟩ := P.one_add_mem _ hcv
    let cu : Fˣ := Units.mk0 c hc0
    have hswap := transvectionPowerLift_swap e hq he hc hk hij.ne v cu u
      (by rw [Units.val_mk0]; exact hu1)
    have hd := hD k u hu (by rw [hu1, add_sub_cancel_left]; exact hcv) cu⁻¹
    rw [hd, OneMemClass.coe_one, inv_one, one_mul, Units.val_mk0] at hswap
    have hh : rootCorootPowerLift e hq hij.ne u = T (Pi.mulSingle k ⟨u, hu⟩) :=
      (integralTorusLift_mulSingle e hq he hc hk hV k ⟨u, hu⟩).symm
    have hvu : v / u ∈ P.O := by
      rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val]
      exact P.O.mul_mem hv (P.integral u hu).2
    have hcu : c / u ∈ P.𝔞 := by
      rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val, mul_comm]
      exact P.mul_mem _ (P.integral u hu).2 c hc𝔞
    obtain ⟨b', hb'⟩ := transvectionPowerLift_mul_torus_upper e hq he hc hk P hV hij hvu τ b
    let ycu : P.lower (r + 1) :=
      ⟨transvection hij.ne' (c / u), transvection_mem_lowerUnitriangularIn P.le_O P.mul_mem hij hcu⟩
    have hycu : L ycu = y (c / u) := iwahoriLowerLift_transvection e hq he hc hk P hij hcu
    refine ⟨a'' * ycu, Pi.mulSingle k ⟨u, hu⟩ * τ, b', ?_⟩
    have hswap' : x v * y c = y (c / u) * T (Pi.mulSingle k ⟨u, hu⟩) * x (v / u) := by
      rw [← hh]
      exact hswap
    have hb'' : x (v / u) * (T τ * U b) = T τ * U b' := hb'
    rw [hswap', map_mul, map_mul, hycu]
    simp only [mul_assoc]
    rw [hb'']

/-- The upper unipotent matrices whose canonical lift preserves the Iwahori products. -/
private def upperStabilizer : Submonoid (SpecialLinearGroup (Fin (r + 1)) F) :=
  ((iwahoriStabilizer e hq he hc hk P hV).comap (splitUpperHom e hq he hc hk)).map
    (slUpperUnipotent (r + 1) F).subtype

include hD in
private theorem transvection_mem_upperStabilizer (d : ℕ) :
    ∀ (i j : Fin (r + 1)) (hij : i < j), (j : ℕ) = i + d + 1 → ∀ v ∈ P.O,
      transvection hij.ne v ∈ upperStabilizer e hq he hc hk P hV := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro i j hij hd v hv
  rcases Nat.eq_zero_or_pos d with rfl | hpos
  · obtain ⟨k, hk⟩ : ∃ k : Fin r, k.castSucc = i ∧ k.succ = j :=
      ⟨⟨i, by omega⟩, Fin.ext rfl, Fin.ext (by simp; omega)⟩
    obtain ⟨rfl, rfl⟩ := hk
    refine ⟨upperRootHom hij (Multiplicative.ofAdd v), ?_, rfl⟩
    change splitUpperHom e hq he hc hk (upperRootHom hij (Multiplicative.ofAdd v)) ∈
      iwahoriStabilizer e hq he hc hk P hV
    rw [splitUpperHom_upperRootHom]
    exact simpleRoot_mem_stabilizer e hq he hc hk P hV hD k hv
  · let l : Fin (r + 1) := ⟨i + 1, by omega⟩
    have hil : i < l := Fin.lt_def.mpr (by simp [l])
    have hlj : l < j := Fin.lt_def.mpr (by simp [l]; omega)
    have hcomm := transvection_commutator_consecutive i l j hil.ne hlj.ne hij.ne v 1
    rw [mul_one, commutatorElement_def, Matrix.SpecialLinearGroup.transvection_inv,
      Matrix.SpecialLinearGroup.transvection_inv] at hcomm
    rw [← hcomm]
    have h1 := ih 0 hpos i l hil (by simp [l])
    have h2 := ih (d - 1) (by omega) l j hlj (by simp [l]; omega)
    let S := upperStabilizer e hq he hc hk P hV
    exact S.mul_mem (S.mul_mem (S.mul_mem (h1 v hv) (h2 1 P.O.one_mem))
      (h1 (-v) (P.O.neg_mem hv))) (h2 (-1) (P.O.neg_mem P.O.one_mem))

include hD in
theorem iwahoriUpperLift_mem_stabilizer (b : P.upper (r + 1)) :
    iwahoriUpperLift e hq he hc hk P b ∈ iwahoriStabilizer e hq he hc hk P hV := by
  have hb := (mem_slUpperUnipotent_iff b.val).mp b.property.1
  have hbO (i j : Fin (r + 1)) (_ : i < j) : b.val i j ∈ P.O :=
    ((GeneralLinearGroup.mem_integralSubgroup (Fin (r + 1)) P.O _).mp b.property.2).1 i j
  have hmem := upperUnitriangular_mem_of_roots P.O.toAddSubgroup
    (upperStabilizer e hq he hc hk P hV)
    (fun i j hij t ht => by
      have := Fin.lt_def.mp hij
      exact transvection_mem_upperStabilizer e hq he hc hk P hV hD (j - i - 1) i j hij
        (by omega) t ht)
    b.val hb.1 hb.2 hbO
  obtain ⟨x, hx, hxb⟩ := Submonoid.mem_map.mp hmem
  have hbx : Subgroup.inclusion inf_le_left b = x := Subtype.ext hxb.symm
  change splitUpperHom e hq he hc hk (Subgroup.inclusion inf_le_left b) ∈ _
  rw [hbx]
  exact hx

/-- The lifted Iwahori-type subgroup `ℓ(L) · T(V) · u(U)`. -/
def liftedIwahori : Subgroup W where
  carrier := {w | IsIwahoriProduct e hq he hc hk P hV w}
  one_mem' := isIwahoriProduct_one e hq he hc hk P hV
  mul_mem' := by
    rintro x y ⟨a, τ, b, rfl⟩ hy
    rw [mul_assoc, mul_assoc]
    exact iwahoriLowerLift_mem_stabilizer e hq he hc hk P hV a _
      (integralTorusLift_mem_stabilizer e hq he hc hk P hV τ _
        (iwahoriUpperLift_mem_stabilizer e hq he hc hk P hV hD b y hy))
  inv_mem' := by
    rintro x ⟨a, τ, b, rfl⟩
    have h := iwahoriUpperLift_mem_stabilizer e hq he hc hk P hV hD b⁻¹ _
      (integralTorusLift_mem_stabilizer e hq he hc hk P hV τ⁻¹ _
        (iwahoriLowerLift_mem_stabilizer e hq he hc hk P hV a⁻¹ 1
          (isIwahoriProduct_one e hq he hc hk P hV)))
    change IsIwahoriProduct e hq he hc hk P hV _
    simpa only [map_inv, mul_one, mul_inv_rev, mul_assoc] using h

theorem mem_liftedIwahori {w : W} : w ∈ liftedIwahori e hq he hc hk P hV hD ↔
    IsIwahoriProduct e hq he hc hk P hV w :=
  Iff.rfl

/-- The projection is injective on the lifted Iwahori-type subgroup. -/
theorem eq_one_of_mem_liftedIwahori {w : W} (hw : w ∈ liftedIwahori e hq he hc hk P hV hD)
    (h1 : q w = 1) : w = 1 := by
  obtain ⟨a, τ, b, rfl⟩ := hw
  let t := q (integralTorusLift e hq he hc hk hV τ)
  have hprod : a.val * t * b.val = 1 := by
    rw [map_mul, map_mul, iwahoriLowerLift_projects, iwahoriUpperLift_projects] at h1
    exact h1
  have htb : t * b.val = (a⁻¹).val := by
    rw [Subgroup.coe_inv]
    exact eq_inv_of_mul_eq_one_right (by rw [← mul_assoc]; exact hprod)
  have htm : (t : Matrix (Fin (r + 1)) (Fin (r + 1)) F) =
      Matrix.diagonal fun i => (torusEntries P τ i : F) :=
    congrArg Units.val (toGL_integralTorusLift_eq e hq he hc hk P hV τ)
  have hbu := (mem_slUpperUnipotent_iff b.val).mp b.property.1
  have hai := (a⁻¹).property
  -- The diagonal entries of the torus part are `1`.
  have hd (i : Fin (r + 1)) : (torusEntries P τ i : F) = 1 := by
    have h := congrArg (fun g : SpecialLinearGroup (Fin (r + 1)) F => g i i) htb
    simp only [Matrix.SpecialLinearGroup.coe_mul, htm, Matrix.diagonal_mul] at h
    rw [hbu.2 i, mul_one, hai.2.1 i] at h
    exact h
  have ht1 : t = 1 := by
    apply Subtype.ext
    rw [htm]
    change Matrix.diagonal _ = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F)
    rw [← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext hd)
  -- The upper part is lower unitriangular as well, hence trivial.
  rw [ht1, one_mul] at htb
  have hb1 : b = 1 := by
    apply Subtype.ext
    ext i j
    rw [htb]
    change (a⁻¹).val i j = (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) F) i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hai.1 i j hij, Matrix.one_apply_ne hij.ne]
    · rw [hai.2.1 i, Matrix.one_apply_eq]
    · rw [← htb, hbu.1 i j hji, Matrix.one_apply_ne hji.ne']
  have ha1 : a = 1 := by
    rw [hb1, OneMemClass.coe_one] at htb
    exact inv_eq_one.mp (Subtype.ext htb.symm)
  -- The torus parameters are trivial.
  have hτ : τ = 1 := by
    have h := integralTorusLift_projects e hq he hc hk hV τ
    change t = _ at h
    rw [ht1] at h
    have h' : slDiagonalCorootEquiv r F (unitParameters P.V r τ) = 1 := Subtype.ext h.symm
    rw [MulEquiv.map_eq_one_iff] at h'
    funext i
    exact Subtype.ext (congrFun h' i)
  rw [ha1, hb1, hτ, map_one, map_one, map_one, mul_one, mul_one]

end Langlands.KazhdanPatterson
