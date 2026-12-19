import Langlands.GroupScheme.SolvableFiniteOrderStableMaximalTorusStatement
import Langlands.GroupScheme.Torus.FiniteOrderDiagonalizableAction
import Langlands.GroupScheme.Unipotent.DiagonalizableUnipotentCocycle
import Langlands.GroupScheme.Unipotent.PowerBijectiveProof
import Langlands.GroupScheme.Absolute.RationalPointClosureSolvable
import Langlands.GroupScheme.Torus.ExistenceProof
import Langlands.GroupScheme.Torus.MaximalTransport
import Langlands.GroupScheme.Absolute.SolvableMaximalTorusSemidirectProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.Absolute.SolvableTorusNormalizer
import Langlands.GroupScheme.Absolute.SolvableUnipotentFactorizationOfQuotient
import Langlands.GroupScheme.SchemeActionRationalPoints
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.InnerAutomorphismHom
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.Rational.Characters
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # A finite-order automorphism of a connected solvable group stabilizes a maximal torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace SolvableFiniteOrderStableMaximalTorus

/-! ### Twisted norms in a group -/

section TwistedNorm

variable {G : Type*} [Group G] (P : ℕ → G →* G)

/-- The twisted norm `x · P₁(x) ⋯ P_{n-1}(x)`, defined by `N₀ = 1` and
`N_{n+1} = x · P₁(N_n)`. -/
def twistedNorm (x : G) : ℕ → G
  | 0 => 1
  | n + 1 => x * P 1 (twistedNorm x n)

@[simp]
theorem twistedNorm_zero (x : G) : twistedNorm P x 0 = 1 := rfl

theorem twistedNorm_succ (x : G) (n : ℕ) :
    twistedNorm P x (n + 1) = x * P 1 (twistedNorm P x n) := rfl

variable {P}

theorem twistedNorm_add (hP0 : ∀ y, P 0 y = y) (hPadd : ∀ a b y, P (a + b) y = P a (P b y))
    (x : G) (a b : ℕ) :
    twistedNorm P x (a + b) = twistedNorm P x a * P a (twistedNorm P x b) := by
  induction a with
  | zero => simp [hP0]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by omega, twistedNorm_succ, ih, map_mul, twistedNorm_succ,
      mul_assoc, ← hPadd, add_comm 1 a]

theorem twistedNorm_succ' (hP0 : ∀ y, P 0 y = y) (hPadd : ∀ a b y, P (a + b) y = P a (P b y))
    (x : G) (n : ℕ) : twistedNorm P x (n + 1) = twistedNorm P x n * P n x := by
  rw [twistedNorm_add hP0 hPadd, twistedNorm_succ, twistedNorm_zero, map_one, mul_one]

theorem twistedNorm_add_period (hP0 : ∀ y, P 0 y = y)
    (hPadd : ∀ a b y, P (a + b) y = P a (P b y)) {x : G} {m : ℕ}
    (hx : twistedNorm P x m = 1) (n : ℕ) :
    twistedNorm P x (n + m) = twistedNorm P x n := by
  rw [twistedNorm_add hP0 hPadd, hx, map_one, mul_one]

theorem twistedNorm_mod (hP0 : ∀ y, P 0 y = y)
    (hPadd : ∀ a b y, P (a + b) y = P a (P b y)) {x : G} {m : ℕ}
    (hx : twistedNorm P x m = 1) (n : ℕ) :
    twistedNorm P x (n % m) = twistedNorm P x n := by
  conv_rhs => rw [← Nat.mod_add_div n m]
  generalize n / m = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← add_assoc, twistedNorm_add_period hP0 hPadd hx, ih]

/-- The twisted norm of `x` over a full period commutes with `x` up to the twist. -/
theorem mul_twistedNorm_period (hP0 : ∀ y, P 0 y = y)
    (hPadd : ∀ a b y, P (a + b) y = P a (P b y)) {m : ℕ} (hPm : ∀ y, P m y = y) (x : G) :
    x * P 1 (twistedNorm P x m) = twistedNorm P x m * x := by
  rw [← twistedNorm_succ, twistedNorm_succ' hP0 hPadd, hPm]

/-- Correcting `a` by a root `r` of its twisted norm that is fixed by the twisted action
`y ↦ a · P₁(y) · a⁻¹` gives an element of twisted norm `r⁻ⁿ · N_n(a)`. -/
theorem twistedNorm_inv_mul {a r : G} (hr : a * P 1 r * a⁻¹ = r) (n : ℕ) :
    twistedNorm P (r⁻¹ * a) n = r⁻¹ ^ n * twistedNorm P a n := by
  have h1 : P 1 r = a⁻¹ * r * a := by
    calc P 1 r = a⁻¹ * (a * P 1 r * a⁻¹) * a := by group
      _ = a⁻¹ * r * a := by rw [hr]
  have hr' : P 1 r⁻¹ = a⁻¹ * r⁻¹ * a := by
    rw [map_inv, h1]
    group
  induction n with
  | zero => simp
  | succ n ih =>
    rw [twistedNorm_succ, ih, map_mul, map_pow, hr', twistedNorm_succ]
    have : (a⁻¹ * r⁻¹ * a) ^ n = a⁻¹ * r⁻¹ ^ n * a := by
      simpa using conj_pow (a := a⁻¹) (b := r⁻¹) (i := n)
    rw [this]
    group

/-- If `m`-th powers are injective, a root `r` of the full twisted norm of `a` is fixed by the
twisted action, and `r⁻¹ · a` has trivial twisted norm. -/
theorem twistedNorm_inv_mul_eq_one (hP0 : ∀ y, P 0 y = y)
    (hPadd : ∀ a b y, P (a + b) y = P a (P b y)) {m : ℕ} (hPm : ∀ y, P m y = y)
    (hinj : Function.Injective fun y : G => y ^ m) {a r : G} (hr : r ^ m = twistedNorm P a m) :
    a * P 1 r * a⁻¹ = r ∧ twistedNorm P (r⁻¹ * a) m = 1 := by
  have hfix : a * P 1 r * a⁻¹ = r := by
    apply hinj
    simp only
    rw [conj_pow, ← map_pow, hr, mul_twistedNorm_period hP0 hPadd hPm, mul_inv_cancel_right]
  refine ⟨hfix, ?_⟩
  rw [twistedNorm_inv_mul hfix, inv_pow, hr, inv_mul_cancel]

end TwistedNorm

/-- A homomorphism intertwining the first twisting maps carries twisted norms to twisted
norms. -/
theorem map_twistedNorm {G₁ G₂ : Type*} [Group G₁] [Group G₂] (P : ℕ → G₁ →* G₁)
    (Q : ℕ → G₂ →* G₂) (f : G₁ →* G₂) (hf : ∀ y, f (P 1 y) = Q 1 (f y)) (x : G₁) (n : ℕ) :
    f (twistedNorm P x n) = twistedNorm Q (f x) n := by
  induction n with
  | zero => simp only [twistedNorm_zero, map_one]
  | succ n ih => rw [twistedNorm_succ, twistedNorm_succ, map_mul, hf, ih]

/-! ### The cocycle of an element of trivial twisted norm -/

section Cocycle

open FiniteOrderAction MonoidalCategory CartesianMonoidalCategory

variable {K : Type u} [Field K] {m : ℕ} [NeZero m] {ζ : K}
  {U : GroupScheme (Spec (CommRingCat.of K))}

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

/-- The `n`-th power of an automorphism acting on the `K`-points. -/
def powPoints (α : Aut U) (n : ℕ) : (pt ⟶ U.X) →* (pt ⟶ U.X) :=
  MonoidHom.mk' (fun x => x ≫ powHom α n) (fun x y => mul_powHom α n x y)

theorem powPoints_apply (α : Aut U) (n : ℕ) (x : pt ⟶ U.X) :
    powPoints α n x = x ≫ powHom α n := rfl

theorem powPoints_zero (α : Aut U) (y : pt ⟶ U.X) : powPoints α 0 y = y := by
  rw [powPoints_apply, powHom_zero, Category.comp_id]

theorem powPoints_add (α : Aut U) (a b : ℕ) (y : pt ⟶ U.X) :
    powPoints α (a + b) y = powPoints α a (powPoints α b y) := by
  simp only [powPoints_apply, powHom_add, Category.assoc]

omit [NeZero m] in
theorem powPoints_period (α : Aut U) (hα : α ^ m = 1) (y : pt ⟶ U.X) :
    powPoints α m y = y := by
  rw [powPoints_apply, ← powHom_mod α hα, Nat.mod_self, powHom_zero, Category.comp_id]

theorem constantPoint_comp {V : Over (Spec (CommRingCat.of K))} (x : pt ⟶ U.X)
    (f : U.X ⟶ U.X) : U.constantPoint (x ≫ f) V = U.constantPoint x V ≫ f := by
  simp only [GroupScheme.constantPoint, Category.assoc]

/-- The morphism `D(ZMod m) ⟶ U` sending a point of label `i` to the twisted norm
`N_i(e) = e · α(e) ⋯ α^{i-1}(e)`. -/
def normMap (hζ : IsPrimitiveRoot ζ m) (α : Aut U) (e : pt ⟶ U.X) :
    (rootsGroup K m).X ⟶ U.X :=
  ConstantFinite.glue (pointLabel hζ (𝟙 (rootsGroup K m).X))
    (fun i => U.constantPoint (twistedNorm (powPoints α) e i.val) _)

theorem comp_normMap_of_label (hζ : IsPrimitiveRoot ζ m) (α : Aut U) (e : pt ⟶ U.X)
    {V : Over (Spec (CommRingCat.of K))}
    (h : V ⟶ (rootsGroup K m).X) {i : ZMod m} (hh : ∀ x, pointLabel hζ h x = i) :
    h ≫ normMap hζ α e = U.constantPoint (twistedNorm (powPoints α) e i.val) V := by
  rw [normMap, ConstantFinite.comp_glue_of_eq _ _ h i, constantPoint_naturality]
  rw [comap_eq_const_iff]
  intro x
  rw [← pointLabel_comp, Category.comp_id]
  exact hh x

/-- An element `e` of trivial twisted norm defines a cocycle of `D(ZMod m)` in `U`. -/
def normCocycle (hζ : IsPrimitiveRoot ζ m) {α : Aut U} {e : pt ⟶ U.X} (hα : α ^ m = 1)
    (he : twistedNorm (powPoints α) e m = 1) :
    (rootsAction K m hζ α hα).Cocycle pt where
  hom := snd _ _ ≫ normMap hζ α e
  one {V} b := by
    rw [lift_snd_assoc, comp_normMap_of_label hζ α e 1 (i := 0) (pointLabel_one hζ),
      ZMod.val_zero, twistedNorm_zero, GroupScheme.constantPoint_one]
  mul {V} b h h' := by
    rw [lift_snd_assoc, lift_snd_assoc, lift_snd_assoc, rootsAction_act]
    have hP0 := powPoints_zero α
    have hPadd := powPoints_add α
    apply ConstantFinite.hom_ext_of_const (pointLabel hζ h)
    intro W f i hf
    rw [comap_eq_const_iff] at hf
    apply ConstantFinite.hom_ext_of_const ((pointLabel hζ h').comap f.left.base.hom)
    intro W' f' i' hf'
    rw [comap_eq_const_iff] at hf'
    have hfi : ∀ x, pointLabel hζ ((f' ≫ f) ≫ h) x = i := fun x => by
      rw [pointLabel_comp]
      exact hf _
    have hfi' : ∀ x, pointLabel hζ ((f' ≫ f) ≫ h') x = i' := fun x => by
      rw [pointLabel_comp]
      exact hf' _
    have hfii : ∀ x, pointLabel hζ ((f' ≫ f) ≫ (h * h')) x = i + i' := fun x => by
      rw [MonObj.comp_mul, pointLabel_mul, hfi, hfi']
    have e2 : ((f' ≫ f) ≫ h) ≫ normMap hζ α e =
        U.constantPoint (twistedNorm (powPoints α) e i.val) W' :=
      comp_normMap_of_label hζ α e _ hfi
    have e3 : (f' ≫ f) ≫ actPoints hζ α V h (h' ≫ normMap hζ α e) =
        U.constantPoint (twistedNorm (powPoints α) e i'.val ≫ powHom α i.val) W' := by
      rw [comp_actPoints_of_label hζ α h _ (f' ≫ f) (fun x => hf _), ← Category.assoc,
        ← Category.assoc, comp_normMap_of_label hζ α e _ hfi', ← constantPoint_comp]
    rw [← Category.assoc f', ← Category.assoc, comp_normMap_of_label hζ α e _ hfii,
      ← Category.assoc f' f, MonObj.comp_mul, ← Category.assoc (f' ≫ f) h, e2, e3,
      ← constantPoint_mul, ← powPoints_apply, ZMod.val_add,
      twistedNorm_mod hP0 hPadd he, twistedNorm_add hP0 hPadd]

/-- Evaluated at the root `ζ`, the cocycle of `e` is `e`. -/
theorem normCocycle_eval_zeta (hζ : IsPrimitiveRoot ζ m) {α : Aut U} {e : pt ⟶ U.X}
    (hα : α ^ m = 1) (he : twistedNorm (powPoints α) e m = 1) :
    (normCocycle hζ hα he).eval (𝟙 pt) (zetaPoint hζ pt) = e := by
  have hP0 := powPoints_zero α
  have hPadd := powPoints_add α
  simp only [AutomorphicAction.Cocycle.eval, normCocycle]
  rw [lift_snd_assoc, comp_normMap_of_label hζ α e _ (i := 1) (pointLabel_zetaPoint hζ pt),
    ZMod.val_one_eq_one_mod, twistedNorm_mod hP0 hPadd he, twistedNorm_succ, twistedNorm_zero,
    map_one, mul_one]
  exact U.constantPoint_self e

/-- In a smooth affine unipotent group over an algebraically closed field of characteristic
zero, an element of trivial twisted norm for an automorphism of order dividing `m` is a
twisted coboundary `v · α(v)⁻¹`. -/
theorem exists_eq_mul_powPoints_inv [IsAlgClosed K] [CharZero K] (hζ : IsPrimitiveRoot ζ m)
    [Smooth U.X.hom] [IsAffineHom U.X.hom] (hU : IsUnipotent U) {α : Aut U} (hα : α ^ m = 1)
    {e : pt ⟶ U.X} (he : twistedNorm (powPoints α) e m = 1) :
    ∃ v : pt ⟶ U.X, e = v * powPoints α 1 v⁻¹ := by
  obtain ⟨v, hv⟩ := diagonalizableUnipotentCocycle.exists_coboundary_of_smooth
    (ULift.{u} (ZMod m)) (Or.inr ‹CharZero K›) U hU (rootsAction K m hζ α hα)
    (normCocycle hζ hα he)
  refine ⟨v, ?_⟩
  have h := congrArg (fun c => c.eval (𝟙 pt) (zetaPoint hζ pt)) hv
  rw [normCocycle_eval_zeta, AutomorphicAction.eval_coboundary, Category.id_comp,
    rootsAction_act] at h
  rw [h]
  congr 1
  rw [← Category.id_comp (actPoints hζ α _ _ _),
    comp_actPoints_of_label hζ α _ _ (𝟙 pt) (i := 1) (fun x => pointLabel_zetaPoint hζ pt x),
    Category.id_comp, powPoints_apply, ZMod.val_one_eq_one_mod, powHom_mod α hα]

/-- In a unipotent group over an algebraically closed field of characteristic zero, taking
`m`-th powers is a bijection on the `K`-points. -/
theorem pow_bijective [IsAlgClosed K] [CharZero K] [IsAffineHom U.X.hom]
    [LocallyOfFiniteType U.X.hom] (hU : IsUnipotent U) :
    Function.Bijective (fun x : pt ⟶ U.X => x ^ m) := by
  have hb := unipotentPowerBijective K U hU (m : ℤ) (by
    rw [Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr (NeZero.ne m))
  let i : Over.mk (toAlgebraicClosure K) ≅ pt :=
    Over.isoMk (asIso (toAlgebraicClosure K)) (by simp)
  let φ := pointsMulEquivOfIso i U.X
  have h : (fun x : pt ⟶ U.X => x ^ m) = φ.symm ∘ (fun y => y ^ (m : ℤ)) ∘ φ := by
    funext x
    simp only [Function.comp_apply, zpow_natCast]
    rw [← map_pow, MulEquiv.symm_apply_apply]
  rw [h]
  exact φ.symm.bijective.comp (hb.comp φ.bijective)

end Cocycle

/-! ### Restriction, normalizers and centralizers -/

section Assembly

open FiniteOrderAction

variable {K : Type u} [Field K]

local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of K)))

/-- A homomorphism of group schemes whose underlying morphism is a monomorphism can be
cancelled on the right. -/
theorem cancel_of_mono {S : Scheme.{u}} {X Y Z : GroupScheme S} (f : Y ⟶ Z)
    (hf : Mono f.hom.hom) {a b : X ⟶ Y} (h : a ≫ f = b ≫ f) : a = b := by
  have h' : a.hom.hom ≫ f.hom.hom = b.hom.hom ≫ f.hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, h]
  have h'' : a.hom.hom = b.hom.hom := (cancel_mono f.hom.hom).mp h'
  exact hom_ext_points fun T x => by rw [h'']

/-- An automorphism `α` of `H` such that every automorphism carries the closed subgroup `u` into
itself restricts to an automorphism of the source of `u`, whose order divides that of `α`. -/
theorem exists_restrict {H U : GroupScheme (Spec (CommRingCat.of K))} (u : U ⟶ H)
    (hu : IsClosedSubgroup u) (α : Aut H)
    (hle : ∀ f : H ≅ H, SubgroupFunctor.range (u ≫ f.hom) ≤ SubgroupFunctor.range u)
    {m : ℕ} (hαm : α ^ m = 1) :
    ∃ αU : Aut U, αU.asIso.hom ≫ u = u ≫ α.asIso.hom ∧ αU ^ m = 1 := by
  have : IsClosedImmersion u.hom.hom.left := hu
  have hrep : (SubgroupFunctor.range u).IsRepresentedBy u := ⟨Over.mono_of_mono_left _, rfl⟩
  have hmono : Mono u.hom.hom := hrep.1
  let a : U ⟶ U := hrep.liftOfLE (u ≫ α.asIso.hom) (hle α.asIso)
  let b : U ⟶ U := hrep.liftOfLE (u ≫ α.asIso.inv) (hle α.asIso.symm)
  have ha : a ≫ u = u ≫ α.asIso.hom := hrep.liftOfLE_comp _ _
  have hb : b ≫ u = u ≫ α.asIso.inv := hrep.liftOfLE_comp _ _
  let eU : U ≅ U :=
    { hom := a
      inv := b
      hom_inv_id := cancel_of_mono u hmono (by
        rw [Category.assoc, hb, ← Category.assoc, ha, Category.assoc, Iso.hom_inv_id,
          Category.comp_id, Category.id_comp])
      inv_hom_id := cancel_of_mono u hmono (by
        rw [Category.assoc, ha, ← Category.assoc, hb, Category.assoc, Iso.inv_hom_id,
          Category.comp_id, Category.id_comp]) }
  let αU : Aut U := Aut.of eU
  have hαU : αU.asIso.hom ≫ u = u ≫ α.asIso.hom := ha
  have hpow : ∀ n : ℕ, (αU ^ n).asIso.hom ≫ u = u ≫ (α ^ n).asIso.hom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Aut.mul_asIso, Aut.mul_asIso, Iso.trans_hom, Iso.trans_hom,
        Category.assoc, ih, ← Category.assoc, hαU, Category.assoc]
  refine ⟨αU, hαU, ?_⟩
  apply Aut.ext
  apply Iso.ext
  apply cancel_of_mono u hmono
  rw [hpow m, hαm]
  simp

/-- If conjugation by `x` after `α` maps the torus `i` to itself, then so does conjugation by
the twisted norm `x · α(x) ⋯ α^{n-1}(x)` after `α ^ n`. -/
theorem exists_twistedNorm_normalizing {T : CommGroupScheme (Spec (CommRingCat.of K))}
    {G : GroupScheme (Spec (CommRingCat.of K))} (i : T.toGrp ⟶ G) (α : Aut G)
    (x : pt ⟶ G.X) (φ : T ≅ T)
    (h : (i ≫ α.asIso.hom) ≫ (G.innerIso x).hom = CommGroupScheme.groupHom φ.hom ≫ i)
    (n : ℕ) : ∃ ψ : T ≅ T, i ≫ (α ^ n).asIso.hom ≫
      (G.innerIso (twistedNorm (powPoints α) x n)).hom = CommGroupScheme.groupHom ψ.hom ≫ i := by
  induction n with
  | zero =>
    refine ⟨Iso.refl T, ?_⟩
    rw [twistedNorm_zero, innerIso_one_hom]
    simp
    rfl
  | succ n ih =>
    obtain ⟨ψ, hψ⟩ := ih
    refine ⟨ψ ≪≫ φ, ?_⟩
    rw [twistedNorm_succ, innerIso_mul_hom, powPoints_apply, powHom_one, pow_succ',
      Aut.mul_asIso, Iso.trans_hom]
    simp only [Category.assoc]
    rw [← Category.assoc α.asIso.hom, ← innerIso_hom_comp, Category.assoc,
      ← Category.assoc (α ^ n).asIso.hom, ← Category.assoc i, hψ, Category.assoc,
      ← Category.assoc i, h, ← Category.assoc]
    rfl

/-- Let `u` be a normal subgroup in which `m`-th roots are unique. If the `m`-th power of a
point `r` of `u` centralizes the torus `j`, then so does `r`. -/
theorem mem_centralizerPoints_of_pow [IsAlgClosed K]
    {H U : GroupScheme (Spec (CommRingCat.of K))} {T : CommGroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] [IsReduced T.toGrp.X.left] [LocallyOfFiniteType T.toGrp.X.hom]
    (j : T.toGrp ⟶ H) (u : U ⟶ H) (hmono : Mono u.hom.hom)
    (hnorm : (SubgroupFunctor.range u).IsNormal) {m : ℕ}
    (hinj : Function.Injective fun y : pt ⟶ U.X => y ^ m) {r : pt ⟶ U.X}
    (hc : rationalPoints.map u (r ^ m) ∈ centralizerPoints j) :
    rationalPoints.map u r ∈ centralizerPoints j := by
  have hι : Function.Injective (rationalPoints.map u) :=
    fun x y hxy => (cancel_mono u.hom.hom).mp hxy
  rw [mem_centralizerPoints] at hc ⊢
  have key : ∀ z : pt ⟶ T.toGrp.X,
      z ≫ j.hom.hom ≫ (H.innerIso (rationalPoints.map u r)).hom.hom.hom = z ≫ j.hom.hom := by
    intro z
    have hcz := congrArg (fun f => z ≫ f.hom.hom) hc
    simp only [Grp.comp_hom_hom] at hcz
    rw [← Category.assoc, comp_innerIso_hom, H.constantPoint_self] at hcz ⊢
    obtain ⟨r', hr'⟩ := SubgroupFunctor.mem_range.mp
      (hnorm pt (z ≫ j.hom.hom) (rationalPoints.map u r) trivial ⟨r, rfl⟩)
    have hr'' : rationalPoints.map u r' =
        (z ≫ j.hom.hom) * rationalPoints.map u r * (z ≫ j.hom.hom)⁻¹ := hr'
    have hcomm : (z ≫ j.hom.hom) * rationalPoints.map u (r ^ m) * (z ≫ j.hom.hom)⁻¹ =
        rationalPoints.map u (r ^ m) :=
      mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp hcz).symm
    have hpow : r' ^ m = r ^ m := hι (by
      rw [map_pow, map_pow, hr'', conj_pow, ← map_pow, hcomm])
    have hrr : r' = r := hinj hpow
    rw [hrr] at hr''
    exact mul_inv_eq_iff_eq_mul.mpr (mul_inv_eq_iff_eq_mul.mp hr''.symm).symm
  have h' : (j ≫ (H.innerIso (rationalPoints.map u r)).hom).hom.hom = j.hom.hom := by
    rw [Grp.comp_hom_hom]
    apply hom_ext_rationalPoints
    intro z
    exact key z
  exact hom_ext_points fun V x => by rw [h']

end Assembly

end SolvableFiniteOrderStableMaximalTorus

open SolvableFiniteOrderStableMaximalTorus FiniteOrderAction in
/-- **A finite-order automorphism of a connected solvable group stabilizes a maximal torus**
(R. Steinberg, *Endomorphisms of linear algebraic groups*, 7.6, in characteristic zero). -/
theorem solvableFiniteOrderStableMaximalTorus :
    SolvableFiniteOrderStableMaximalTorusStatement.{u} := by
  intro K _ _ _ H _ _ _ hsolv α m hm hαm
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (m : K) := ⟨Nat.cast_ne_zero.mpr hm.ne'⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K m
  obtain ⟨T₀, j₀, hj₀⟩ := TorusExistence.exists_isMaximalTorus H
  obtain ⟨U, u, hu, hUs, hUc, hU, hnorm, hmax, hiso⟩ :=
    solvableMaximalTorusSemidirect K H hsolv T₀ j₀ hj₀
  have : IsClosedImmersion u.hom.hom.left := hu
  have hmono : Mono u.hom.hom := Over.mono_of_mono_left _
  have : Smooth U.X.hom := hUs
  have : IsAffineHom U.X.hom := by
    have h : IsAffineHom (u.hom.hom.left ≫ H.X.hom) := inferInstance
    simpa only [Over.w] using h
  have : Smooth T₀.toGrp.X.hom := hj₀.1.smooth
  have : IsReduced T₀.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
      K T₀.toGrp.X.left T₀.toGrp.X.hom
  -- The automorphism `α` restricts to the unipotent radical `U`.
  have hcl : ∀ f : H ≅ H, IsClosedSubgroup (u ≫ f.hom) := fun f => by
    have : IsIso f.hom.hom.hom.left :=
      (inferInstance : IsIso ((Over.forget _).mapIso ((Grp.forget _).mapIso f)).hom)
    change IsClosedImmersion (u.hom.hom.left ≫ f.hom.hom.hom.left)
    infer_instance
  obtain ⟨αU, hαU, hαUm⟩ :=
    exists_restrict u hu α (fun f => hmax U (u ≫ f.hom) (hcl f) hU) hαm
  have hαU' : αU.asIso.hom.hom.hom ≫ u.hom.hom = u.hom.hom ≫ α.asIso.hom.hom.hom := by
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, hαU]
  have hιP : ∀ y, rationalPoints.map u (powPoints αU 1 y) =
      powPoints α 1 (rationalPoints.map u y) := fun y => by
    rw [rationalPoints.map_apply, rationalPoints.map_apply, powPoints_apply, powPoints_apply,
      powHom_one, powHom_one, Category.assoc, hαU', Category.assoc]
  -- Conjugate `α(T₀)` back to `T₀` by a point of `U`.
  obtain ⟨g, φ, hg⟩ := maximalTorusConjugacy K H T₀ T₀ (j₀ ≫ α.asIso.hom) j₀
    (hj₀.comp_iso α.asIso) hj₀
  obtain ⟨n, t, hnt⟩ := exists_factorization_of_isIso_subgroupMultiplication u j₀ g⁻¹
  have hgdecomp : g = rationalPoints.map j₀ t⁻¹ * rationalPoints.map u n⁻¹ := by
    rw [map_inv, map_inv, ← mul_inv_rev, rationalPoints.map_apply, rationalPoints.map_apply,
      hnt, inv_inv]
  have hy : j₀ ≫ (H.innerIso (rationalPoints.map j₀ t⁻¹)).hom = j₀ := by
    rw [rationalPoints.map_apply, ← innerIso_hom_comp, SplitExistence.innerIso_hom_eq_id_of_comm,
      Category.id_comp]
  have h1 : (j₀ ≫ α.asIso.hom) ≫ (H.innerIso (rationalPoints.map u n⁻¹)).hom =
      CommGroupScheme.groupHom φ.hom ≫ j₀ := by
    rw [← cancel_mono (H.innerIso (rationalPoints.map j₀ t⁻¹)).hom,
      Category.assoc (j₀ ≫ α.asIso.hom), ← innerIso_mul_hom, ← hgdecomp, hg, Category.assoc, hy]
  -- The twisted norm of `n⁻¹` centralizes `T₀`.
  obtain ⟨ψ, hψ⟩ := exists_twistedNorm_normalizing j₀ α (rationalPoints.map u n⁻¹) φ h1 m
  have hc : rationalPoints.map u (twistedNorm (powPoints αU) n⁻¹ m) ∈ centralizerPoints j₀ := by
    apply hj₀.mem_centralizerPoints_of_mem_normalizerPoints_of_isSolvable hsolv
    rw [mem_normalizerPoints]
    refine ⟨ψ, ?_⟩
    rw [IsNormalizingPoint, map_twistedNorm (powPoints αU) (powPoints α) _ hιP, ← hψ, hαm]
    simp
  -- Its `m`-th root `r` centralizes `T₀`, and `e = r⁻¹ n⁻¹` has trivial twisted norm.
  have hbij := pow_bijective (m := m) hU
  obtain ⟨r, hr⟩ := hbij.2 (twistedNorm (powPoints αU) n⁻¹ m)
  obtain ⟨-, he⟩ := twistedNorm_inv_mul_eq_one (powPoints_zero αU) (powPoints_add αU)
    (powPoints_period αU hαUm) hbij.1 hr
  have hrc : rationalPoints.map u r ∈ centralizerPoints j₀ :=
    mem_centralizerPoints_of_pow j₀ u hmono hnorm hbij.1 (by
      have hr' : r ^ m = twistedNorm (powPoints αU) n⁻¹ m := hr
      rw [hr']
      exact hc)
  have h2 : (j₀ ≫ α.asIso.hom) ≫ (H.innerIso (rationalPoints.map u (r⁻¹ * n⁻¹))).hom =
      CommGroupScheme.groupHom φ.hom ≫ j₀ := by
    rw [map_mul, map_inv (rationalPoints.map u) r, innerIso_mul_hom, ← Category.assoc, h1,
      Category.assoc, (mem_centralizerPoints j₀).mp (inv_mem hrc)]
  -- `e` is a twisted coboundary `v · α(v)⁻¹`; conjugating `T₀` by `v⁻¹` gives the torus.
  obtain ⟨v, hv⟩ := exists_eq_mul_powPoints_inv hζ hU hαUm he
  have hA : powPoints α 1 (rationalPoints.map u v⁻¹) =
      rationalPoints.map u v⁻¹ * rationalPoints.map u (r⁻¹ * n⁻¹) := by
    rw [← hιP, ← map_mul, hv, inv_mul_cancel_left]
  refine ⟨T₀, j₀ ≫ (H.innerIso (rationalPoints.map u v⁻¹)).hom, φ.hom, hj₀.comp_iso _, ?_⟩
  rw [Category.assoc, innerIso_hom_comp, ← powHom_one, ← powPoints_apply, hA, innerIso_mul_hom]
  conv_rhs => rw [← Category.assoc, ← Category.assoc, h2]
  rw [Category.assoc]

end Langlands.GroupScheme
