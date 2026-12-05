import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.TorusOperators

/-!
# The torus defect in Matsumoto's extension

In the left group `L` of Matsumoto's set, let `x̃_α(s) = λ(x_α(s))`, let
`ỹ_α(s) = λ_α x̃_α(-s) λ_α⁻¹` (a lift of `x_{-α}(s)`), and form the Weyl and torus words
`w̃_α(a) = x̃_α(a) ỹ_α(-a⁻¹) x̃_α(a)` and `h̃_α(a) = w̃_α(a) w̃_α(-1)`. The rank-one relations
give `w̃_α(a) = λ(h̃(-a) h̃(-1)⁻¹) λ_α` and `h̃_α(a) = λ(h̃(-a) h̃(-1)⁻¹)`, where `h̃` denotes the
lifts of the torus cover. Hence the torus defect `h̃_α(a) h̃_α(b) h̃_α(ab)⁻¹` is the coefficient
`c_α(b, a)⁻¹` of the Steinberg cocycle `c_α` of the cover, by the cocycle identity
`c(a,b) c(ab,-1) c(b,a) = c(a,-1) c(b,-1)` of a Steinberg cocycle.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing

universe u v w

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}

namespace Sset

variable {D : ChevalleyData P b} {K : Type u} [Field K] {A : Type v} [CommGroup A] [Finite J]
  [P.IsReduced] {T : TorusCover.{u, v, w} b K A} (hspan : P.corootSpan ℤ = ⊤)

variable (D T) in
/-- The lift `λ(x_α(s))` of a simple root element. -/
def xL (α : b.support) (s : K) : Equiv.Perm (Sset D T) := lamU T (x_mem_posSub_simple α s)

variable (D T) in
/-- The lift `λ_α λ(x_α(-s)) λ_α⁻¹` of `x_{-α}(s)`. -/
def yL (α : b.support) (s : K) : Equiv.Perm (Sset D T) :=
  lamW T hspan α * xL D T α (-s) * (lamW T hspan α)⁻¹

variable (D T) in
/-- The lifted Weyl word `x̃_α(a) ỹ_α(-a⁻¹) x̃_α(a)`. -/
def weylWordL (α : b.support) (a : Kˣ) : Equiv.Perm (Sset D T) :=
  xL D T α a * yL D T hspan α (-((a⁻¹ : Kˣ) : K)) * xL D T α a

variable (D T) in
/-- The lifted torus word `w̃_α(a) w̃_α(-1)`. -/
def torusWordL (α : b.support) (a : Kˣ) : Equiv.Perm (Sset D T) :=
  weylWordL D T hspan α a * weylWordL D T hspan α (-1)

theorem xL_add (α : b.support) (s s' : K) :
    xL D T α s * xL D T α s' = xL D T α (s + s') := by
  ext1 q
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change D.x α s * (D.x α s' * q.1.1) = D.x α (s + s') * q.1.1
  rw [ChevalleyData.x_add, mul_assoc]

theorem xL_zero (α : b.support) : xL D T α 0 = 1 := by
  ext1 q
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change D.x α 0 * q.1.1 = q.1.1
  rw [ChevalleyData.x_zero, one_mul]

theorem xL_mul_xL_neg (α : b.support) (s : K) : xL D T α s * xL D T α (-s) = 1 := by
  rw [xL_add, add_neg_cancel, xL_zero]

theorem xL_neg_mul_xL (α : b.support) (s : K) : xL D T α (-s) * xL D T α s = 1 := by
  rw [xL_add, neg_add_cancel, xL_zero]

theorem lamW_mul_lamT (α : b.support) (z : T.H) :
    lamW (D := D) T hspan α * lamT T z = lamT T (T.refl α z) * lamW T hspan α :=
  Equiv.ext fun q => lamWFun_lamTFun hspan α z q

theorem lamT_mul_xL (α : b.support) (z : T.H) (s : K) :
    lamT T z * xL D T α s = xL D T α (rootValue P (α : J) (T.proj z) * s) * lamT T z := by
  ext1 q
  apply Subtype.ext
  refine Prod.ext ?_ rfl
  change D.torusHom (T.proj z) * (D.x α s * q.1.1) =
    D.x α (rootValue P (α : J) (T.proj z) * s) * (D.torusHom (T.proj z) * q.1.1)
  rw [show D.x (α : J) (((rootValue P (α : J) (T.proj z) : Kˣ) : K) * s) =
      D.torusHom (T.proj z) * D.x α s * (D.torusHom (T.proj z))⁻¹ from
    (D.torusHom_conj_x _ _ _).symm]
  group

theorem lamT_inv (z : T.H) : (lamT (D := D) T z)⁻¹ = lamT T z⁻¹ := by
  rw [inv_eq_iff_mul_eq_one, ← lamT_mul, mul_inv_cancel]
  ext1 q
  exact lamTFun_one q

theorem rootValue_proj_tl_inv (α : b.support) :
    rootValue P (α : J) (T.proj (T.tl α)⁻¹) = 1 := by
  rw [map_inv, rootValue_inv, TorusCover.tl, T.proj_lift, rootValue_corootChar_self]
  simp

/-- `w̃_α(a) = λ(h̃(-a) h̃(-1)⁻¹) λ_α`. -/
theorem weylWordL_eq (α : b.support) (a : Kˣ) :
    weylWordL D T hspan α a = lamT T (T.lift α (-a) * (T.tl α)⁻¹) * lamW T hspan α := by
  have hR4 := lamW_lamU_lamW (D := D) (T := T) hspan α a⁻¹
  simp only [inv_inv] at hR4
  have hR2 := lamW_mul_self (D := D) (T := T) hspan α
  have hcomm : xL D T α (-(a : K)) * lamT T (T.tl α)⁻¹ =
      lamT T (T.tl α)⁻¹ * xL D T α (-(a : K)) := by
    rw [lamT_mul_xL, rootValue_proj_tl_inv, Units.val_one, one_mul]
  have hrefl : T.refl α (T.tl α)⁻¹ = (T.tl α)⁻¹ := by rw [map_inv, T.refl_tl]
  unfold weylWordL yL
  rw [neg_neg]
  calc xL D T α a * (lamW T hspan α * xL D T α ((a⁻¹ : Kˣ) : K) * (lamW T hspan α)⁻¹) *
        xL D T α a
      = xL D T α a * (lamW T hspan α * xL D T α ((a⁻¹ : Kˣ) : K) * lamW T hspan α) *
          (lamW T hspan α * lamW T hspan α)⁻¹ * xL D T α a := by group
    _ = xL D T α a * (xL D T α (-(a : K)) * lamT T (T.lift α (-a)) * lamW T hspan α *
          xL D T α (-(a : K))) * (lamT T (T.tl α))⁻¹ * xL D T α a := by
        rw [xL, xL, hR4, hR2]; rfl
    _ = (xL D T α a * xL D T α (-(a : K))) * lamT T (T.lift α (-a)) * lamW T hspan α *
          (xL D T α (-(a : K)) * lamT T (T.tl α)⁻¹) * xL D T α a := by rw [lamT_inv]; group
    _ = lamT T (T.lift α (-a)) * lamW T hspan α * lamT T (T.tl α)⁻¹ *
          (xL D T α (-(a : K)) * xL D T α a) := by rw [xL_mul_xL_neg, hcomm]; group
    _ = lamT T (T.lift α (-a)) * (lamW T hspan α * lamT T (T.tl α)⁻¹) := by
        rw [xL_neg_mul_xL]; group
    _ = _ := by rw [lamW_mul_lamT, hrefl, ← mul_assoc, ← lamT_mul]

/-- `h̃_α(a) = λ(h̃(-a) h̃(-1)⁻¹)`. -/
theorem torusWordL_eq (α : b.support) (a : Kˣ) :
    torusWordL D T hspan α a = lamT T (T.lift α (-a) * (T.tl α)⁻¹) := by
  have hrefl : T.refl α (T.tl α)⁻¹ = (T.tl α)⁻¹ := by rw [map_inv, T.refl_tl]
  unfold torusWordL
  rw [weylWordL_eq, weylWordL_eq, neg_neg, T.lift_one, one_mul,
    show lamT T (T.lift α (-a) * (T.tl α)⁻¹) * lamW T hspan α * (lamT T (T.tl α)⁻¹ *
      lamW T hspan α) = lamT T (T.lift α (-a) * (T.tl α)⁻¹) *
        (lamW (D := D) T hspan α * lamT T (T.tl α)⁻¹) * lamW T hspan α by group,
    lamW_mul_lamT, hrefl, mul_assoc, mul_assoc, lamW_mul_self, ← lamT_mul, ← lamT_mul]
  congr 1
  group

/-- **The torus defect** in Matsumoto's extension is `c_α(b, a)⁻¹`. -/
theorem torusDefectL_eq (α : b.support) (a c : Kˣ) :
    torusWordL D T hspan α a * torusWordL D T hspan α c * (torusWordL D T hspan α (a * c))⁻¹ =
      smulPerm ((T.cocycle α c a)⁻¹) := by
  rw [torusWordL_eq, torusWordL_eq, torusWordL_eq, lamT_inv, ← lamT_mul, ← lamT_mul,
    ← lamT_incl]
  congr 1
  have key : ∀ u : Kˣ, T.lift α (-u) * (T.tl α)⁻¹ = T.incl (T.cocycle α u (-1))⁻¹ * T.lift α u := by
    intro u
    have h := T.lift_mul α u (-1)
    rw [show u * -1 = -u by unit_eq] at h
    rw [TorusCover.tl, mul_inv_eq_iff_eq_mul, map_inv, mul_assoc, h, ← mul_assoc,
      inv_mul_cancel, one_mul]
  rw [key, key, key]
  simp only [lift_eq_liftCoord T.incl (T.lift α), incl_mul_liftCoord,
    liftCoord_mul (T.cocycle α) T.incl T.incl_comm (T.lift α) (T.lift_mul α),
    liftCoord_inv (T.cocycle α) T.incl T.incl_comm (T.lift α) (T.lift_mul α)]
  rw [show a * c * (a * c)⁻¹ = 1 by group, liftCoord, T.lift_one, mul_one]
  congr 1
  have h := cocycle_defect_identity (T.cocycle α) a c
  simp only [mul_one, inv_inv, mul_assoc, inv_mul_cancel]
  rw [eq_inv_iff_mul_eq_one]
  calc (T.cocycle α a (-1))⁻¹ * ((T.cocycle α c (-1))⁻¹ * (T.cocycle α a c *
        T.cocycle α (a * c) (-1))) * T.cocycle α c a =
      (T.cocycle α a (-1) * T.cocycle α c (-1))⁻¹ *
        (T.cocycle α a c * T.cocycle α (a * c) (-1) * T.cocycle α c a) := by
        rw [mul_inv_rev]; ac_rfl
    _ = 1 := by rw [h, inv_mul_cancel]

end Sset

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
