import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Defect
import Langlands.Covering.BrylinskiDeligne.ChevalleySteinbergProjection
import Langlands.Covering.BrylinskiDeligne.SteinbergCharacterAction
import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergTorusAction

/-!
# The lift of the Steinberg group to Matsumoto's extension

Let `f` be a homomorphism from the Steinberg group of a Chevalley group to Matsumoto's left
group `L` lifting the projection to the matrix group, and assume `f` is the only such lift (as
for a universal central extension). Comparing `f` with its conjugate by the lifts `λ(z)` of
torus elements, twisted by the torus action on the Steinberg group, shows that `f` sends the
generators `x_{±α}(t)` of a simple root `α` to the lifts `λ(x_α(t))` and
`λ_α λ(x_α(-t)) λ_α⁻¹`. The computation of the torus defect in `L` then identifies
`f(h_α(a) h_α(b) h_α(ab)⁻¹)` with the coefficient `c_α(b, a)⁻¹`.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Matrix
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) {k : Type u} [Field k]
  (M : D.toChevalleyData.ChevGroup k)

/-- Matrix evaluation of a rational point of a Chevalley model. -/
def chevPointMatrix : rationalPoints M.H →* GL (Fin D.toChevalleyData.n) k :=
  (Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom).comp
    ((GeneralLinear.pointsEquiv (Fin D.toChevalleyData.n) (CommRingCat.of k) _).toMonoidHom.comp
      (rationalPoints.map M.i))

omit [P.IsReduced] in
theorem chevPointMatrix_injective : Function.Injective (chevPointMatrix D M) := by
  intro a c he
  apply M.mono_i.right_cancellation
  apply (GeneralLinear.pointsEquiv (Fin D.toChevalleyData.n) (CommRingCat.of k) _).injective
  apply Units.ext
  ext i j
  apply (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.injective
  exact congrArg (fun z : GL (Fin D.toChevalleyData.n) k => z.val i j) he

theorem chevPointMatrix_steinbergX (i : J) (t : k) :
    chevPointMatrix D M (M.steinbergX i t) = D.toChevalleyData.x i
      ((ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign i) : k) * t) := by
  change Matrix.GeneralLinearGroup.map (Scheme.ΓSpecIso (CommRingCat.of k)).hom.hom
    (GeneralLinear.pointsEquiv (Fin D.toChevalleyData.n) (CommRingCat.of k) _
      (M.steinbergX i t ≫ M.i.hom.hom)) = _
  let e := Scheme.ΓSpecIso (CommRingCat.of k)
  let t' : k := ((D.toChevalleyData.steinbergSign i : ℤ) : k) * t
  calc
    _ = Matrix.GeneralLinearGroup.map e.hom.hom (D.toChevalleyData.x i (e.inv t')) :=
      congrArg (Matrix.GeneralLinearGroup.map e.hom.hom) (M.pointsEquiv_rootPt i t')
    _ = D.toChevalleyData.x i (e.hom (e.inv t')) := D.toChevalleyData.x_map e.hom.hom i _
    _ = _ := congrArg (D.toChevalleyData.x i) (e.commRingCatIsoToRingEquiv.apply_symm_apply t')

/-- The Steinberg group of the Chevalley data in rank at least two. -/
abbrev StGroup (D : ChevalleyLieData P b) (k : Type u) [Field k] :=
  SteinbergGroup k (chevalleySteinbergData D .atLeastTwo)

/-- The projection of the Steinberg group to the matrix group. -/
def stMatrixProj : StGroup D k →* GL (Fin D.toChevalleyData.n) k :=
  (chevPointMatrix D M).comp (chevalleySteinbergProjection D M .atLeastTwo)

theorem stMatrixProj_rootGenerator (i : J) (t : k) :
    stMatrixProj D M (SteinbergGroup.rootGenerator _ i t) = D.toChevalleyData.x i
      ((ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign i) : k) * t) := by
  rw [stMatrixProj, MonoidHom.comp_apply, chevalleySteinbergProjection_rootGenerator,
    chevPointMatrix_steinbergX]

theorem stMatrixProj_simple (i : b.support) (t : k) :
    stMatrixProj D M (SteinbergGroup.rootGenerator _ i t) = D.toChevalleyData.x i t := by
  rw [stMatrixProj_rootGenerator, D.toChevalleyData.steinbergSign_simple]
  simp

theorem stMatrixProj_opposite_simple (i : b.support) (t : k) :
    stMatrixProj D M (SteinbergGroup.rootGenerator _ (P.reflectionPerm i i) t) =
      D.toChevalleyData.x (P.reflectionPerm i i) t := by
  rw [stMatrixProj_rootGenerator]
  have h := D.toChevalleyData.steinbergSign_opposite_simple i
  rw [negIndex_apply] at h
  rw [h]
  simp

/-- The torus action on the Steinberg group: `x_j(t) ↦ x_j(χ(j) t)`. -/
def torusCharAut (χ : Multiplicative X →* kˣ) : MulAut (StGroup D k) :=
  SteinbergGroup.characterAction _
    ((chevalleySteinbergData D .atLeastTwo).labelledCharacter
      (chevalleySteinbergData_isRootLabelling D .atLeastTwo) (MonoidHom.toAdditiveRight χ))

theorem torusCharAut_rootGenerator (χ : Multiplicative X →* kˣ) (j : J) (t : k) :
    torusCharAut D χ (SteinbergGroup.rootGenerator _ j t) =
      SteinbergGroup.rootGenerator _ j
        (((χ (Multiplicative.ofAdd (P.root j)) : kˣ) : k) * t) := by
  rw [torusCharAut, SteinbergGroup.characterAction_rootGenerator,
    SteinbergPresentationData.labelledCharacter_apply]
  rfl

/-- The projection intertwines the torus action with conjugation by the torus. -/
theorem stMatrixProj_torusCharAut (χ : Multiplicative X →* kˣ) (g : StGroup D k) :
    stMatrixProj D M (torusCharAut D χ g) =
      D.toChevalleyData.torusHom χ * stMatrixProj D M g *
        (D.toChevalleyData.torusHom χ)⁻¹ := by
  have h : (stMatrixProj D M).comp (torusCharAut D χ).toMonoidHom =
      (MulAut.conj (D.toChevalleyData.torusHom χ)).toMonoidHom.comp (stMatrixProj D M) := by
    refine SteinbergGroup.hom_ext _ fun j t => ?_
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, torusCharAut_rootGenerator,
      stMatrixProj_rootGenerator, MulAut.conj_apply]
    rw [D.toChevalleyData.torusHom_conj_x]
    congr 1
    ring
  exact DFunLike.congr_fun h g

/-! ### The lift on the simple root generators -/

namespace Sset

variable {A : Type v} [CommGroup A] (T : TorusCover.{u, v, w} b k A)
  (hspan : P.corootSpan ℤ = ⊤)

theorem coe_extIncl (a : A) :
    ((extIncl D.toChevalleyData T hspan a : leftGroup D.toChevalleyData T hspan) :
      Equiv.Perm (Sset D.toChevalleyData T)) = smulPerm a := rfl

/-- The covered translation of an element of the left group is read off at any point. -/
theorem extProj_eq_of_cover (l : leftGroup D.toChevalleyData T hspan)
    {g : GL (Fin D.toChevalleyData.n) k}
    (h : ∀ q, base ((l : Equiv.Perm (Sset D.toChevalleyData T)) q) = g * base q) :
    extProj D.toChevalleyData T hspan l = g := by
  have h1 := extProj_spec D.toChevalleyData T hspan l (basePoint D.toChevalleyData T)
  rw [h] at h1
  exact (mul_right_cancel h1).symm

/-- A point of the left group covering the identity is a coefficient. -/
theorem exists_extIncl_of_extProj_eq_one {l : leftGroup D.toChevalleyData T hspan}
    (h : extProj D.toChevalleyData T hspan l = 1) :
    ∃ a : A, extIncl D.toChevalleyData T hspan a = l := by
  have : l ∈ (extProj D.toChevalleyData T hspan).ker := h
  rw [extProj_ker] at this
  exact this

variable {D M T hspan}

/-- Data of a lift of the Steinberg group to the left group. -/
structure IsLift (f : StGroup D k →* leftGroup D.toChevalleyData T hspan) : Prop where
  proj_eq : ∀ g, extProj D.toChevalleyData T hspan (f g) = stMatrixProj D M g
  unique : ∀ f' : StGroup D k →* leftGroup D.toChevalleyData T hspan,
    (∀ g, extProj D.toChevalleyData T hspan (f' g) = stMatrixProj D M g) → f' = f

/-- An additive character invariant under scaling by `r ≠ 1` is trivial. -/
theorem additive_trivial_of_scale {A : Type v} [CommGroup A] {κ : k → A}
    (hadd : ∀ s t, κ (s + t) = κ s * κ t) {r : k} (hr : r ≠ 1) (hscale : ∀ t, κ (r * t) = κ t)
    (t : k) : κ t = 1 := by
  have h0 : ∀ t, κ ((r - 1) * t) = 1 := by
    intro t
    have := hadd ((r - 1) * t) t
    rw [show (r - 1) * t + t = r * t by ring, hscale] at this
    exact (mul_eq_right.mp this.symm)
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have := h0 ((r - 1)⁻¹ * t)
  rwa [← mul_assoc, mul_inv_cancel₀ hr', one_mul] at this

variable {A : Type v} [CommGroup A] {T : TorusCover.{u, v, w} b k A}
  {hspan : P.corootSpan ℤ = ⊤}

/-- The lift intertwines the torus action with conjugation by a lifted torus element. -/
theorem IsLift.map_torusCharAut {f : StGroup D k →* leftGroup D.toChevalleyData T hspan}
    (hf : IsLift (M := M) f) (z : T.H) (g : StGroup D k) :
    f (torusCharAut D (T.proj z) g) =
      ⟨lamT T z, lamT_mem_leftGroup hspan z⟩ * f g * (⟨lamT T z, lamT_mem_leftGroup hspan z⟩)⁻¹ := by
  set ℓ : leftGroup D.toChevalleyData T hspan := ⟨lamT T z, lamT_mem_leftGroup hspan z⟩
  have hℓ : extProj D.toChevalleyData T hspan ℓ = D.toChevalleyData.torusHom (T.proj z) :=
    extProj_eq_of_cover D T hspan ℓ (fun q => base_lamTFun z q)
  let f' : StGroup D k →* leftGroup D.toChevalleyData T hspan :=
    (MulAut.conj ℓ⁻¹).toMonoidHom.comp (f.comp (torusCharAut D (T.proj z)).toMonoidHom)
  have hf' : f' = f := hf.unique f' fun g => by
    change extProj D.toChevalleyData T hspan
      (ℓ⁻¹ * f (torusCharAut D (T.proj z) g) * ℓ⁻¹⁻¹) = stMatrixProj D M g
    rw [inv_inv, map_mul, map_mul, map_inv, hf.proj_eq, stMatrixProj_torusCharAut, hℓ]
    group
  have := DFunLike.congr_fun hf' g
  change ℓ⁻¹ * f (torusCharAut D (T.proj z) g) * ℓ⁻¹⁻¹ = f g at this
  rw [← this]
  group

theorem lamT_mul_yL (α : b.support) (z : T.H) (t : k) :
    lamT T z * yL D.toChevalleyData T hspan α t * (lamT T z)⁻¹ =
      yL D.toChevalleyData T hspan α ((rootValue P (α : J) (T.proj z))⁻¹ * t) := by
  set z' := (T.refl α).symm z with hz'
  have hz : T.refl α z' = z := by rw [hz']; exact MulEquiv.apply_symm_apply _ z
  have hr : rootValue P (α : J) (T.proj z') = (rootValue P (α : J) (T.proj z))⁻¹ := by
    rw [← hz, T.rootValue_proj_refl, inv_inv]
  have h1 : lamT T z * lamW (D := D.toChevalleyData) T hspan α =
      lamW T hspan α * lamT T z' := by rw [lamW_mul_lamT, hz]
  unfold yL
  calc lamT T z * (lamW T hspan α * xL D.toChevalleyData T α (-t) * (lamW T hspan α)⁻¹) *
        (lamT T z)⁻¹
      = (lamT T z * lamW T hspan α) * xL D.toChevalleyData T α (-t) *
          (lamT T z * lamW T hspan α)⁻¹ := by group
    _ = lamW T hspan α * (lamT T z' * xL D.toChevalleyData T α (-t)) * (lamT T z')⁻¹ *
          (lamW T hspan α)⁻¹ := by rw [h1]; group
    _ = _ := by
        rw [lamT_mul_xL, hr, show ((rootValue P (α : J) (T.proj z))⁻¹ : kˣ) * -t =
          -(((rootValue P (α : J) (T.proj z))⁻¹ : kˣ) * t) by ring]
        group

/-- The generators of the root subgroups of a simple root lift to `λ(x_α(t))`. -/
theorem IsLift.map_simple {f : StGroup D k →* leftGroup D.toChevalleyData T hspan}
    (hf : IsLift (M := M) f) {s : kˣ} (hs : s ^ 2 ≠ 1) (α : b.support) (t : k) :
    ((f (SteinbergGroup.rootGenerator _ α t) : leftGroup D.toChevalleyData T hspan) :
      Equiv.Perm (Sset D.toChevalleyData T)) = xL D.toChevalleyData T α t := by
  let xg : k → leftGroup D.toChevalleyData T hspan := fun t =>
    ⟨xL D.toChevalleyData T α t, lamU_mem_leftGroup D.toChevalleyData T hspan _⟩
  have hxg : ∀ t, extProj D.toChevalleyData T hspan (xg t) = D.toChevalleyData.x α t :=
    fun t => extProj_eq_of_cover D T hspan (xg t) (fun q => rfl)
  have h1 : ∀ t, extProj D.toChevalleyData T hspan
      ((xg t)⁻¹ * f (SteinbergGroup.rootGenerator _ α t)) = 1 := fun t => by
    rw [map_mul, map_inv, hxg, hf.proj_eq, stMatrixProj_simple, inv_mul_cancel]
  choose κ hκ using fun t => exists_extIncl_of_extProj_eq_one D T hspan (h1 t)
  have hf' : ∀ t, f (SteinbergGroup.rootGenerator _ α t) =
      xg t * extIncl D.toChevalleyData T hspan (κ t) := fun t => by
    rw [hκ, mul_inv_cancel_left]
  have hcen : ∀ (a : A) (l : leftGroup D.toChevalleyData T hspan),
      extIncl D.toChevalleyData T hspan a * l = l * extIncl D.toChevalleyData T hspan a :=
    fun a l => (Subgroup.mem_center_iff.1
      (extIncl_range_le_center D.toChevalleyData T hspan ⟨a, rfl⟩) l).symm
  have hxg_add : ∀ s t, xg s * xg t = xg (s + t) := fun s t =>
    Subtype.ext (xL_add (D := D.toChevalleyData) α s t)
  have hadd : ∀ s t, κ (s + t) = κ s * κ t := by
    intro s t
    have := congrArg f ((SteinbergGroup.rootGenerator_satisfiesSteinbergRelations
      (chevalleySteinbergData D .atLeastTwo)).1 α s t)
    rw [map_mul, hf', hf', hf', mul_assoc, ← mul_assoc (extIncl _ _ _ (κ s)), hcen (κ s),
      mul_assoc, ← map_mul, ← mul_assoc, hxg_add] at this
    exact (extIncl_injective D.toChevalleyData T hspan (mul_left_cancel this)).symm
  have hscale : ∀ t, κ (((s ^ 2 : kˣ) : k) * t) = κ t := by
    intro t
    have h := hf.map_torusCharAut (T.lift α s) (SteinbergGroup.rootGenerator _ α t)
    rw [torusCharAut_rootGenerator, T.proj_lift] at h
    have hv : ChevalleyData.corootChar (P := P) (α : J) s
        (Multiplicative.ofAdd (P.root α)) = s ^ 2 := rootValue_corootChar_self (α : J) s
    rw [hv, hf', hf'] at h
    set ℓ : leftGroup D.toChevalleyData T hspan :=
      ⟨lamT T (T.lift α s), lamT_mem_leftGroup hspan _⟩ with hℓ
    have hconj : ℓ * xg t * ℓ⁻¹ = xg (((s ^ 2 : kˣ) : k) * t) := by
      apply Subtype.ext
      change lamT T (T.lift α s) * xL D.toChevalleyData T α t * (lamT T (T.lift α s))⁻¹ = _
      rw [lamT_mul_xL, mul_inv_cancel_right, T.proj_lift]
      change xL D.toChevalleyData T α
        (((rootValue P (α : J) (ChevalleyData.corootChar (P := P) (α : J) s) : kˣ) : k) * t) = _
      rw [rootValue_corootChar_self]
    have h2 : ℓ * (xg t * extIncl D.toChevalleyData T hspan (κ t)) * ℓ⁻¹ =
        xg (((s ^ 2 : kˣ) : k) * t) * extIncl D.toChevalleyData T hspan (κ t) := by
      rw [← hconj]
      calc ℓ * (xg t * extIncl D.toChevalleyData T hspan (κ t)) * ℓ⁻¹ =
          ℓ * xg t * (extIncl D.toChevalleyData T hspan (κ t) * ℓ⁻¹) := by group
        _ = ℓ * xg t * (ℓ⁻¹ * extIncl D.toChevalleyData T hspan (κ t)) := by rw [hcen]
        _ = _ := by group
    rw [h2] at h
    exact extIncl_injective D.toChevalleyData T hspan (mul_left_cancel h)
  have hr : ((s ^ 2 : kˣ) : k) ≠ 1 := by
    intro h; apply hs; ext; simpa using h
  have hκ1 := additive_trivial_of_scale hadd hr hscale t
  rw [hf', hκ1, map_one, mul_one]

theorem yL_mem_leftGroup (α : b.support) (t : k) :
    yL D.toChevalleyData T hspan α t ∈ leftGroup D.toChevalleyData T hspan :=
  (leftGroup _ T hspan).mul_mem ((leftGroup _ T hspan).mul_mem
    (lamW_mem_leftGroup _ T hspan α) (lamU_mem_leftGroup _ T hspan _))
    ((leftGroup _ T hspan).inv_mem (lamW_mem_leftGroup _ T hspan α))

theorem yL_add (α : b.support) (s t : k) :
    yL D.toChevalleyData T hspan α s * yL D.toChevalleyData T hspan α t =
      yL D.toChevalleyData T hspan α (s + t) := by
  unfold yL
  rw [show lamW T hspan α * xL D.toChevalleyData T α (-s) * (lamW T hspan α)⁻¹ *
      (lamW T hspan α * xL D.toChevalleyData T α (-t) * (lamW T hspan α)⁻¹) =
      lamW T hspan α * (xL D.toChevalleyData T α (-s) * xL D.toChevalleyData T α (-t)) *
        (lamW T hspan α)⁻¹ by group, xL_add, neg_add]

/-- The generators of the opposite root subgroups of a simple root lift to
`λ_α λ(x_α(-t)) λ_α⁻¹`. -/
theorem IsLift.map_opp_simple {f : StGroup D k →* leftGroup D.toChevalleyData T hspan}
    (hf : IsLift (M := M) f) {s : kˣ} (hs : s ^ 2 ≠ 1) (α : b.support) (t : k) :
    ((f (SteinbergGroup.rootGenerator _ (P.reflectionPerm α α) t) :
      leftGroup D.toChevalleyData T hspan) : Equiv.Perm (Sset D.toChevalleyData T)) =
      yL D.toChevalleyData T hspan α t := by
  let yg : k → leftGroup D.toChevalleyData T hspan := fun t =>
    ⟨yL D.toChevalleyData T hspan α t, yL_mem_leftGroup α t⟩
  have hyg : ∀ t, extProj D.toChevalleyData T hspan (yg t) =
      D.toChevalleyData.x (P.reflectionPerm α α) t := fun t => by
    apply extProj_eq_of_cover D T hspan (yg t)
    intro q
    have h := wn_mul_x_self D.toChevalleyData k α (-t)
    rw [neg_neg] at h
    set q' := (lamW (D := D.toChevalleyData) T hspan α)⁻¹ q with hq'
    have hq : base q = D.toChevalleyData.wn α * base q' := by
      have := base_lamWFun hspan α q'
      rw [← lamW_apply, hq'] at this
      simp only [Equiv.Perm.coe_inv, Equiv.apply_symm_apply] at this
      rw [hq']
      simpa only [Equiv.Perm.coe_inv] using this
    change base (lamWFun T hspan α (lamUFun T (x_mem_posSub_simple α (-t)) q')) = _
    rw [base_lamWFun, base_lamUFun, hq, ← mul_assoc, ← mul_assoc, h]
  have h1 : ∀ t, extProj D.toChevalleyData T hspan
      ((yg t)⁻¹ * f (SteinbergGroup.rootGenerator _ (P.reflectionPerm α α) t)) = 1 := fun t => by
    rw [map_mul, map_inv, hyg, hf.proj_eq, stMatrixProj_opposite_simple, inv_mul_cancel]
  choose κ hκ using fun t => exists_extIncl_of_extProj_eq_one D T hspan (h1 t)
  have hf' : ∀ t, f (SteinbergGroup.rootGenerator _ (P.reflectionPerm α α) t) =
      yg t * extIncl D.toChevalleyData T hspan (κ t) := fun t => by
    rw [hκ, mul_inv_cancel_left]
  have hcen : ∀ (a : A) (l : leftGroup D.toChevalleyData T hspan),
      extIncl D.toChevalleyData T hspan a * l = l * extIncl D.toChevalleyData T hspan a :=
    fun a l => (Subgroup.mem_center_iff.1
      (extIncl_range_le_center D.toChevalleyData T hspan ⟨a, rfl⟩) l).symm
  have hyg_add : ∀ s t, yg s * yg t = yg (s + t) := fun s t =>
    Subtype.ext (yL_add α s t)
  have hadd : ∀ s t, κ (s + t) = κ s * κ t := by
    intro s t
    have := congrArg f ((SteinbergGroup.rootGenerator_satisfiesSteinbergRelations
      (chevalleySteinbergData D .atLeastTwo)).1 (P.reflectionPerm α α) s t)
    rw [map_mul, hf', hf', hf', mul_assoc, ← mul_assoc (extIncl _ _ _ (κ s)), hcen (κ s),
      mul_assoc, ← map_mul, ← mul_assoc, hyg_add] at this
    exact (extIncl_injective D.toChevalleyData T hspan (mul_left_cancel this)).symm
  have hscale : ∀ t, κ ((((s ^ 2)⁻¹ : kˣ) : k) * t) = κ t := by
    intro t
    have h := hf.map_torusCharAut (T.lift α s)
      (SteinbergGroup.rootGenerator _ (P.reflectionPerm α α) t)
    rw [torusCharAut_rootGenerator, T.proj_lift] at h
    have hv : ChevalleyData.corootChar (P := P) (α : J) s
        (Multiplicative.ofAdd (P.root (P.reflectionPerm α α))) = (s ^ 2)⁻¹ := by
      change rootValue P (P.reflectionPerm α α) _ = _
      rw [rootValue_opp, rootValue_corootChar_self]
    rw [hv, hf', hf'] at h
    set ℓ : leftGroup D.toChevalleyData T hspan :=
      ⟨lamT T (T.lift α s), lamT_mem_leftGroup hspan _⟩ with hℓ
    have hconj : ℓ * yg t * ℓ⁻¹ = yg ((((s ^ 2)⁻¹ : kˣ) : k) * t) := by
      apply Subtype.ext
      change lamT T (T.lift α s) * yL D.toChevalleyData T hspan α t *
        (lamT T (T.lift α s))⁻¹ = _
      rw [lamT_mul_yL, T.proj_lift]
      change yL D.toChevalleyData T hspan α
        ((((rootValue P (α : J) (ChevalleyData.corootChar (P := P) (α : J) s))⁻¹ : kˣ) : k) * t) = _
      rw [rootValue_corootChar_self]
    have h2 : ℓ * (yg t * extIncl D.toChevalleyData T hspan (κ t)) * ℓ⁻¹ =
        yg ((((s ^ 2)⁻¹ : kˣ) : k) * t) * extIncl D.toChevalleyData T hspan (κ t) := by
      rw [← hconj]
      calc ℓ * (yg t * extIncl D.toChevalleyData T hspan (κ t)) * ℓ⁻¹ =
          ℓ * yg t * (extIncl D.toChevalleyData T hspan (κ t) * ℓ⁻¹) := by group
        _ = ℓ * yg t * (ℓ⁻¹ * extIncl D.toChevalleyData T hspan (κ t)) := by rw [hcen]
        _ = _ := by group
    rw [h2] at h
    exact extIncl_injective D.toChevalleyData T hspan (mul_left_cancel h)
  have hr : (((s ^ 2)⁻¹ : kˣ) : k) ≠ 1 := by
    intro h; apply hs
    have : (s ^ 2)⁻¹ = (1 : kˣ) := by ext; simpa using h
    rw [inv_eq_one] at this; exact this
  have hκ1 := additive_trivial_of_scale hadd hr hscale t
  rw [hf', hκ1, map_one, mul_one]

theorem IsLift.map_weylWord {f : StGroup D k →* leftGroup D.toChevalleyData T hspan}
    (hf : IsLift (M := M) f) {s : kˣ} (hs : s ^ 2 ≠ 1) (α : b.support) (a : kˣ) :
    ((f (SteinbergGroup.weylWord _ α a) : leftGroup D.toChevalleyData T hspan) :
      Equiv.Perm (Sset D.toChevalleyData T)) = weylWordL D.toChevalleyData T hspan α a := by
  simp only [SteinbergGroup.weylWord, SteinbergPresentationData.weylWord, map_mul,
    Subgroup.coe_mul, chevalleySteinbergData_opposite, negIndex_apply, hf.map_simple hs,
    hf.map_opp_simple hs]
  rw [weylWordL, Units.val_inv_eq_inv_val]

theorem IsLift.map_torusWord {f : StGroup D k →* leftGroup D.toChevalleyData T hspan}
    (hf : IsLift (M := M) f) {s : kˣ} (hs : s ^ 2 ≠ 1) (α : b.support) (a : kˣ) :
    ((f (SteinbergGroup.torusWord _ α a) : leftGroup D.toChevalleyData T hspan) :
      Equiv.Perm (Sset D.toChevalleyData T)) = torusWordL D.toChevalleyData T hspan α a := by
  rw [SteinbergGroup.torusWord, SteinbergPresentationData.torusWord, map_mul, Subgroup.coe_mul]
  change ((f (SteinbergGroup.weylWord _ α a) : leftGroup D.toChevalleyData T hspan) :
      Equiv.Perm (Sset D.toChevalleyData T)) * ((f (SteinbergGroup.weylWord _ α (-1)) :
        leftGroup D.toChevalleyData T hspan) : Equiv.Perm (Sset D.toChevalleyData T)) = _
  rw [hf.map_weylWord hs, hf.map_weylWord hs]
  rfl

/-- **The torus defect of a lift** at a simple root `α` is the coefficient `c_α(b, a)⁻¹`. -/
theorem IsLift.map_torusDefect {f : StGroup D k →* leftGroup D.toChevalleyData T hspan}
    (hf : IsLift (M := M) f) {s : kˣ} (hs : s ^ 2 ≠ 1) (α : b.support) (a c : kˣ) :
    f (SteinbergGroup.torusDefect _ α a c) =
      extIncl D.toChevalleyData T hspan (T.cocycle α c a)⁻¹ := by
  apply Subtype.ext
  rw [coe_extIncl, ← torusDefectL_eq hspan α a c, SteinbergGroup.torusDefect,
    SteinbergPresentationData.torusDefectWord, map_mul, map_mul, map_inv, Subgroup.coe_mul,
    Subgroup.coe_mul, Subgroup.coe_inv]
  change ((f (SteinbergGroup.torusWord _ α a) : leftGroup D.toChevalleyData T hspan) :
      Equiv.Perm (Sset D.toChevalleyData T)) * ((f (SteinbergGroup.torusWord _ α c) :
        leftGroup D.toChevalleyData T hspan) : Equiv.Perm (Sset D.toChevalleyData T)) *
      ((f (SteinbergGroup.torusWord _ α (a * c)) : leftGroup D.toChevalleyData T hspan) :
        Equiv.Perm (Sset D.toChevalleyData T))⁻¹ = _
  rw [hf.map_torusWord hs, hf.map_torusWord hs, hf.map_torusWord hs]

end Sset

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension
