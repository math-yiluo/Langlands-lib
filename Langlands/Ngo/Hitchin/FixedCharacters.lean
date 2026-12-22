import Langlands.Ngo.Hitchin.InducedAction
import Langlands.GroupScheme.FixedWeil.Induction

/-! # Points of the fixed group as equivariant characters -/

noncomputable section
universe u v w d
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

section Characters
variable {I : Type w} [Fintype I] {M N : Type d} [AddCommGroup M] [AddCommGroup N]
  (b : Module.Basis I ℤ N) (e : M ≃ₗ[ℤ] Module.Dual ℤ N) {U : Type*} [CommGroup U]

/-- The character dual to the `i`-th basis cocharacter. -/
def dualCharacter (i : I) : M := e.symm (b.coord i)

theorem dual_expand (m : M) : m = ∑ i, e m (b i) • dualCharacter b e i := by
  apply e.injective
  rw [map_sum]
  simp only [map_zsmul, dualCharacter, LinearEquiv.apply_symm_apply]
  exact (b.sum_dual_apply_smul_coord (e m)).symm

theorem character_expand (χ : Multiplicative M →* U) (m : M) :
    χ (.ofAdd m) = ∏ i, χ (.ofAdd (dualCharacter b e i)) ^ (e m (b i)) := by
  conv_lhs => rw [dual_expand b e m]
  rw [ofAdd_sum, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ofAdd_zsmul, map_zpow]

theorem character_ext {χ ψ : Multiplicative M →* U}
    (h : ∀ i, χ (.ofAdd (dualCharacter b e i)) = ψ (.ofAdd (dualCharacter b e i))) : χ = ψ := by
  apply MonoidHom.ext
  intro m
  rw [show m = Multiplicative.ofAdd m.toAdd from rfl, character_expand b e χ,
    character_expand b e ψ]
  simp only [h]

/-- Units indexed by a basis of cocharacters are characters of the dual lattice. -/
def basisCharacters : (I → U) ≃* (Multiplicative M →* U) where
  toFun u :=
    { toFun m := ∏ i, u i ^ (e m.toAdd (b i))
      map_one' := by simp
      map_mul' m m' := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [toAdd_mul, map_add, LinearMap.add_apply, zpow_add] }
  invFun χ i := χ (.ofAdd (dualCharacter b e i))
  left_inv u := by
    classical
    funext k
    change ∏ i, u i ^ (e (dualCharacter b e k) (b i)) = u k
    rw [Finset.prod_eq_single k]
    · simp [dualCharacter]
    · intro i _ hi
      simp [dualCharacter, Ne.symm hi]
    · simp
  right_inv χ := MonoidHom.ext fun m => (character_expand b e χ m.toAdd).symm
  map_mul' u v := by
    ext m
    change ∏ i, (u i * v i) ^ _ = (∏ i, u i ^ _) * ∏ i, v i ^ _
    rw [← Finset.prod_mul_distrib]
    simp only [mul_zpow]

theorem basisCharacters_dual (u : I → U) (i : I) :
    basisCharacters b e u (.ofAdd (dualCharacter b e i)) = u i :=
  congrFun ((basisCharacters b e).symm_apply_apply u) i

variable {G : Type v} [Group G] (ρ : Representation ℤ G N)

/-- The transpose of a lattice endomorphism, transported along the pairing. -/
def transpose (f : N →ₗ[ℤ] N) (m : M) : M := e.symm ((e m).comp f)

theorem transpose_transpose (f g : N →ₗ[ℤ] N) (m : M) :
    transpose e f (transpose e g m) = transpose e (g ∘ₗ f) m := by
  simp [transpose, LinearMap.comp_assoc]

/-- The contragredient action on characters, transported along the pairing. -/
def contragredient : G →* (M ≃ₗ[ℤ] M) where
  toFun g :=
    { toFun := transpose e (ρ g⁻¹)
      invFun := transpose e (ρ g)
      map_add' m m' := by simp [transpose, LinearMap.add_comp]
      map_smul' c m := by simp [transpose, LinearMap.smul_comp]
      left_inv m := by
        rw [transpose_transpose, ← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
        simp [transpose, Module.End.one_eq_id, LinearMap.comp_id]
      right_inv m := by
        rw [transpose_transpose, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
        simp [transpose, Module.End.one_eq_id, LinearMap.comp_id] }
  map_one' := by
    ext m
    simp [transpose, Module.End.one_eq_id, LinearMap.comp_id]
  map_mul' g h := by
    ext m
    change transpose e (ρ (g * h)⁻¹) m = transpose e (ρ g⁻¹) (transpose e (ρ h⁻¹) m)
    rw [transpose_transpose, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_rev]

theorem contragredient_apply (g : G) (m : M) :
    contragredient e ρ g m = transpose e (ρ g⁻¹) m := rfl

theorem transpose_contragredient (g : G) (m : M) :
    transpose e (ρ g) (contragredient e ρ g m) = m :=
  (contragredient e ρ g).symm_apply_apply m

theorem contragredient_transpose (g : G) (m : M) :
    contragredient e ρ g (transpose e (ρ g) m) = m :=
  (contragredient e ρ g).apply_symm_apply m

omit [Group G] in
/-- Coordinates mapped by a homomorphism of values give the mapped character. -/
theorem basisCharacters_map {U' : Type*} [CommGroup U'] (f : U →* U') (u : I → U) :
    basisCharacters b e (fun i => f (u i)) = f.comp (basisCharacters b e u) :=
  character_ext b e fun i => by
    rw [basisCharacters_dual, MonoidHom.comp_apply, basisCharacters_dual]

end Characters

section Points
variable {Y Z : Scheme.{u}} {p : Z ⟶ Y} {J K V : CommGroupScheme Y}
  {G : Type v} [Group G] [Fintype G] {I : Type w} [Fintype I]
  {M N : Type d} [AddCommGroup M] [AddCommGroup N]
  (E : UnitRestriction p J) (σ : G →* Aut (Over.mk p)) (D : PowerCoordinates J K I)
  (b : Module.Basis I ℤ N) (e : M ≃ₗ[ℤ] Module.Dual ℤ N) (ρ : Representation ℤ G N)
  (Q : PowerCoordinates K V G)

local instance deck_isIso' (g : G) : IsIso (σ g).asIso.hom.left :=
  inferInstanceAs (IsIso (((Over.forget _).mapIso (σ g).asIso).hom))

/-- Postcomposition with a homomorphism, on points. -/
abbrev pointsHom {A B : CommGroupScheme Y} (f : A ⟶ B) (T : Over Y) :
    (T ⟶ A.X) →* (T ⟶ B.X) :=
  ((yonedaGrp.map (CommGroupScheme.groupHom f)).app (.op T)).hom

omit [Fintype G] in
theorem pointsHom_apply {A B : CommGroupScheme Y} (f : A ⟶ B) (T : Over Y) (x : T ⟶ A.X) :
    pointsHom f T x = x ≫ (CommGroupScheme.groupHom f).hom.hom := rfl

/-- Points of the power, written in the coordinates of restricted units. -/
def unitCoordinates (T : Over Y) :
    (T ⟶ K.X) ≃* (I → Γ(((Over.pullback p).obj T).left, ⊤)ˣ) where
  toFun x i := E.points T (x ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom)
  invFun u := ∏ i, (E.points T).symm (u i) ≫ (CommGroupScheme.groupHom (D.single i)).hom.hom
  left_inv x := by
    simp only [MulEquiv.symm_apply_apply, ← comp_groupHom_comp]
    rw [← comp_groupHom_sum, D.total]
    rfl
  right_inv u := by
    classical
    funext i
    change E.points T (pointsHom (D.proj i) T
      (∏ j, (E.points T).symm (u j) ≫ (CommGroupScheme.groupHom (D.single j)).hom.hom)) = u i
    rw [map_prod, Finset.prod_eq_single i]
    · rw [pointsHom_apply, ← comp_groupHom_comp, D.diag]
      change E.points T ((E.points T).symm (u i) ≫ 𝟙 _) = u i
      rw [Category.comp_id, MulEquiv.apply_symm_apply]
    · intro j _ hj
      rw [pointsHom_apply, ← comp_groupHom_comp, D.offDiag j i hj, comp_groupHom_zero]
    · simp
  map_mul' x y := by
    funext i
    change E.points T (pointsHom (D.proj i) T (x * y)) = _
    rw [map_mul, map_mul]
    rfl

omit [Fintype G] in
theorem unitCoordinates_apply (T : Over Y) (x : T ⟶ K.X) (i : I) :
    unitCoordinates E D T x i = E.points T (x ≫ (CommGroupScheme.groupHom (D.proj i)).hom.hom) :=
  rfl

/-- Points of the power as characters of the lattice dual to the cocharacters. -/
def characterPoints (T : Over Y) :
    (T ⟶ K.X) ≃* (Multiplicative M →* Γ(((Over.pullback p).obj T).left, ⊤)ˣ) :=
  (unitCoordinates E D T).trans (basisCharacters b e)

/-- Inverse deck pullback on the units of a pulled back test. -/
def deckUnits (T : Over Y) (g : G) :
    Γ(((Over.pullback p).obj T).left, ⊤)ˣ →* Γ(((Over.pullback p).obj T).left, ⊤)ˣ :=
  Units.map (UnitRestriction.deckTest (σ g⁻¹).asIso.hom.left (Over.w _) T).appTop.hom.toMonoidHom

omit [Fintype G] in
theorem unitCoordinates_act (T : Over Y) (x : T ⟶ K.X) (g : G) (k : I) :
    unitCoordinates E D T
        (x ≫ (CommGroupScheme.groupHom (E.inducedAction σ D b ρ g).asHom).hom.hom) k =
      ∏ j, deckUnits σ T g (unitCoordinates E D T x j) ^ (b.repr (ρ g (b j)) k) := by
  rw [unitCoordinates_apply, ← comp_groupHom_comp]
  change E.points T (x ≫ (CommGroupScheme.groupHom
    (D.matrix b (ρ g) (E.deckAction σ g).asHom ≫ D.proj k)).hom.hom) = _
  rw [PowerCoordinates.matrix, PowerCoordinates.assemble, Preadditive.sum_comp,
    comp_groupHom_sum, map_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Category.assoc, Category.assoc, D.column_proj, comp_groupHom_comp, comp_groupHom_comp,
    comp_groupHom_zsmul, show (CommGroupScheme.groupHom (𝟙 J)).hom.hom = 𝟙 _ from rfl,
    Category.comp_id, map_zpow]
  congr 1
  exact E.deckMap_points (σ g⁻¹).asIso.hom.left (Over.w _) T _

omit [Fintype G] in
theorem characterPoints_act (T : Over Y) (x : T ⟶ K.X) (g : G) (m : M) :
    characterPoints E D b e T
        (x ≫ (CommGroupScheme.groupHom (E.inducedAction σ D b ρ g).asHom).hom.hom) (.ofAdd m) =
      deckUnits σ T g (characterPoints E D b e T x (.ofAdd (transpose e (ρ g) m))) := by
  let χ := characterPoints E D b e T x
  let τ : Multiplicative M →* Multiplicative M := AddMonoidHom.toMultiplicative
    { toFun := transpose e (ρ g)
      map_zero' := by simp [transpose]
      map_add' m m' := by simp [transpose, LinearMap.add_comp] }
  have h := character_ext b e (ψ := (deckUnits σ T g).comp (χ.comp τ))
    (χ := characterPoints E D b e T
        (x ≫ (CommGroupScheme.groupHom (E.inducedAction σ D b ρ g).asHom).hom.hom)) fun k => by
    change basisCharacters b e (unitCoordinates E D T _) _ =
      deckUnits σ T g (χ (.ofAdd (transpose e (ρ g) (dualCharacter b e k))))
    rw [basisCharacters_dual, unitCoordinates_act, character_expand b e χ, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_zpow]
    congr 1
    · exact congrArg _ (basisCharacters_dual b e _ j).symm
    · simp [transpose, dualCharacter]
  exact DFunLike.congr_fun h (.ofAdd m)

omit [Fintype G] in
theorem unitCoordinates_natural {T T' : Over Y} (t : T' ⟶ T) (x : T ⟶ K.X) (i : I) :
    unitCoordinates E D T' (t ≫ x) i =
      Units.map ((Over.pullback p).map t).left.appTop.hom.toMonoidHom
        (unitCoordinates E D T x i) := by
  rw [unitCoordinates_apply, unitCoordinates_apply, Category.assoc, E.natural]

omit [Fintype G] in
/-- The character of a restricted point is the character of the point followed by
restriction of functions. -/
theorem characterPoints_natural {T T' : Over Y} (t : T' ⟶ T) (x : T ⟶ K.X) :
    characterPoints E D b e T' (t ≫ x) =
      (Units.map ((Over.pullback p).map t).left.appTop.hom.toMonoidHom).comp
        (characterPoints E D b e T x) := by
  have h : unitCoordinates E D T' (t ≫ x) = fun i =>
      Units.map ((Over.pullback p).map t).left.appTop.hom.toMonoidHom
        (unitCoordinates E D T x i) := funext (unitCoordinates_natural E D t x)
  change basisCharacters b e (unitCoordinates E D T' (t ≫ x)) = _
  rw [h]
  exact basisCharacters_map b e _ _

omit [Fintype G] in
/-- A point of the power is fixed by the induced action exactly when its character
intertwines the contragredient action with inverse deck pullback. -/
theorem characterPoints_mem_fixedHoms_iff (T : Over Y) (x : T ⟶ K.X) :
    characterPoints E D b e T x ∈
        FixedWeil.Induction.fixedHoms (contragredient e ρ) (deckUnits σ T) ↔
      ∀ g, x ≫ (CommGroupScheme.groupHom (E.inducedAction σ D b ρ g).asHom).hom.hom = x := by
  rw [FixedWeil.Induction.mem_fixedHoms]
  constructor
  · intro h g
    apply (characterPoints E D b e T).injective
    apply MonoidHom.ext
    intro m
    rw [show m = Multiplicative.ofAdd m.toAdd from rfl, characterPoints_act,
      ← h g (transpose e (ρ g) m.toAdd), contragredient_transpose]
  · intro h g m
    conv_rhs => rw [← transpose_contragredient e ρ g m]
    rw [← characterPoints_act, h g]

theorem mem_coboundary_ker_iff (T : Over Y) (x : T ⟶ K.X) :
    x ∈ (pointsHom (Q.coboundary (E.inducedAction σ D b ρ)) T).ker ↔
      ∀ g, x ≫ (CommGroupScheme.groupHom (E.inducedAction σ D b ρ g).asHom).hom.hom = x := by
  rw [← Q.fixed_points]
  constructor
  · intro hx
    let f := kernelPointsEquiv (CommGroupScheme.groupHom (Q.coboundary (E.inducedAction σ D b ρ))) T
    exact ⟨f.symm ⟨x, hx⟩, congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)⟩
  · rintro ⟨y, rfl⟩
    exact (kernelPointsEquiv
      (CommGroupScheme.groupHom (Q.coboundary (E.inducedAction σ D b ρ))) T y).property

theorem coboundary_ker_map (T : Over Y) :
    (pointsHom (Q.coboundary (E.inducedAction σ D b ρ)) T).ker.map
        (characterPoints E D b e T).toMonoidHom =
      FixedWeil.Induction.fixedHoms (contragredient e ρ) (deckUnits σ T) := by
  ext χ
  rw [Subgroup.mem_map_equiv, mem_coboundary_ker_iff,
    ← characterPoints_mem_fixedHoms_iff E σ D b e ρ T, MulEquiv.apply_symm_apply]

/-- Points of the fixed group of the induced action are the characters of the dual lattice,
with values in units on the pulled back test, that intertwine the contragredient action with
inverse deck pullback. -/
def fixedCharacters (T : Over Y) :
    (T ⟶ (Q.fixedGroup (E.inducedAction σ D b ρ)).X) ≃*
      FixedWeil.Induction.fixedHoms (contragredient e ρ) (deckUnits σ T) :=
  (kernelPointsEquiv (CommGroupScheme.groupHom (Q.coboundary (E.inducedAction σ D b ρ))) T).trans
    (((characterPoints E D b e T).subgroupMap
      (pointsHom (Q.coboundary (E.inducedAction σ D b ρ)) T).ker).trans
      (MulEquiv.subgroupCongr (by exact coboundary_ker_map E σ D b e ρ Q T)))

theorem fixedCharacters_apply (T : Over Y) (y : T ⟶ (Q.fixedGroup (E.inducedAction σ D b ρ)).X) :
    (fixedCharacters E σ D b e ρ Q T y : Multiplicative M →* _) =
      characterPoints E D b e T
        (y ≫ (CommGroupScheme.groupHom (Q.fixedInclusion (E.inducedAction σ D b ρ))).hom.hom) :=
  rfl

end Points

end Langlands.Ngo.Hitchin
