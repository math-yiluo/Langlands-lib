import Langlands.Covering.BrylinskiDeligne.TorusK2Cover
import Langlands.GroupTheory.CocycleMap
import Langlands.GroupTheory.ExtensionCentralPushout

/-!
# Push-out of the cover of a split torus by K₂ along a Steinberg symbol

For a split torus `T` over a field `F`, a bisector `D` on its cocharacter lattice and a
Steinberg symbol `s` on `F` with values in a commutative group `A`, three central extensions of
`T(F)` are related:

* the cover by `MilnorK2 F` with cocycle `{a, b} ^ D(y, z)` (`TorusK2Cover.groupExtension`);
* its push-out along `MilnorK2.lift s : MilnorK2 F →* A`, the quotient
  `Langlands.GroupTheory.CentralPushout`;
* the cover by `A` with cocycle `s(a, b) ^ D(y, z)`, the tensor-symbol extension
  `TorusSymbol.Extension hT D.form s.toPairing`.

`TorusK2Cover.pushoutMap` is the homomorphism from the first to the third that is
`MilnorK2.lift s` on the kernels and the identity on `T(F)`, and `TorusK2Cover.pushoutEquiv`
identifies the second with the third, compatibly with the kernels `A`, with the maps from the
cover by K₂ and with the projections to `T(F)`.

No hypothesis is made on the field or on the symbol, and `F` and `A` live in independent
universes. For the `n`-th Hilbert symbol of a local field this identifies the `n`-fold cover of
`T(F)` given by the bisector cocycle (Gan–Gao §3.3) with the push-out of the cover by `K₂(F)`
(Brylinski–Deligne 10.3, Gan–Gao §3.1), as abstract groups.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme Langlands.GroupTheory
open scoped CategoryTheory.MonObj TensorProduct

universe u v

namespace Langlands.Covering.BrylinskiDeligne.TorusK2Cover

open KTheory Langlands.NormalizedTwoCocycle

attribute [local instance] TorusSymbol.coefficientAction

variable {F : Type u} [Field F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {A : Type v} [CommGroup A]

local notation "Points" => rationalPoints T.toGrp
local notation "Y" => cocharacterLattice T

/-- Two homomorphisms out of the points of a split torus that agree on all evaluated
cocharacters `y(a)` are equal. -/
private theorem pointHom_ext (hT : IsSplitTorus T.toGrp) {M : Type*} [Monoid M]
    {f g : Points →* M}
    (h : ∀ y a, f (TorusSymbol.cocharacterPoint y a) = g (TorusSymbol.cocharacterPoint y a)) :
    f = g := by
  apply MonoidHom.ext
  intro x
  let φ := TorusSymbol.unitsTensorPointEquiv hT
  have ht : ∀ t, f (φ t).toMul = g (φ t).toMul := by
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul a y =>
        change f ((TorusSymbol.unitsTensorPointEquiv hT) (Additive.ofMul a.toMul ⊗ₜ y)).toMul =
          g ((TorusSymbol.unitsTensorPointEquiv hT) (Additive.ofMul a.toMul ⊗ₜ y)).toMul
        simpa only [TorusSymbol.unitsTensorPointEquiv_tmul, toMul_ofMul] using h y a.toMul
    | add t s ht hs => simp only [map_add, toMul_add, map_mul, ht, hs]
  simpa only [LinearEquiv.apply_symm_apply, toMul_ofMul] using
    ht (φ.symm (Additive.ofMul x))

/-- The tensor symbol of a bilinear form and a pairing as a bimultiplicative map on points. -/
private def symbolHom (hT : IsSplitTorus T.toGrp) (B : LinearMap.BilinForm ℤ Y)
    {C : Type*} [CommGroup C] (h : Fˣ →* Fˣ →* C) : Points →* Points →* C :=
  MonoidHom.mk'
    (fun x => MonoidHom.mk' (TorusSymbol.symbol hT B h x) (TorusSymbol.symbol_mul_right hT B h x))
    fun x y => MonoidHom.ext (TorusSymbol.symbol_mul_left hT B h x y)

/-- The tensor symbol for the pairing of a Steinberg symbol `s` is the image under
`MilnorK2.lift s` of the tensor symbol for the universal symbol `{a, b}`. -/
theorem lift_symbol_toPairing (hT : IsSplitTorus T.toGrp) (B : LinearMap.BilinForm ℤ Y)
    (s : SteinbergSymbol F A) (x z : Points) :
    MilnorK2.lift s (TorusSymbol.symbol hT B (MilnorK2.symbol F).toPairing x z) =
      TorusSymbol.symbol hT B s.toPairing x z := by
  have h1 (z' : Y) (b : Fˣ) :
      (MilnorK2.lift s).comp
          ((symbolHom hT B (MilnorK2.symbol F).toPairing).flip
            (TorusSymbol.cocharacterPoint z' b)) =
        (symbolHom hT B s.toPairing).flip (TorusSymbol.cocharacterPoint z' b) := by
    apply pointHom_ext hT
    intro y a
    change MilnorK2.lift s (TorusSymbol.symbol hT B (MilnorK2.symbol F).toPairing
        (TorusSymbol.cocharacterPoint y a) (TorusSymbol.cocharacterPoint z' b)) =
      TorusSymbol.symbol hT B s.toPairing
        (TorusSymbol.cocharacterPoint y a) (TorusSymbol.cocharacterPoint z' b)
    rw [TorusSymbol.symbol_cocharacterPoint, TorusSymbol.symbol_cocharacterPoint, map_zpow,
      SteinbergSymbol.toPairing_apply, SteinbergSymbol.toPairing_apply, MilnorK2.lift_symbol]
  have h2 : (MilnorK2.lift s).comp (symbolHom hT B (MilnorK2.symbol F).toPairing x) =
      symbolHom hT B s.toPairing x := by
    apply pointHom_ext hT
    intro z' b
    exact DFunLike.congr_fun (h1 z' b) x
  exact DFunLike.congr_fun h2 z

variable (hT : IsSplitTorus T.toGrp) {Q : QuadraticForm ℤ (cocharacterLattice T)}
  (D : Bisector Q) (s : SteinbergSymbol F A)

/-- The cochain data of the map of covers: `MilnorK2.lift s` on coefficients, the identity on
points and the trivial cochain. -/
def pushoutMapData :
    MapData (cocycle hT D) (TorusSymbol.normalizedCocycle hT D.form s.toPairing)
      (MilnorK2.lift s) (MonoidHom.id Points) where
  cochain _ := 1
  equivariant _ _ := rfl
  compatible x z := by
    change MilnorK2.lift s (TorusSymbol.symbol hT D.form (MilnorK2.symbol F).toPairing x z) * 1 =
      1 * 1 * TorusSymbol.symbol hT D.form s.toPairing x z
    rw [lift_symbol_toPairing, mul_one, one_mul, one_mul]

/-- The homomorphism from the cover of `T(F)` by `MilnorK2 F` to the cover by `A` attached to
the Steinberg symbol `s`: `(k, x) ↦ (MilnorK2.lift s k, x)`. -/
def pushoutMap : Extension hT D →* TorusSymbol.Extension hT D.form s.toPairing :=
  (pushoutMapData hT D s).toMonoidHom

theorem pushoutMap_left (t : Extension hT D) :
    (pushoutMap hT D s t).left = MilnorK2.lift s t.left :=
  mul_one _

theorem pushoutMap_right (t : Extension hT D) : (pushoutMap hT D s t).right = t.right :=
  rfl

/-- On the kernels the map of covers is `MilnorK2.lift s`. -/
@[simp] theorem pushoutMap_inl (k : MilnorK2 F) :
    pushoutMap hT D s ((groupExtension hT D).inl k) =
      TorusSymbol.inclusion hT D.form s.toPairing (MilnorK2.lift s k) :=
  (pushoutMapData hT D s).toMonoidHom_inl k

/-- The map of covers lies over the identity of `T(F)`. -/
@[simp] theorem projection_pushoutMap (t : Extension hT D) :
    TorusSymbol.projection hT D.form s.toPairing (pushoutMap hT D s t) =
      (groupExtension hT D).rightHom t :=
  rfl

/-- The map of covers carries the distinguished section to the distinguished section. -/
@[simp] theorem pushoutMap_sectionMap (x : Points) :
    pushoutMap hT D s (sectionMap hT D x) = TorusSymbol.sectionMap hT D.form s.toPairing x := by
  apply Extension.ext
  · rw [pushoutMap_left]
    exact map_one _
  · rfl

/-- The map of covers is surjective when `MilnorK2.lift s` is, that is, when the values of the
symbol `s` generate its coefficient group. -/
theorem pushoutMap_surjective (hs : Function.Surjective (MilnorK2.lift s)) :
    Function.Surjective (pushoutMap hT D s) :=
  (pushoutMapData hT D s).surjective hs Function.surjective_id

/-- The kernel of the map of covers is the image of the kernel of `MilnorK2.lift s`. -/
theorem ker_pushoutMap :
    (pushoutMap hT D s).ker = (MilnorK2.lift s).ker.map (groupExtension hT D).inl := by
  ext t
  rw [MonoidHom.mem_ker, Subgroup.mem_map]
  constructor
  · intro ht
    have hr : t.right = 1 := congrArg Extension.right ht
    have hl : MilnorK2.lift s t.left = 1 := by
      rw [← pushoutMap_left]
      exact congrArg Extension.left ht
    refine ⟨t.left, hl, ?_⟩
    apply Extension.ext
    · rfl
    · exact hr.symm
  · rintro ⟨k, hk, rfl⟩
    rw [pushoutMap_inl, MonoidHom.mem_ker.mp hk, map_one]

/-- `MilnorK2.lift s` as a homomorphism into the centre of the commutative group `A`. -/
def liftCenter : MilnorK2 F →* Subgroup.center A :=
  (MilnorK2.lift s).codRestrict _ fun _ => Subgroup.mem_center_iff.mpr fun _ => mul_comm _ _

@[simp] theorem coe_liftCenter (k : MilnorK2 F) : (liftCenter s k : A) = MilnorK2.lift s k :=
  rfl

/-- The push-out of the cover of `T(F)` by `MilnorK2 F` along `MilnorK2.lift s`. -/
abbrev Pushout : Type _ :=
  CentralPushout (groupExtension hT D) (central hT D) (liftCenter s)

private theorem pushoutLift_comm (a : A) (e : Extension hT D) :
    Commute (TorusSymbol.inclusion hT D.form s.toPairing a) (pushoutMap hT D s e) :=
  TorusSymbol.inclusion_central hT D.form s.toPairing a (pushoutMap hT D s e)

private theorem pushoutLift_agree :
    (TorusSymbol.inclusion hT D.form s.toPairing).comp
        ((Subgroup.center A).subtype.comp (liftCenter s)) =
      (pushoutMap hT D s).comp (groupExtension hT D).inl :=
  MonoidHom.ext fun k => (pushoutMap_inl hT D s k).symm

/-- The comparison homomorphism from the push-out to the cover by `A` attached to `s`:
the class of `(a, e)` goes to `a · pushoutMap e`. -/
def pushoutLift : Pushout hT D s →* TorusSymbol.Extension hT D.form s.toPairing :=
  centralPushoutLift (groupExtension hT D) (central hT D) (liftCenter s)
    (TorusSymbol.inclusion hT D.form s.toPairing) (pushoutMap hT D s)
    (pushoutLift_comm hT D s) (pushoutLift_agree hT D s)

theorem pushoutLift_quotient (a : A) (e : Extension hT D) :
    pushoutLift hT D s
        (centralPushoutQuotient (groupExtension hT D) (central hT D) (liftCenter s) (a, e)) =
      TorusSymbol.inclusion hT D.form s.toPairing a * pushoutMap hT D s e :=
  rfl

/-- The comparison homomorphism commutes with the projections to `T(F)`. -/
theorem projection_pushoutLift (z : Pushout hT D s) :
    TorusSymbol.projection hT D.form s.toPairing (pushoutLift hT D s z) =
      centralPushoutProjection (groupExtension hT D) (central hT D) (liftCenter s) z := by
  obtain ⟨⟨a, e⟩, rfl⟩ := QuotientGroup.mk'_surjective _ z
  change TorusSymbol.projection hT D.form s.toPairing
      (TorusSymbol.inclusion hT D.form s.toPairing a * pushoutMap hT D s e) =
    (groupExtension hT D).rightHom e
  rw [map_mul, TorusSymbol.projection_inclusion, one_mul, projection_pushoutMap]

theorem pushoutLift_bijective : Function.Bijective (pushoutLift hT D s) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro z hz
    obtain ⟨⟨a, e⟩, rfl⟩ := QuotientGroup.mk'_surjective _ z
    change TorusSymbol.inclusion hT D.form s.toPairing a * pushoutMap hT D s e = 1 at hz
    have he : (groupExtension hT D).rightHom e = 1 := by
      have h := congrArg (TorusSymbol.projection hT D.form s.toPairing) hz
      rwa [map_mul, TorusSymbol.projection_inclusion, one_mul, projection_pushoutMap,
        map_one] at h
    obtain ⟨k, rfl⟩ : e ∈ (groupExtension hT D).inl.range := by
      rw [(groupExtension hT D).range_inl_eq_ker_rightHom]
      exact he
    rw [pushoutMap_inl, ← map_mul] at hz
    have hak : a * MilnorK2.lift s k = 1 :=
      TorusSymbol.inclusion_injective hT D.form s.toPairing (hz.trans (map_one _).symm)
    apply (QuotientGroup.eq_one_iff _).mpr
    apply (mem_centralPushoutRelation (groupExtension hT D) (central hT D) (liftCenter s) _).mpr
    refine ⟨k, ?_⟩
    rw [coe_liftCenter, ← eq_inv_of_mul_eq_one_left hak]
  · intro t
    refine ⟨centralPushoutQuotient (groupExtension hT D) (central hT D) (liftCenter s)
      (t.left, sectionMap hT D t.right), ?_⟩
    rw [pushoutLift_quotient, pushoutMap_sectionMap]
    exact Extension.inl_mul_sectionMap _ t

/-- The push-out along `MilnorK2.lift s` of the cover of `T(F)` by `MilnorK2 F` is the cover of
`T(F)` by `A` attached to the Steinberg symbol `s`. -/
def pushoutEquiv : Pushout hT D s ≃* TorusSymbol.Extension hT D.form s.toPairing :=
  MulEquiv.ofBijective (pushoutLift hT D s) (pushoutLift_bijective hT D s)

/-- The comparison is the identity on the kernels `A`. -/
@[simp] theorem pushoutEquiv_inl (a : A) :
    pushoutEquiv hT D s
        (centralPushoutInl (groupExtension hT D) (central hT D) (liftCenter s) a) =
      TorusSymbol.inclusion hT D.form s.toPairing a :=
  DFunLike.congr_fun
    (centralPushoutLift_comp_inl (groupExtension hT D) (central hT D) (liftCenter s)
      (TorusSymbol.inclusion hT D.form s.toPairing) (pushoutMap hT D s)
      (pushoutLift_comm hT D s) (pushoutLift_agree hT D s)) a

/-- The comparison carries the image of the cover by K₂ in the push-out to its image under
the map of covers. -/
@[simp] theorem pushoutEquiv_fromOld (e : Extension hT D) :
    pushoutEquiv hT D s
        (centralPushoutFromOld (groupExtension hT D) (central hT D) (liftCenter s) e) =
      pushoutMap hT D s e :=
  DFunLike.congr_fun
    (centralPushoutLift_comp_fromOld (groupExtension hT D) (central hT D) (liftCenter s)
      (TorusSymbol.inclusion hT D.form s.toPairing) (pushoutMap hT D s)
      (pushoutLift_comm hT D s) (pushoutLift_agree hT D s)) e

/-- The comparison lies over the identity of `T(F)`. -/
theorem projection_pushoutEquiv (z : Pushout hT D s) :
    TorusSymbol.projection hT D.form s.toPairing (pushoutEquiv hT D s z) =
      centralPushoutProjection (groupExtension hT D) (central hT D) (liftCenter s) z :=
  projection_pushoutLift hT D s z

end Langlands.Covering.BrylinskiDeligne.TorusK2Cover
