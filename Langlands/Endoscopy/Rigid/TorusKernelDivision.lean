import Langlands.Endoscopy.Rigid.TorusRestrictionUnique
import Langlands.GroupScheme.Torus.BoundedExponentSubgroup
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.AffineCartierSmoothProof
import Langlands.GroupScheme.Torus.KernelCocharacters
import Langlands.GroupScheme.Torus.RelativeTorusMultiplicativeType
import Langlands.GroupScheme.Torus.Multiplication
import Langlands.GroupScheme.Torus.FiniteImage
import Langlands.GroupScheme.Multiplicative
import Langlands.AbelianScheme.AlgClosedIsogenyPointLifting

/-! # Enlarging the finite subgroup of an object of `𝒯` along `q ≫ [N]` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F : Type u} [Field F]

section Geometry

/-- Over a field of characteristic `0`, two morphisms out of an affine group scheme of finite
type into a separated scheme agree once they agree on the points with values in an
algebraically closed extension. -/
theorem hom_ext_of_affinePoints (K : Type u) [Field K] [Algebra F K] [IsAlgClosed K] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} {Y : Over (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsSeparated Y.hom] (f g : G.X ⟶ Y)
    (h : ∀ x : G.affinePoints (CommAlgCat.of F K), x ≫ f = x ≫ g) : f = g := by
  have := AffineCartierSmoothProof.isReduced G
  exact SplitExistence.ext_of_extPoints K f g h

/-- A closed subgroup of a torus over a field is finite once one positive power kills all its
points. -/
theorem isFinite_of_isTorus_of_uniformPower {T H : GroupScheme (Spec (CommRingCat.of F))}
    (hT : IsTorus T) (i : H ⟶ T) (hi : IsClosedSubgroup i) (n : ℕ) (hn : 0 < n)
    (hpow : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ H.X), x ^ n = 1) :
    IsFinite H.X.hom := by
  obtain ⟨E, _, _, hE⟩ := hT
  let b := Spec.map (CommRingCat.ofHom (algebraMap F E))
  have hfin : IsFinite ((GroupScheme.baseChange b).obj H).X.hom :=
    hE.isRelativeDiagonalizable.isFinite_closedSubgroup_of_uniformPower
      ((GroupScheme.baseChange b).map i) (hi.baseChange b) n hn
      (uniformPower_baseChange b n hpow)
  change IsFinite (pullback.snd H.X.hom b) at hfin
  obtain ⟨hsb, hfb, hqcb⟩ := fieldExtension_fpqc F E
  exact MorphismProperty.of_pullback_snd_of_descendsAlong
    (P := @IsFinite) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) ⟨⟨hsb, hfb⟩, hqcb⟩ hfin

/-- On points, `q ≫ [N]` is the `N`-th power of `q`. -/
theorem comp_groupHom_comp_nsmul {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) (N : ℕ) {U : Over (Spec (CommRingCat.of F))} (x : U ⟶ S.X) :
    x ≫ (CommGroupScheme.groupHom (q ≫ (N • 𝟙 Sbar))).hom.hom =
      (x ≫ (CommGroupScheme.groupHom q).hom.hom) ^ N := by
  rw [comp_groupHom_comp, ← natCast_zsmul, comp_groupHom_zsmul, zpow_natCast]
  rfl

end Geometry

section Kernel

variable {S : Scheme.{u}} {G H Z : GroupScheme S}

/-- A homomorphism `z` with `f ∘ z = 1` factors through the kernel of `f`. -/
theorem exists_comp_kernelι (f : G ⟶ H) (z : Z ⟶ G) (h : z.hom.hom ≫ f.hom.hom = 1) :
    ∃ g : Z ⟶ GroupScheme.kernel f, g ≫ kernelι f = z := by
  have hmem (T : Over S) (x : T ⟶ Z.X) :
      ((yonedaGrp.map z).app (.op T)).hom x ∈ ((yonedaGrp.map f).app (.op T)).hom.ker := by
    change (x ≫ z.hom.hom) ≫ f.hom.hom = 1
    rw [Category.assoc, h, MonObj.comp_one]
  let φ : ∀ T : Over S, (T ⟶ Z.X) →* (T ⟶ (GroupScheme.kernel f).X) := fun T =>
    (kernelPointsEquiv f T).symm.toMonoidHom.comp
      (((yonedaGrp.map z).app (.op T)).hom.codRestrict _ (hmem T))
  have hφ (T : Over S) (x : T ⟶ Z.X) : φ T x ≫ (kernelι f).hom.hom = x ≫ z.hom.hom := by
    rw [← kernelPointsEquiv_val]
    change (kernelPointsEquiv f T ((kernelPointsEquiv f T).symm _)).val = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  have hnat : ∀ {T T' : Over S} (a : T' ⟶ T) (x : T ⟶ Z.X), φ T' (a ≫ x) = a ≫ φ T x := by
    intro T T' a x
    apply (cancel_mono (kernelι f).hom.hom).mp
    rw [hφ, Category.assoc, Category.assoc, hφ]
  refine ⟨homOfPoints φ hnat, Grp.hom_ext _ _ ?_⟩
  have h1 := comp_homOfPoints φ hnat Z.X (𝟙 Z.X)
  rw [Category.id_comp] at h1
  change (homOfPoints φ hnat).hom.hom ≫ (kernelι f).hom.hom = z.hom.hom
  rw [h1, hφ, Category.id_comp]

end Kernel

section Object

variable {K : Type u} [Field K] [Algebra F K]

/-- The homomorphism `q ≫ [N] : S → S̄`. -/
abbrev divisionHom (X : TorusObject F) (N : ℕ) : X.S.toGrp ⟶ X.Sbar.toGrp :=
  CommGroupScheme.groupHom (X.q ≫ (N • 𝟙 X.Sbar))

variable (X : TorusObject F) (hX : X.IsValid K) (N : ℕ)
include hX

/-- For a valid object, `q ≫ [N]` kills the finite subgroup `Z`. -/
theorem z_comp_divisionHom [IsAlgClosed K] [CharZero F] :
    X.z.hom.hom ≫ (divisionHom X N).hom.hom = 1 := by
  have := hX.finite
  have := SplittingAssembly.isAffine_of_isTorus _ hX.isTorus_bar
  apply hom_ext_of_affinePoints K
  intro x
  rw [← Category.assoc, comp_groupHom_comp_nsmul, MonObj.comp_one]
  have hmem : x ≫ X.z.hom.hom ∈ pointSubgroup K X.z := ⟨x, affinePointsTarget_apply _ _ _ _⟩
  have h1 := (hX.ker _).mpr hmem
  rw [affinePointsTarget_apply] at h1
  rw [h1, one_pow]

/-- A `K`-point of `S` killed by `q ≫ [N]` has its `N`-th power in `Z(K)`. -/
theorem pow_mem_pointSubgroup (w : affinePoints X.S.toGrp (CommAlgCat.of F K))
    (hw : w ≫ (divisionHom X N).hom.hom = 1) : w ^ N ∈ pointSubgroup K X.z := by
  apply (hX.ker _).mp
  rw [map_pow, affinePointsTarget_apply, ← comp_groupHom_comp_nsmul, hw]

/-- A `K`-point of `ker(q ≫ [N])` is killed by `N · |Z(K)|`. -/
theorem kernel_point_pow_eq_one
    (y : affinePoints (GroupScheme.kernel (divisionHom X N)) (CommAlgCat.of F K)) :
    y ^ (N * Nat.card (pointSubgroup K X.z)) = 1 := by
  let T := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))
  have hw : (y ≫ (kernelι (divisionHom X N)).hom.hom) ≫ (divisionHom X N).hom.hom = 1 :=
    (kernelPointsEquiv (divisionHom X N) T y).property
  have hmem := pow_mem_pointSubgroup X hX N _ hw
  have hc : (⟨_, hmem⟩ : pointSubgroup K X.z) ^ Nat.card (pointSubgroup K X.z) = 1 :=
    pow_card_eq_one'
  have hc' := congrArg Subtype.val hc
  rw [Subgroup.coe_pow, ← pow_mul] at hc'
  apply (cancel_mono (kernelι (divisionHom X N)).hom.hom).mp
  rw [MonObj.pow_comp, MonObj.one_comp]
  exact hc'

set_option backward.isDefEq.respectTransparency false in
/-- `[ker(q ≫ [N]) → S]` with quotient map `q ≫ [N]` is again a valid object of `𝒯`. -/
theorem division_isValid [IsAlgClosed K] [CharZero F] (hN : 0 < N) :
    TorusObject.IsValid ⟨GroupScheme.kernel (divisionHom X N), X.S, X.Sbar,
      kernelι (divisionHom X N), X.q ≫ (N • 𝟙 X.Sbar)⟩ K := by
  have := SplittingAssembly.isAffine_of_isTorus _ hX.isTorus
  have := SplittingAssembly.isAffine_of_isTorus _ hX.isTorus_bar
  have : Smooth X.S.toGrp.X.hom := IsTorus.smooth hX.isTorus
  have : Smooth X.Sbar.toGrp.X.hom := IsTorus.smooth hX.isTorus_bar
  have : IsAffineHom (GroupScheme.kernel (divisionHom X N)).X.hom := by
    rw [← Over.w (kernelι (divisionHom X N)).hom.hom]
    infer_instance
  have : LocallyOfFiniteType (GroupScheme.kernel (divisionHom X N)).X.hom := by
    rw [← Over.w (kernelι (divisionHom X N)).hom.hom]
    infer_instance
  have := finite_pointSubgroup X hX
  have hc : 0 < Nat.card (pointSubgroup K X.z) := Nat.card_pos
  have hid : (𝟙 (GroupScheme.kernel (divisionHom X N)).X) ^
      (N * Nat.card (pointSubgroup K X.z)) = 1 := by
    apply hom_ext_of_affinePoints K
    intro y
    rw [MonObj.comp_pow, Category.comp_id, MonObj.comp_one]
    exact kernel_point_pow_eq_one X hX N y
  have hpow : ∀ (U : Over (Spec (CommRingCat.of F)))
      (x : U ⟶ (GroupScheme.kernel (divisionHom X N)).X),
      x ^ (N * Nat.card (pointSubgroup K X.z)) = 1 := by
    intro U x
    rw [← Category.comp_id x, ← MonObj.comp_pow, hid, MonObj.comp_one]
  let T := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F K))
  refine ⟨hX.isTorus, hX.isTorus_bar, kernelι_mono _, ?_, ?_, ?_⟩
  · exact isFinite_of_isTorus_of_uniformPower hX.isTorus (kernelι (divisionHom X N))
      (kernelι_isClosedImmersion _) _ (Nat.mul_pos hN hc) hpow
  · show Function.Surjective (affinePointsTarget X.S.toGrp (divisionHom X N) (CommAlgCat.of F K))
    intro s
    obtain ⟨-, hsu⟩ := IsTorus.flat_and_surjective_multiplication (T := X.Sbar)
      hX.isTorus_bar (n := (N : ℤ)) (by exact_mod_cast hN.ne')
    let m := (multiplication X.Sbar.toGrp (N : ℤ)).hom.hom
    have : LocallyOfFiniteType (m.left ≫ X.Sbar.toGrp.X.hom) := by
      rw [Over.w]
      infer_instance
    have : LocallyOfFiniteType m.left := locallyOfFiniteType_of_comp _ X.Sbar.toGrp.X.hom
    obtain ⟨a, ha⟩ :=
      Langlands.exists_point_lift_of_locallyOfFiniteType_surjective (K := K) m.left s.left
    let t : affinePoints X.Sbar.toGrp (CommAlgCat.of F K) :=
      Over.homMk a (by rw [← Over.w s, ← ha, Category.assoc, Over.w])
    have ht : t ^ N = s := by
      rw [← zpow_natCast, ← points_multiplication]
      exact Over.OverMorphism.ext ha
    obtain ⟨w, hw⟩ := hX.surjective t
    refine ⟨w, ?_⟩
    rw [affinePointsTarget_apply] at hw ⊢
    change w ≫ (divisionHom X N).hom.hom = s
    rw [comp_groupHom_comp_nsmul, hw, ht]
  · intro g
    change affinePointsTarget X.S.toGrp (divisionHom X N) (CommAlgCat.of F K) g = 1 ↔
      g ∈ pointSubgroup K (kernelι (divisionHom X N))
    rw [affinePointsTarget_apply]
    constructor
    · intro hg
      refine ⟨(kernelPointsEquiv (divisionHom X N) T).symm ⟨g, hg⟩, ?_⟩
      rw [affinePointsTarget_apply, ← kernelPointsEquiv_val, MulEquiv.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      rw [affinePointsTarget_apply]
      exact (kernelPointsEquiv (divisionHom X N) T y).property

/-- Every valid object `[Z → S]` maps by `(Z → Z', id_S)` to a valid object `[Z' → S]` whose
quotient map is `q ≫ [N]`, for every `N > 0`: take `Z' = ker(q ≫ [N])`. -/
theorem exists_division [IsAlgClosed K] [CharZero F] (hN : 0 < N) :
    ∃ (Z' : GroupScheme (Spec (CommRingCat.of F))) (z' : Z' ⟶ X.S.toGrp) (g : X.Z ⟶ Z'),
      TorusObject.IsValid ⟨Z', X.S, X.Sbar, z', X.q ≫ (N • 𝟙 X.Sbar)⟩ K ∧
        X.z ≫ CommGroupScheme.groupHom (𝟙 X.S) = g ≫ z' := by
  obtain ⟨g, hg⟩ := exists_comp_kernelι (divisionHom X N) X.z (z_comp_divisionHom X hX N)
  refine ⟨_, _, g, division_isValid X hX N hN, ?_⟩
  rw [hg]
  exact Category.comp_id X.z

end Object

end Langlands.Endoscopy.Rigid
