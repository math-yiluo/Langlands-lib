import Langlands.Endoscopy.Rigid.TateNakayamaStatement
import Langlands.Ngo.Counting.TorusComparisonProof
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Uniqueness of `ι` for tori: the group-theoretic part (Kaletha §4.2)

Lemmas on `H¹(u → W, Z → G)` for commutative coefficients, and the reduction
`TorusFamily.eq_of_restrict_eq_of_division` of the uniqueness of Kaletha's isomorphism
`Ȳ_{+,tor} → H¹(u → W, Z → S)` to the agreement of restrictions to `u` and to the existence
of the objects `[Z' → S]` with quotient map `q ≫ [N]`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u v

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section Group

variable (W : UExtension F K) {G : Type v} [CommGroup G] [MulDistribMulAction (K ≃ₐ[F] K) G]

theorem RigidH1.one_def (Z : Subgroup G) :
    (1 : RigidH1 W G Z) = RigidH1.mk W (rigidOne W Z) := rfl

theorem RigidH1.mk_inv {Z : Subgroup G} (z : RigidCocycle W G Z) :
    (RigidH1.mk W z)⁻¹ = RigidH1.mk W (rigidInv W Z z) := rfl

/-- Cohomology of rigid cocycles depends only on the underlying cocycles of `W`, not on the
subgroup `Z`. -/
theorem RigidH1.mk_eq_mk_iff_of_val_eq {Z₁ Z₂ : Subgroup G} {a b : RigidCocycle W G Z₁}
    {a' b' : RigidCocycle W G Z₂} (ha : a.val = a'.val) (hb : b.val = b'.val) :
    RigidH1.mk W a = RigidH1.mk W b ↔ RigidH1.mk W a' = RigidH1.mk W b' := by
  unfold RigidH1.mk
  rw [Quotient.eq, Quotient.eq]
  change cohomologySetoid W.carrier G a.val b.val ↔ cohomologySetoid W.carrier G a'.val b'.val
  rw [ha, hb]

theorem RigidH1.exists_pow_val_eq {Z₁ Z₂ : Subgroup G} (a : RigidCocycle W G Z₁)
    (a' : RigidCocycle W G Z₂) (h : a.val = a'.val) (n : ℕ) :
    ∃ (b : RigidCocycle W G Z₁) (b' : RigidCocycle W G Z₂), b.val = b'.val ∧
      RigidH1.mk W b = RigidH1.mk W a ^ n ∧ RigidH1.mk W b' = RigidH1.mk W a' ^ n := by
  induction n with
  | zero => exact ⟨rigidOne W Z₁, rigidOne W Z₂, rfl, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨b, b', hb, e, e'⟩ := ih
    refine ⟨rigidMul W Z₁ b a, rigidMul W Z₂ b' a', ?_, ?_, ?_⟩
    · apply Subtype.ext
      funext w
      change b.val.val w * a.val.val w = b'.val.val w * a'.val.val w
      rw [hb, h]
    · rw [pow_succ, ← e, RigidH1.mk_mul]
    · rw [pow_succ, ← e', RigidH1.mk_mul]

theorem RigidH1.pow_eq_one_iff_of_val_eq {Z₁ Z₂ : Subgroup G} (a : RigidCocycle W G Z₁)
    (a' : RigidCocycle W G Z₂) (h : a.val = a'.val) (n : ℕ) :
    RigidH1.mk W a ^ n = 1 ↔ RigidH1.mk W a' ^ n = 1 := by
  obtain ⟨b, b', hb, e, e'⟩ := RigidH1.exists_pow_val_eq W a a' h n
  rw [← e, ← e', RigidH1.one_def, RigidH1.one_def]
  exact RigidH1.mk_eq_mk_iff_of_val_eq W hb rfl

/-- A rigid cocycle with trivial restriction to `u` is a rigid cocycle for every subgroup. -/
def RigidCocycle.ofRestrictTrivial {Z₁ : Subgroup G} (Z₂ : Subgroup G) (a : RigidCocycle W G Z₁)
    (ha : restrictCocycle W a = 1) : RigidCocycle W G Z₂ :=
  ⟨a.val, a.property.1, 1, ⟨Level.base, 1, rfl⟩, fun _ => Z₂.one_mem, fun x => by
    rw [← restrictCocycle_apply, ha]⟩

theorem restrictCocycle_rigidMul_rigidInv {Z : Subgroup G} (a b : RigidCocycle W G Z)
    (h : restrictCocycle W a = restrictCocycle W b) :
    restrictCocycle W (rigidMul W Z a (rigidInv W Z b)) = 1 := by
  ext x
  change a.val.val (W.incl x) * (b.val.val (W.incl x))⁻¹ = 1
  rw [← restrictCocycle_apply, ← restrictCocycle_apply, h, mul_inv_cancel]

end Group

section Scheme

variable (W : UExtension F K)

/-- The map induced by a morphism `[Z → G] → [Z' → G]` that is the identity on `G` keeps the
underlying cocycle. -/
theorem schemeMap_id_mk {Z G Z' : GroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ G)
    (z' : Z' ⟶ G) (g : Z ⟶ Z') (h : z ≫ 𝟙 G = g ≫ z')
    (a : RigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z)) :
    ∃ b : RigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z'),
      b.val = a.val ∧ schemeMap W z z' (𝟙 G) g h (RigidH1.mk W a) = RigidH1.mk W b := by
  refine ⟨mapRigidCocycle W (G.affinePointsTarget (𝟙 G) (CommAlgCat.of F K))
    (affinePointsTarget_smul (𝟙 G)) _ a, ?_, rfl⟩
  apply Subtype.ext
  funext w
  change a.val.val w ≫ (𝟙 G : G ⟶ G).hom.hom = a.val.val w
  simp

theorem schemeMap_id_eq_one_iff {Z Z' : GroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ S.toGrp)
    (z' : Z' ⟶ S.toGrp) (g : Z ⟶ Z') (h : z ≫ 𝟙 S.toGrp = g ≫ z') (e : SchemeRigidH1 W z) :
    schemeMap W z z' (𝟙 S.toGrp) g h e = 1 ↔ e = 1 := by
  induction e using Quotient.inductionOn with
  | h a =>
    obtain ⟨b, hb, e⟩ := schemeMap_id_mk W z z' g h a
    change schemeMap W z z' (𝟙 S.toGrp) g h (RigidH1.mk W a) = 1 ↔ RigidH1.mk W a = 1
    rw [e, RigidH1.one_def, RigidH1.one_def]
    exact RigidH1.mk_eq_mk_iff_of_val_eq W hb rfl

end Scheme

section Family

variable {W : UExtension F K}

theorem TorusFamily.map_zero {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {iota : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iota) (X : TorusObject F)
    (hX : X.IsValid K) : iota X hX 0 = 1 := by
  have h := hiota.additive X hX 0 0
  rw [add_zero] at h
  exact left_eq_mul.mp h

theorem TorusFamily.map_nsmul {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {iota : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iota) (X : TorusObject F)
    (hX : X.IsValid K) (n : ℕ) (y : YbarPlusTor (K := K) X.q) :
    iota X hX (n • y) = iota X hX y ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, TorusFamily.map_zero hiota]
  | succ n ih => rw [succ_nsmul, hiota.additive, ih, pow_succ]

/-- Every class of `H¹(u → W, Z → S)` is killed by the exponent of `Ȳ_{+,tor}`. -/
theorem TorusFamily.pow_exponent_eq_one
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    {iota : TorusFamily W} (hiota : IsKalethaTorusFamily inv W iota) (X : TorusObject F)
    (hX : X.IsValid K) (e : SchemeRigidH1 W X.z) :
    e ^ AddMonoid.exponent (YbarPlusTor (K := K) X.q) = 1 := by
  obtain ⟨y, rfl⟩ := (iota X hX).surjective e
  rw [← TorusFamily.map_nsmul hiota, AddMonoid.exponent_nsmul_eq_zero, TorusFamily.map_zero hiota]

end Family

section Lattice

omit [IsGalois F K] in
theorem latticeMap_nsmul_id {S : CommGroupScheme (Spec (CommRingCat.of F))} (N : ℕ)
    (y : Ylat F K S) : latticeMap (K := K) (N • 𝟙 S) y = N • y := by
  change y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (N • 𝟙 S) = N • y
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.comp_nsmul, Category.comp_id]

omit [IsGalois F K] in
theorem latticeMap_comp {S S' S'' : CommGroupScheme (Spec (CommRingCat.of F))} (f : S ⟶ S')
    (f' : S' ⟶ S'') (y : Ylat F K S) :
    latticeMap (K := K) (f ≫ f') y = latticeMap f' (latticeMap f y) := by
  change y ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map (f ≫ f') = (y ≫ _) ≫ _
  rw [Functor.map_comp, Category.assoc]

omit [IsGalois F K] in
theorem nsmul_mem_augmentationImage_comp {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) (N : ℕ) {v : Ylat F K Sbar} (hv : v ∈ augmentationImage (K := K) q) :
    N • v ∈ augmentationImage (K := K) (q ≫ (N • 𝟙 Sbar)) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, y, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨σ, y, ?_⟩
    rw [latticeMap_comp, latticeMap_nsmul_id, map_nsmul, smul_sub]
  | zero => rw [smul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

omit [IsGalois F K] in
theorem mk_mem_torsion_comp {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar)
    (N : ℕ) (hN : 0 < N) {ybar : Ylat F K Sbar}
    (h : YbarPlus.mk (K := K) q ybar ∈ Submodule.torsion ℤ (YbarPlus (K := K) q)) :
    YbarPlus.mk (K := K) (q ≫ (N • 𝟙 Sbar)) ybar ∈
      Submodule.torsion ℤ (YbarPlus (K := K) (q ≫ (N • 𝟙 Sbar))) := by
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff _).mp h
  rw [Submodule.mem_torsion_iff]
  have hN' : (N : ℤ) ∈ nonZeroDivisors ℤ := mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hN.ne')
  refine ⟨⟨(N : ℤ) * a, (nonZeroDivisors ℤ).mul_mem hN' a.2⟩, ?_⟩
  change ((N : ℤ) * (a : ℤ)) • YbarPlus.mk _ ybar = 0
  change (a : ℤ) • YbarPlus.mk _ ybar = 0 at ha
  unfold YbarPlus.mk at ha ⊢
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha ⊢
  rw [mul_smul, natCast_zsmul]
  exact nsmul_mem_augmentationImage_comp q N ha

omit [IsGalois F K] in
/-- `Ȳ_{+,tor}` is finite, so its exponent is positive. -/
theorem exponent_ybarPlusTor_pos [IsSepClosure F K] (X : TorusObject F) (hX : X.IsValid K) :
    0 < AddMonoid.exponent (YbarPlusTor (K := K) X.q) := by
  have : Module.Finite ℤ (Ylat F K X.Sbar) :=
    (Langlands.Ngo.Counting.cocharacter_finite_locallyConstant F K X.Sbar hX.isTorus_bar).1
  have : Module.Finite ℤ (YbarPlusTor (K := K) X.q) :=
    Module.Finite.of_injective (Submodule.subtype _) Subtype.val_injective
  have : Finite (YbarPlusTor (K := K) X.q) :=
    Module.finite_of_fg_torsion _ (Submodule.torsion_isTorsion (R := ℤ))
  exact AddMonoid.exponent_pos.mpr AddMonoid.ExponentExists.of_finite

end Lattice

section Assembly

variable {W : UExtension F K}

theorem schemeMap_id_injective {Z Z' : GroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (z : Z ⟶ S.toGrp)
    (z' : Z' ⟶ S.toGrp) (g : Z ⟶ Z') (h : z ≫ 𝟙 S.toGrp = g ≫ z') :
    Function.Injective (schemeMap W z z' (𝟙 S.toGrp) g h) := by
  intro e₁ e₂ he
  induction e₁ using Quotient.inductionOn with
  | h a =>
  induction e₂ using Quotient.inductionOn with
  | h b =>
  obtain ⟨a', ha', ea⟩ := schemeMap_id_mk W z z' g h a
  obtain ⟨b', hb', eb⟩ := schemeMap_id_mk W z z' g h b
  change schemeMap W z z' (𝟙 S.toGrp) g h (RigidH1.mk W a) =
    schemeMap W z z' (𝟙 S.toGrp) g h (RigidH1.mk W b) at he
  change RigidH1.mk W a = RigidH1.mk W b
  rw [ea, eb] at he
  exact (RigidH1.mk_eq_mk_iff_of_val_eq W ha'.symm hb'.symm).mpr he

/-- Uniqueness of `ι`, given that the restrictions to `u` of `ι(y)` and `ι'(y)` agree and that
every object can be divided along `q ≫ [N]`. -/
theorem TorusFamily.eq_of_restrict_eq_of_division
    {inv : cohomology (unitsModule F K) 2 → RationalModIntegers} {iota iota' : TorusFamily W}
    (hiota : IsKalethaTorusFamily inv W iota) (hiota' : IsKalethaTorusFamily inv W iota')
    (hres : ∀ (X : TorusObject F) (hX : X.IsValid K) (y : YbarPlusTor (K := K) X.q)
      (a b : RigidCocycle W (affinePoints X.S.toGrp (CommAlgCat.of F K)) (pointSubgroup K X.z)),
      RigidH1.mk W a = iota X hX y → RigidH1.mk W b = iota' X hX y →
      restrictCocycle W a = restrictCocycle W b)
    (hdiv : ∀ (X : TorusObject F), X.IsValid K → ∀ N : ℕ, 0 < N →
      ∃ (Z' : GroupScheme (Spec (CommRingCat.of F))) (z' : Z' ⟶ X.S.toGrp) (g : X.Z ⟶ Z'),
        TorusObject.IsValid ⟨Z', X.S, X.Sbar, z', X.q ≫ (N • 𝟙 X.Sbar)⟩ K ∧
          X.z ≫ CommGroupScheme.groupHom (𝟙 X.S) = g ≫ z')
    (X : TorusObject F) (hX : X.IsValid K)
    (hN : 0 < AddMonoid.exponent (YbarPlusTor (K := K) X.q)) (y : YbarPlusTor (K := K) X.q) :
    iota X hX y = iota' X hX y := by
  set N := AddMonoid.exponent (YbarPlusTor (K := K) X.q) with hNdef
  obtain ⟨Z', z', g, hX', hz⟩ := hdiv X hX N hN
  set X' : TorusObject F := ⟨Z', X.S, X.Sbar, z', X.q ≫ (N • 𝟙 X.Sbar)⟩ with hX'def
  obtain ⟨ybar, hybar⟩ := Submodule.Quotient.mk_surjective _ y.val
  have hy : YbarPlus.mk X.q ybar = y.val := hybar
  let y'' : YbarPlusTor (K := K) X'.q :=
    ⟨YbarPlus.mk X'.q ybar, mk_mem_torsion_comp X.q N hN (hy ▸ y.property)⟩
  have hq : X.q ≫ (N • 𝟙 X.Sbar) = 𝟙 X.S ≫ X'.q := (Category.id_comp _).symm
  have hy' : YbarPlus.mk X'.q (latticeMap (N • 𝟙 X.Sbar) ybar) = (N • y'').val := by
    rw [latticeMap_nsmul_id]
    rfl
  have e₁ := hiota.natural X X' hX hX' (𝟙 X.S) (N • 𝟙 X.Sbar) g hz hq y (N • y'') ybar hy hy'
  have e₂ := hiota'.natural X X' hX hX' (𝟙 X.S) (N • 𝟙 X.Sbar) g hz hq y (N • y'') ybar hy hy'
  have key : iota X' hX' (N • y'') = iota' X' hX' (N • y'') := by
    rw [TorusFamily.map_nsmul hiota, TorusFamily.map_nsmul hiota']
    obtain ⟨a, ha⟩ := Quotient.exists_rep (iota X' hX' y'')
    obtain ⟨b, hb⟩ := Quotient.exists_rep (iota' X' hX' y'')
    have ha' : RigidH1.mk W a = iota X' hX' y'' := ha
    have hb' : RigidH1.mk W b = iota' X' hX' y'' := hb
    have hc := restrictCocycle_rigidMul_rigidInv W a b (hres X' hX' y'' a b ha' hb')
    have h1 := TorusFamily.pow_exponent_eq_one hiota X hX
      (RigidH1.mk W (RigidCocycle.ofRestrictTrivial W (pointSubgroup K X.z) _ hc))
    have h2 := (RigidH1.pow_eq_one_iff_of_val_eq W
      (RigidCocycle.ofRestrictTrivial W (pointSubgroup K X.z) _ hc)
      (rigidMul W _ a (rigidInv W _ b)) rfl N).mp h1
    rw [← RigidH1.mk_mul, ← RigidH1.mk_inv, ha', hb', mul_pow, inv_pow, mul_inv_eq_one] at h2
    exact h2
  exact schemeMap_id_injective X.z z' g hz (e₁.symm.trans (key.trans e₂))

end Assembly

end Langlands.Endoscopy.Rigid
