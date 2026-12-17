import Langlands.Ngo.CameralToralPart
import Langlands.Algebra.GroupLikeIntegrality
import Langlands.Ngo.ToralRootPrimeProof
import Langlands.Ngo.RootDiscriminantNonzero
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Character values of the toral part over the toral cover of a flat test

Let `O` be an algebra over the invariant ring `R` of the toral algebra `B`, and let `a` be a
point of `G` with coefficients in `O` fixing the value of the Kostant section at the structure
map of `O`. Over the localization of `B ⊗[R] O` at the root discriminant, the canonical point of
the toral cover is regular, so the image of `a` has a toral part. Its character values are
units of that localization. When `O` is flat over `R` and `a` is multiplicative for a
comultiplication `m` of `O`, these values already lie in `B ⊗[R] O`. The values describe toral
parts after every change of coefficients in which the discriminant becomes a unit. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo

/-- Character values of points of a torus are multiplicative in the point. -/
theorem SplitCharacterPoint.value_mul' {k : Type u} [Field k]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} {A : Type u} [CommRing A] [Algebra k A]
    (χ : characterLattice T) (s s' : Lie.AffinePoints T.toGrp A) :
    SplitCharacterPoint.value χ (s * s') =
      SplitCharacterPoint.value χ s * SplitCharacterPoint.value χ s' := by
  unfold SplitCharacterPoint.value
  rw [MonObj.mul_comp, map_mul]

namespace CameralValues

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)
  (ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G)

set_option hygiene false in
local notation "𝔅" => toralAlgebra k (characterLattice p.torus)
set_option hygiene false in
local notation "ℜ" => toralInvariants k p.rootDatum

/-- The invariant ring and the field act compatibly on the toral algebra. -/
theorem smulCommClass_toralInvariants : SMulCommClass ℜ k 𝔅 := IsScalarTower.to_smulCommClass'

attribute [local instance] smulCommClass_toralInvariants

section Base

variable (O : Type u) [CommRing O] [Algebra k O] [Algebra ℜ O] [IsScalarTower k ℜ O]

/-- The value of the section at the structure map of an algebra over the invariant ring. -/
abbrev baseValue :
    (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k O)) ⟶ Lie.vectorScheme G :=
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (IsScalarTower.toAlgHom k ℜ O)).op ≫ ε

/-- The toral cover included in its tensor product with `O`. -/
abbrev left : 𝔅 →ₐ[k] 𝔅 ⊗[ℜ] O := Algebra.TensorProduct.includeLeft

/-- `O` included in the tensor product, as a map of `k`-algebras. -/
abbrev right : O →ₐ[k] 𝔅 ⊗[ℜ] O :=
  (Algebra.TensorProduct.includeRight : O →ₐ[ℜ] 𝔅 ⊗[ℜ] O).restrictScalars k

/-- The root discriminant in `B ⊗[R] O`. -/
abbrev disc : 𝔅 ⊗[ℜ] O := left p O (rootDiscriminant k p.rootDatum).val

/-- The localization of `B ⊗[R] O` at the root discriminant. -/
abbrev Cover := Localization.Away (disc p O)

/-- The localization map. -/
abbrev coverMap : 𝔅 ⊗[ℜ] O →ₐ[k] Cover p O := IsScalarTower.toAlgHom k _ _

/-- The canonical point of the toral cover over the localization. -/
abbrev coverPoint : 𝔅 →ₐ[k] Cover p O := (coverMap p O).comp (left p O)

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem isUnit_coverPoint : IsUnit (coverPoint p O (rootDiscriminant k p.rootDatum).val) :=
  IsLocalization.Away.algebraMap_isUnit (disc p O)

variable {p ε O}

theorem left_comp_val {A' : Type u} [CommRing A'] [Algebra k A'] (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A') :
    (φ.comp (left p O)).comp (ℜ).val =
      (φ.comp (right p O)).comp (IsScalarTower.toAlgHom k ℜ O) := by
  apply AlgHom.ext
  intro r
  change φ ((r : 𝔅) ⊗ₜ[ℜ] (1 : O)) = φ ((1 : 𝔅) ⊗ₜ[ℜ] algebraMap ℜ O r)
  rw [← Algebra.TensorProduct.algebraMap_apply']
  rfl

variable (ε) in
theorem sectionValue_left {A' : Type u} [CommRing A'] [Algebra k A']
    (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A') :
    sectionValue p ε (φ.comp (left p O)) =
      (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom (φ.comp (right p O))).op ≫
        baseValue p ε O := by
  change (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom ((φ.comp (left p O)).comp (ℜ).val)).op ≫ ε = _
  rw [left_comp_val, ← Category.assoc, ← Functor.map_comp]
  rfl

variable {b : SchemeAction G (Lie.vectorScheme G)} {a : Lie.AffinePoints G O}

theorem act_right (ha : b.act a (baseValue p ε O) = baseValue p ε O) {A' : Type u}
    [CommRing A'] [Algebra k A'] (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A') :
    b.act (Lie.affineMap G (φ.comp (right p O)) a) (sectionValue p ε (φ.comp (left p O))) =
      sectionValue p ε (φ.comp (left p O)) := by
  rw [sectionValue_left, Lie.affineMap_apply, ← b.naturality, ha]

variable (p ε O)

/-- The image of `a` over the localization. -/
abbrev coverElement (a : Lie.AffinePoints G O) : Lie.AffinePoints G (Cover p O) :=
  Lie.affineMap G ((coverMap p O).comp (right p O)) a

open Classical in
/-- The toral part of `a` over the localization, at the canonical point of the toral cover. -/
def toralPart (a : Lie.AffinePoints G O) : Lie.AffinePoints p.torus.toGrp (Cover p O) :=
  if h : ∃ t, IsToralPart p ε (coverPoint p O) (coverElement p O a) t then h.choose else 1

/-- The character values of the toral part, as units of the localization. -/
def coverValues (a : Lie.AffinePoints G O) : Multiplicative (characterLattice p.torus) →* (Cover p O)ˣ :=
  SplitCharacterPoint.valueHom (toralPart p ε O a)

variable {p ε O}
variable {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}

theorem isToralPart_toralPart (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O) :
    IsToralPart p ε (coverPoint p O) (coverElement p O a) (toralPart p ε O a) := by
  have h : ∃ t, IsToralPart p ε (coverPoint p O) (coverElement p O a) t :=
    exists_isToralPart hc hb hχ hε _ (isUnit_coverPoint p O) _ (act_right ha _)
  simp only [toralPart, h, ↓reduceDIte]
  exact h.choose_spec

/-- The extension of a map in which the discriminant becomes a unit to the localization. -/
def coverLift {A' : Type u} [CommRing A'] [Algebra k A'] (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A')
    (hφ : IsUnit (φ (disc p O))) : Cover p O →ₐ[k] A' :=
  IsLocalization.Away.liftAlgHom (disc p O) hφ

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem coverLift_comp {A' : Type u} [CommRing A'] [Algebra k A'] (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A')
    (hφ : IsUnit (φ (disc p O))) : (coverLift φ hφ).comp (coverMap p O) = φ := by
  apply AlgHom.ext
  intro z
  rw [AlgHom.comp_apply, coverLift, IsScalarTower.coe_toAlgHom',
    IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem coverLift_algebraMap {A' : Type u} [CommRing A'] [Algebra k A']
    (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A') (hφ : IsUnit (φ (disc p O))) (z : 𝔅 ⊗[ℜ] O) :
    coverLift φ hφ (algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) z) = φ z :=
  AlgHom.congr_fun (coverLift_comp φ hφ) z

/-- The character values of the image of the toral part under a lift are the images of the
values. -/
theorem value_coverLift_toralPart {A' : Type u} [CommRing A'] [Algebra k A']
    (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A') (hφ : IsUnit (φ (disc p O))) (lam : characterLattice p.torus) :
    (SplitCharacterPoint.value lam
        (Lie.affineMap p.torus.toGrp (A := Cover p O) (coverLift φ hφ) (toralPart p ε O a)) :
        A') =
      coverLift φ hφ (coverValues p ε O a (.ofAdd lam) : Cover p O) := by
  rw [coverValues, SplitCharacterPoint.valueHom_apply, toAdd_ofAdd]
  exact SplitCharacterPoint.value_affineMap (A := Cover p O) (coverLift φ hφ) lam
    (toralPart p ε O a)

/-- The image of the toral part under a lift is a toral part of the image of `a`. -/
theorem isToralPart_coverLift (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O) {A' : Type u} [CommRing A'] [Algebra k A']
    (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A') (hφ : IsUnit (φ (disc p O))) :
    IsToralPart p ε (φ.comp (left p O)) (Lie.affineMap G (φ.comp (right p O)) a)
      (Lie.affineMap p.torus.toGrp (A := Cover p O) (coverLift φ hφ) (toralPart p ε O a)) := by
  have h := (isToralPart_toralPart hc hb hχ hε ha).map (coverLift φ hφ)
  have h1 : (coverLift φ hφ).comp (coverPoint p O) = φ.comp (left p O) := by
    rw [← AlgHom.comp_assoc, coverLift_comp]
  have h2 : Lie.affineMap G (A := Cover p O) (coverLift φ hφ) (coverElement p O a) =
      Lie.affineMap G (φ.comp (right p O)) a := by
    rw [coverElement, ← Lie.affineMap_comp, ← AlgHom.comp_assoc, coverLift_comp]
  rwa [h1, h2] at h

/-- **Characterization of the values.** After any change of coefficients `φ` inverting the
discriminant, the toral part of the image of `a` has character values the images of the
values over the localization. -/
theorem value_eq_coverLift (hc : GoodCharacteristic k p.base) (hb : Lie.RepresentsAdjoint G b)
    (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O) {A' : Type u} [CommRing A'] [Algebra k A']
    (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A') (hφ : IsUnit (φ (disc p O)))
    {t : Lie.AffinePoints p.torus.toGrp A'}
    (ht : IsToralPart p ε (φ.comp (left p O)) (Lie.affineMap G (φ.comp (right p O)) a) t)
    (lam : characterLattice p.torus) :
    (SplitCharacterPoint.value lam t : A') =
      coverLift φ hφ (coverValues p ε O a (.ofAdd lam) : Cover p O) := by
  have hx : IsUnit ((φ.comp (left p O)) (rootDiscriminant k p.rootDatum).val) := by
    rw [AlgHom.comp_apply]
    exact hφ
  rw [IsToralPart.unique hc hb hχ hε hx ht (isToralPart_coverLift hc hb hχ hε ha φ hφ)]
  exact value_coverLift_toralPart φ hφ lam

end Base

section Change

variable {O O' : Type u} [CommRing O] [Algebra k O] [Algebra ℜ O] [IsScalarTower k ℜ O]
  [CommRing O'] [Algebra k O'] [Algebra ℜ O'] [IsScalarTower k ℜ O']

/-- The base change along the toral cover of an algebra map over the invariant ring. -/
abbrev pairMap (f : O →ₐ[ℜ] O') : 𝔅 ⊗[ℜ] O →ₐ[𝔅] 𝔅 ⊗[ℜ] O' :=
  Algebra.TensorProduct.map (AlgHom.id 𝔅 𝔅) f

/-- The base change of `f` followed by the localization at the discriminant. -/
abbrev changeMap (f : O →ₐ[ℜ] O') : 𝔅 ⊗[ℜ] O →ₐ[k] Cover p O' :=
  (coverMap p O').comp ((pairMap p f).restrictScalars k)

omit [Algebra k O] [IsScalarTower k ℜ O] [Algebra k O'] [IsScalarTower k ℜ O'] in
theorem changeMap_apply (f : O →ₐ[ℜ] O') (z : 𝔅 ⊗[ℜ] O) :
    changeMap p f z = algebraMap (𝔅 ⊗[ℜ] O') (Cover p O') (pairMap p f z) := rfl

omit [Algebra k O] [IsScalarTower k ℜ O] [Algebra k O'] [IsScalarTower k ℜ O'] in
theorem changeMap_comp_left (f : O →ₐ[ℜ] O') :
    (changeMap p f).comp (left p O) = coverPoint p O' := by
  apply AlgHom.ext
  intro x
  change algebraMap (𝔅 ⊗[ℜ] O') (Cover p O') (x ⊗ₜ[ℜ] f 1) =
    algebraMap (𝔅 ⊗[ℜ] O') (Cover p O') (x ⊗ₜ[ℜ] 1)
  rw [map_one]

theorem changeMap_comp_right (f : O →ₐ[ℜ] O') :
    (changeMap p f).comp (right p O) =
      (coverMap p O').comp ((right p O').comp (f.restrictScalars k)) := by
  apply AlgHom.ext
  intro x
  rfl

omit [Algebra k O] [IsScalarTower k ℜ O] [Algebra k O'] [IsScalarTower k ℜ O'] in
theorem changeMap_disc (f : O →ₐ[ℜ] O') :
    changeMap p f (disc p O) = algebraMap (𝔅 ⊗[ℜ] O') (Cover p O') (disc p O') :=
  AlgHom.congr_fun (changeMap_comp_left p f) (rootDiscriminant k p.rootDatum).val

omit [Algebra k O] [IsScalarTower k ℜ O] [Algebra k O'] [IsScalarTower k ℜ O'] in
theorem isUnit_changeMap (f : O →ₐ[ℜ] O') : IsUnit (changeMap p f (disc p O)) := by
  rw [changeMap_disc]
  exact isUnit_coverPoint p O'

variable {p ε} {b : SchemeAction G (Lie.vectorScheme G)} {a : Lie.AffinePoints G O}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}

/-- The toral part over `O`, transported along `f`, is a toral part of the image of `a`. -/
theorem isToralPart_change (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O) (f : O →ₐ[ℜ] O') :
    IsToralPart p ε (coverPoint p O')
      (coverElement p O' (Lie.affineMap G (f.restrictScalars k) a))
      (Lie.affineMap p.torus.toGrp (A := Cover p O)
        (coverLift (changeMap p f) (isUnit_changeMap p f)) (toralPart p ε O a)) := by
  have h := isToralPart_coverLift hc hb hχ hε ha (changeMap p f) (isUnit_changeMap p f)
  rwa [changeMap_comp_left, changeMap_comp_right, ← AlgHom.comp_assoc, Lie.affineMap_comp] at h

end Change

section Integral

variable {O : Type u} [CommRing O] [Algebra k O] [Algebra ℜ O] [IsScalarTower k ℜ O]

variable (O) in
/-- The left inclusion of `O` into `O ⊗[R] O`. -/
abbrev pairLeft : O →ₐ[ℜ] O ⊗[ℜ] O := Algebra.TensorProduct.includeLeft

variable (O) in
/-- The right inclusion of `O` into `O ⊗[R] O`. -/
abbrev pairRight : O →ₐ[ℜ] O ⊗[ℜ] O := Algebra.TensorProduct.includeRight

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem smul_eq_algebraMap_mul (r : 𝔅) (y : 𝔅 ⊗[ℜ] O) :
    r • y = algebraMap 𝔅 (𝔅 ⊗[ℜ] O) r * y :=
  Algebra.smul_def r y

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem disc_eq_algebraMap :
    disc p O = algebraMap 𝔅 (𝔅 ⊗[ℜ] O) (rootDiscriminant k p.rootDatum).val := rfl

omit [Algebra k O] [IsScalarTower k ℜ O] in
/-- Over a flat algebra, the localization at the discriminant is injective. -/
theorem algebraMap_cover_injective [Module.Flat ℜ O] (hc : GoodCharacteristic k p.base) :
    Function.Injective (algebraMap (𝔅 ⊗[ℜ] O) (Cover p O)) := by
  have : IsDomain 𝔅 := symmetricAlgebra_domain_over_field k _
  have hδ : IsSMulRegular (𝔅 ⊗[ℜ] O) (rootDiscriminant k p.rootDatum).val :=
    Module.Flat.isSMulRegular_of_isRegular (isRegular_iff_ne_zero.mpr
      (fun h => rootDiscriminant_ne_zero_of_goodCharacteristic hc (Subtype.ext h)))
  have hl : IsLeftRegular (disc p O) := by
    intro y z hyz
    apply hδ
    change (rootDiscriminant k p.rootDatum).val • y = (rootDiscriminant k p.rootDatum).val • z
    rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul, ← disc_eq_algebraMap]
    exact hyz
  have hreg : IsRegular (disc p O) := by
    refine ⟨hl, fun y z hyz => hl ?_⟩
    change disc p O * y = disc p O * z
    rw [mul_comm _ y, mul_comm _ z]
    exact hyz
  exact IsLocalization.injectiveₛ (M := Submonoid.powers (disc p O)) (S := Cover p O)
    (fun _ ⟨n, hn⟩ => hn ▸ hreg.pow n)

/-- The root forms are prime in the toral algebra in good characteristic. -/
theorem prime_toralLinear_root (hc : GoodCharacteristic k p.base) (i : p.rootIndex) :
    Prime (toralLinear k (p.rootDatum.root i)) := by
  obtain ⟨J, _, ⟨e⟩⟩ := p.isSplitTorus
  let f : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) J :=
    CommGroupScheme.isoOfGroupIso e
  let x : characterLattice p.torus ≃ₗ[ℤ] (J → ℤ) :=
    ((characterLattice.congr f).trans (splitTorus.characterLatticeEquiv k J)).toIntLinearEquiv
  let y : cocharacterLattice p.torus ≃ₗ[ℤ] (J → ℤ) :=
    ((cocharacterLattice.congr f).trans (splitTorus.cocharacterLatticeEquiv k J)).toIntLinearEquiv
  have := Module.Free.of_equiv x.symm
  have := Module.Finite.equiv x.symm
  have := Module.Free.of_equiv y.symm
  have := Module.Finite.equiv y.symm
  have : p.rootDatum.IsReduced := p.isReduced
  exact (toralRootPrime k p.rootIndex _ _ p.rootDatum p.base hc).1 i

omit [Algebra k O] [IsScalarTower k ℜ O] in
/-- The comparison of `B ⊗[R] O ⊗[B] B ⊗[R] O` with `B ⊗[R] (O ⊗[R] O)` sends `y ⊗ z` to the
product of the two inclusions. -/
theorem distribBaseChange_symm_tmul_eq (y z : 𝔅 ⊗[ℜ] O) :
    (TensorProduct.AlgebraTensorModule.distribBaseChange ℜ 𝔅 O O).symm (y ⊗ₜ[𝔅] z) =
      pairMap p (pairLeft p O) y * pairMap p (pairRight p O) z := by
  induction y using TensorProduct.inductionOn with
  | add y y' hy hy' => rw [TensorProduct.add_tmul, LinearEquiv.map_add, hy, hy', map_add, add_mul]
  | tmul x o =>
    induction z using TensorProduct.inductionOn with
    | add z z' hz hz' =>
      rw [TensorProduct.tmul_add, LinearEquiv.map_add, hz, hz', map_add, mul_add]
    | tmul x' o' =>
      rw [TensorProduct.AlgebraTensorModule.distribBaseChange_symm_tmul]
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable {p ε} {b : SchemeAction G (Lie.vectorScheme G)} {a : Lie.AffinePoints G O}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}

omit [Algebra k O] [IsScalarTower k ℜ O] in
/-- **Clearing denominators.** Over a flat algebra, an element of the localization at the
discriminant whose three images under a comultiplication `m` and the two inclusions into
`O ⊗[R] O` satisfy the group-like relation comes from a group-like element of `B ⊗[R] O`. -/
theorem exists_eq_of_mul [Module.Flat ℜ O] (hc : GoodCharacteristic k p.base)
    (m : O →ₐ[ℜ] O ⊗[ℜ] O) (U : Cover p O)
    (hU : coverLift (changeMap p m) (isUnit_changeMap p m) U =
      coverLift (changeMap p (pairLeft p O)) (isUnit_changeMap p _) U *
        coverLift (changeMap p (pairRight p O)) (isUnit_changeMap p _) U) :
    ∃ g : 𝔅 ⊗[ℜ] O, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) g = U ∧
      pairMap p m g = pairMap p (pairLeft p O) g * pairMap p (pairRight p O) g := by
  classical
  obtain ⟨n, y, hy⟩ := IsLocalization.Away.surj (disc p O) U
  have hf : ∀ f : O →ₐ[ℜ] O ⊗[ℜ] O,
      coverLift (changeMap p f) (isUnit_changeMap p f) U *
        algebraMap _ (Cover p (O ⊗[ℜ] O)) (disc p (O ⊗[ℜ] O)) ^ n =
      algebraMap _ (Cover p (O ⊗[ℜ] O)) (pairMap p f y) := by
    intro f
    have h := congrArg (coverLift (changeMap p f) (isUnit_changeMap p f)) hy
    have h' : coverLift (changeMap p f) (isUnit_changeMap p f)
        (algebraMap _ (Cover p O) (disc p O) ^ n) =
        algebraMap _ (Cover p (O ⊗[ℜ] O)) (disc p (O ⊗[ℜ] O)) ^ n :=
      (map_pow _ _ n).trans (congrArg (· ^ n)
        ((coverLift_algebraMap _ _ (disc p O)).trans (changeMap_disc p f)))
    exact (congrArg (fun z => coverLift (changeMap p f) (isUnit_changeMap p f) U * z)
      h'.symm).trans ((map_mul _ _ _).symm.trans
        (h.trans ((coverLift_algebraMap _ _ y).trans (changeMap_apply p f y))))
  have hE : pairMap p (pairLeft p O) y * pairMap p (pairRight p O) y =
      pairMap p m y * disc p (O ⊗[ℜ] O) ^ n := by
    apply algebraMap_cover_injective (O := O ⊗[ℜ] O) p hc
    refine (map_mul _ _ _).trans
      (((congrArg₂ (· * ·) (hf (pairLeft p O)).symm (hf (pairRight p O)).symm).trans ?_).trans
        ((congrArg (· * _) (hf m)).trans
          ((congrArg (_ * ·) (map_pow (algebraMap _ (Cover p (O ⊗[ℜ] O)))
            (disc p (O ⊗[ℜ] O)) n).symm).trans (map_mul _ _ _).symm)))
    exact (mul_mul_mul_comm _ _ _ _).trans
      ((congrArg (· * _) hU.symm).trans (mul_assoc _ _ _).symm)
  -- the group-like integrality
  let e := TensorProduct.AlgebraTensorModule.distribBaseChange ℜ 𝔅 O O
  let Δ : (𝔅 ⊗[ℜ] O) →ₗ[𝔅] (𝔅 ⊗[ℜ] O) ⊗[𝔅] (𝔅 ⊗[ℜ] O) :=
    e.toLinearMap ∘ₗ (pairMap p m).toLinearMap
  have hΔ : ∀ z, e.symm (Δ z) = pairMap p m z := fun z => e.symm_apply_apply _
  let _ : Fintype p.rootIndex := Fintype.ofFinite _
  have : IsDomain 𝔅 := symmetricAlgebra_domain_over_field k _
  have hyΔ : ((∏ i ∈ Finset.univ, toralLinear k (p.rootDatum.root i)) ^ n * 1) • Δ y =
      y ⊗ₜ[𝔅] y := by
    rw [mul_one, ← rootDiscriminant_val]
    apply e.symm.injective
    rw [LinearEquiv.map_smul, hΔ, distribBaseChange_symm_tmul_eq, hE, smul_eq_algebraMap_mul,
      map_pow, ← disc_eq_algebraMap, mul_comm]
  obtain ⟨g, hyg, hg⟩ := GroupLikeIntegrality.exists_eq_prod_pow_smul Δ Finset.univ
    (fun i => toralLinear k (p.rootDatum.root i)) (fun i _ => prime_toralLinear_root p hc i) n 1
    hyΔ
  refine ⟨g, ?_, ?_⟩
  · have hu : IsUnit (algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (disc p O) ^ n) :=
      (IsLocalization.Away.algebraMap_isUnit (disc p O)).pow n
    apply hu.mul_right_cancel
    have hy' : g * disc p O ^ n = y := by
      rw [hyg, ← rootDiscriminant_val, smul_eq_algebraMap_mul, map_pow, ← disc_eq_algebraMap,
        mul_comm]
    exact ((congrArg (algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) g * ·)
      (map_pow (algebraMap (𝔅 ⊗[ℜ] O) (Cover p O)) (disc p O) n).symm).trans
        ((map_mul _ _ _).symm.trans (congrArg _ hy'))).trans hy.symm
  · rw [one_smul] at hg
    have h := congrArg e.symm hg
    rwa [hΔ, distribBaseChange_symm_tmul_eq] at h


/-- **Integrality of the values.** If `O` is flat over the invariant ring and `a` is
multiplicative for a comultiplication `m` of `O`, the character values of the toral part lie in
`B ⊗[R] O`, and they are group-like there. -/
theorem exists_algebraMap_eq [Module.Flat ℜ O] (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O) (m : O →ₐ[ℜ] O ⊗[ℜ] O)
    (hmul : Lie.affineMap G (m.restrictScalars k) a =
      Lie.affineMap G ((pairLeft p O).restrictScalars k) a *
        Lie.affineMap G ((pairRight p O).restrictScalars k) a)
    (lam : characterLattice p.torus) :
    ∃ g : 𝔅 ⊗[ℜ] O, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) g = coverValues p ε O a (.ofAdd lam) ∧
      pairMap p m g = pairMap p (pairLeft p O) g * pairMap p (pairRight p O) g := by
  -- the values are multiplicative after the change to `O ⊗[R] O`
  have hU : coverLift (changeMap p m) (isUnit_changeMap p m)
        (coverValues p ε O a (.ofAdd lam) : Cover p O) =
      coverLift (changeMap p (pairLeft p O)) (isUnit_changeMap p _)
          (coverValues p ε O a (.ofAdd lam) : Cover p O) *
        coverLift (changeMap p (pairRight p O)) (isUnit_changeMap p _)
          (coverValues p ε O a (.ofAdd lam) : Cover p O) := by
    have hx := isUnit_coverPoint p (O ⊗[ℜ] O)
    have hmt := isToralPart_change hc hb hχ hε ha m
    have e1 : coverElement p (O ⊗[ℜ] O) (Lie.affineMap G (m.restrictScalars k) a) =
        coverElement p (O ⊗[ℜ] O) (Lie.affineMap G ((pairLeft p O).restrictScalars k) a) *
          coverElement p (O ⊗[ℜ] O) (Lie.affineMap G ((pairRight p O).restrictScalars k) a) :=
      (congrArg (coverElement p (O ⊗[ℜ] O)) hmul).trans (map_mul _ _ _)
    rw [e1] at hmt
    have ht := (isToralPart_change hc hb hχ hε ha (pairLeft p O)).mul
      (isToralPart_change hc hb hχ hε ha (pairRight p O))
    have e := IsToralPart.unique hc hb hχ hε hx hmt ht
    have em := value_coverLift_toralPart (ε := ε) (a := a) (changeMap p m)
      (isUnit_changeMap p m) lam
    have eL := value_coverLift_toralPart (ε := ε) (a := a) (changeMap p (pairLeft p O))
      (isUnit_changeMap p _) lam
    have eR := value_coverLift_toralPart (ε := ε) (a := a) (changeMap p (pairRight p O))
      (isUnit_changeMap p _) lam
    exact em.symm.trans
      ((congrArg (fun t => (SplitCharacterPoint.value lam t : Cover p (O ⊗[ℜ] O))) e).trans
        ((congrArg Units.val (SplitCharacterPoint.value_mul' lam _ _)).trans
          ((Units.val_mul _ _).trans (congrArg₂ (· * ·) eL eR))))
  exact exists_eq_of_mul hc m _ hU

/-- **The values as a homomorphism.** If `O` is flat over the invariant ring and `a` is
multiplicative for a comultiplication `m` of `O`, there is a homomorphism from the characters to
the units of `B ⊗[R] O` whose values map to the character values of the toral part over the
localization, and these values are group-like for `m`. -/
theorem exists_values [Module.Flat ℜ O] (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O) (m : O →ₐ[ℜ] O ⊗[ℜ] O)
    (hmul : Lie.affineMap G (m.restrictScalars k) a =
      Lie.affineMap G ((pairLeft p O).restrictScalars k) a *
        Lie.affineMap G ((pairRight p O).restrictScalars k) a) :
    ∃ v : Multiplicative (characterLattice p.torus) →* (𝔅 ⊗[ℜ] O)ˣ,
      ∀ lam, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (v lam : 𝔅 ⊗[ℜ] O) =
          (coverValues p ε O a lam : Cover p O) ∧
        pairMap p m (v lam : 𝔅 ⊗[ℜ] O) =
          pairMap p (pairLeft p O) (v lam : 𝔅 ⊗[ℜ] O) *
            pairMap p (pairRight p O) (v lam : 𝔅 ⊗[ℜ] O) := by
  choose g hg hgm using fun lam : Multiplicative (characterLattice p.torus) =>
    exists_algebraMap_eq hc hb hχ hε ha m hmul (Multiplicative.toAdd lam)
  have hg' : ∀ lam, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (g lam) =
      (coverValues p ε O a lam : Cover p O) := hg
  have hinj := algebraMap_cover_injective (O := O) p hc
  let g' : Multiplicative (characterLattice p.torus) →* 𝔅 ⊗[ℜ] O :=
    { toFun := g
      map_one' := hinj ((hg' 1).trans ((congrArg Units.val (map_one (coverValues p ε O a))).trans
        (Units.val_one.trans (map_one _).symm)))
      map_mul' := fun x y => hinj ((hg' (x * y)).trans
        ((congrArg Units.val (map_mul (coverValues p ε O a) x y)).trans
          ((Units.val_mul _ _).trans
            ((congrArg₂ (· * ·) (hg' x).symm (hg' y).symm).trans (map_mul _ _ _).symm)))) }
  exact ⟨g'.toHomUnits, fun lam => ⟨hg' lam, hgm lam⟩⟩

/-- **Values after a change of coefficients.** If `v` maps to the value of a character `lam`
over the localization, then after any change of coefficients `φ` inverting the discriminant the
toral part of the image of `a` takes the value `φ v` at `lam`. -/
theorem value_eq_of_algebraMap (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O) {lam : characterLattice p.torus}
    {v : 𝔅 ⊗[ℜ] O}
    (hv : algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) v = (coverValues p ε O a (.ofAdd lam) : Cover p O))
    {A' : Type u} [CommRing A'] [Algebra k A'] (φ : 𝔅 ⊗[ℜ] O →ₐ[k] A')
    (hφ : IsUnit (φ (disc p O))) {t : Lie.AffinePoints p.torus.toGrp A'}
    (ht : IsToralPart p ε (φ.comp (left p O)) (Lie.affineMap G (φ.comp (right p O)) a) t) :
    (SplitCharacterPoint.value lam t : A') = φ v :=
  (value_eq_coverLift hc hb hχ hε ha φ hφ ht lam).trans
    ((congrArg (coverLift φ hφ) hv.symm).trans (coverLift_algebraMap φ hφ v))

end Integral

end CameralValues

end Langlands.Ngo
