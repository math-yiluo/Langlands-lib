import Langlands.GroupScheme.FrobeniusPointRelation
import Langlands.GroupScheme.RootIdempotents
import Langlands.GroupScheme.AffinePointAction
import Langlands.GroupScheme.IdempotentMix
import Langlands.Endoscopy.Weighted.RootsOfUnityTwist
import Langlands.GroupScheme.Torus.MultiplicativeTypeSplitCategory
import Langlands.GroupScheme.Rational.IndependentWeightProductProof

/-! # The action of the roots of unity defined by a Frobenius-compatible automorphism -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.FrobeniusRootsAction

set_option backward.isDefEq.respectTransparency false

open FrobeniusPointRelation IdempotentMix RootIdempotents

variable {k : Type u} [Field k]

set_option hygiene false in
local notation "K" => AlgebraicClosure k
set_option hygiene false in
local notation "ext" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
set_option hygiene false in
local notation "Frob" => FrobeniusTensorDescent.frobenius k K

local instance affineBaseChange {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] : IsAffineHom (ext G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

local instance isAffineLeft {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffine G.X.left :=
  isAffine_of_isAffineHom G.X.hom

variable {G H J : GroupScheme (Spec (CommRingCat.of k))}

/-! ### Morphisms of the base change acting on points -/

section OnPoints

variable {C : Type u} [CommRing C] [Algebra k C] [Algebra K C] [IsScalarTower k K C]

theorem onPoints_id (x : Lie.AffinePoints G C) : onPoints (𝟙 (ext G).X) C x = x := by
  rw [onPoints, Category.comp_id, MulEquiv.apply_symm_apply]

theorem onPoints_comp (f : (ext G).X ⟶ (ext H).X) (g : (ext H).X ⟶ (ext J).X)
    (x : Lie.AffinePoints G C) : onPoints (f ≫ g) C x = onPoints g C (onPoints f C x) := by
  rw [onPoints, onPoints, onPoints, MulEquiv.symm_apply_apply, Category.assoc]

theorem onPoints_powHom_mul (α : Aut (ext G)) (n : ℕ) (x y : Lie.AffinePoints G C) :
    onPoints (FiniteOrderAction.powHom α n) C (x * y) =
      onPoints (FiniteOrderAction.powHom α n) C x *
        onPoints (FiniteOrderAction.powHom α n) C y := by
  rw [onPoints, onPoints, onPoints, map_mul, FiniteOrderAction.mul_powHom, map_mul]

/-- A morphism of the base changes preserves agreement over an idempotent. -/
theorem agreeOn_onPoints [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (f : (ext G).X ⟶ (ext H).X) {e : C} (he : IsIdempotentElem e) {x y : Lie.AffinePoints G C}
    (h : AgreeOn e x y) : AgreeOn e (onPoints f C x) (onPoints f C y) := by
  rw [agreeOn_iff he] at h ⊢
  have hq : (Ideal.Quotient.mkₐ (CommRingCat.of k) (Ideal.span {1 - e}) :
      C →ₐ[k] C ⧸ Ideal.span {1 - e}) =
      (Ideal.Quotient.mkₐ K (Ideal.span {1 - e})).restrictScalars k := rfl
  rw [hq, ← onPoints_naturality, ← onPoints_naturality, ← hq, h]

end OnPoints

/-- Two morphisms of the base changes of affine groups, the source smooth, are equal when
they agree on `K`-points. -/
theorem onPoints_ext [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Smooth G.X.hom]
    {f g : (ext G).X ⟶ (ext H).X}
    (h : ∀ x : Lie.AffinePoints G K, onPoints f K x = onPoints g K x) : f = g := by
  have : Algebra.Smooth k (Coord G) :=
    Diagonalizable.FixedSubgroupSmoothAlgebraBridge.coordinateAlgebra_smooth G
  have : IsReduced (K ⊗[k] Coord G) :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_of_domain K _
  have hU : onPoints f _ (tensorUniversal G) = onPoints g _ (tensorUniversal G) := by
    apply affinePoints_ext (L := K) H
    intro π
    rw [← onPoints_naturality, ← onPoints_naturality, h]
  have hall : ∀ (C : Type u) [CommRing C] [Algebra k C] [Algebra K C] [IsScalarTower k K C]
      (w : Lie.AffinePoints G C), onPoints f C w = onPoints g C w := by
    intro C _ _ _ _ w
    rw [eq_affineMap_tensorUniversal w, onPoints_naturality, onPoints_naturality, hU]
  have key : ∀ (A : Type u) [CommRing A] [Algebra K A] (x : Lie.AffinePoints (ext G) A),
      x ≫ f = x ≫ g := by
    intro A _ _ x
    let _ : Algebra k A := Algebra.compHom A (algebraMap k K)
    have : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have h0 := hall A (Lie.affineBaseChangeEquiv k K G A x)
    rw [onPoints, onPoints, MulEquiv.symm_apply_apply] at h0
    exact (Lie.affineBaseChangeEquiv k K H A).injective h0
  exact (cancel_epi (Lie.coordinateIso (ext G)).hom).mp
    (key (Lie.coordinateAlgebra (ext G)) (Lie.coordinateIso (ext G)).hom)

/-! ### The Frobenius relation for all powers -/

section Frobenius

variable [Fintype k]

/-- The relation `σ ∘ θ = θ ^ q ∘ σ` on `K`-points, for the Frobenius `σ : x ↦ x ^ q` of
`K`. -/
def FrobeniusRelation (θ : Aut (ext G)) : Prop :=
  ∀ x : Lie.AffinePoints G K,
    Lie.affineMap G (Frob).toAlgHom (onPoints (FiniteOrderAction.powHom θ 1) K x) =
      onPoints (FiniteOrderAction.powHom θ (Fintype.card k)) K (Lie.affineMap G (Frob).toAlgHom x)

variable {θ : Aut (ext G)}

theorem frobenius_powHom (hF : FrobeniusRelation θ) (n : ℕ) (x : Lie.AffinePoints G K) :
    Lie.affineMap G (Frob).toAlgHom (onPoints (FiniteOrderAction.powHom θ n) K x) =
      onPoints (FiniteOrderAction.powHom θ (Fintype.card k * n)) K
        (Lie.affineMap G (Frob).toAlgHom x) := by
  induction n generalizing x with
  | zero => rw [FiniteOrderAction.powHom_zero, mul_zero, FiniteOrderAction.powHom_zero,
      onPoints_id, onPoints_id]
  | succ n ih =>
    rw [FiniteOrderAction.powHom_add θ n 1, onPoints_comp, ih, hF, ← onPoints_comp,
      ← FiniteOrderAction.powHom_add, mul_add, mul_one]

theorem tensorFrobenius_powHom [IsAffineHom G.X.hom] [Smooth G.X.hom] (hF : FrobeniusRelation θ)
    (n : ℕ) (B : Type u) [CommRing B] [Algebra k B] (w : Lie.AffinePoints G (K ⊗[k] B)) :
    Lie.affineMap G (tensorFrobenius k B)
        (onPoints (FiniteOrderAction.powHom θ n) (K ⊗[k] B) w) =
      onPoints (FiniteOrderAction.powHom θ (Fintype.card k * n)) (K ⊗[k] B)
        (Lie.affineMap G (tensorFrobenius k B) w) :=
  tensorFrobenius_onPoints _ _ (frobenius_powHom hF n) B w

theorem tensorFrobenius_smul (B : Type u) [CommRing B] [Algebra k B] (c : K) (x : K ⊗[k] B) :
    tensorFrobenius k B (c • x) = Frob c • tensorFrobenius k B x := by
  induction x using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul a b =>
    rw [TensorProduct.smul_tmul', TensorGaloisPoint.coefficientConjugate_tmul,
      TensorGaloisPoint.coefficientConjugate_tmul, TensorProduct.smul_tmul', smul_eq_mul,
      smul_eq_mul, map_mul]
  | add x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]

end Frobenius

/-! ### The generator value of a point of `μ_m` -/

section Units

variable {m : ℕ} [NeZero m] {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B']
  [Algebra k B']

theorem characterValue_nsmul {Z : CommGroupScheme (Spec (CommRingCat.of k))}
    (χ : characterLattice Z) (t : Lie.AffinePoints Z.toGrp B) (n : ℕ) :
    Lie.characterValue (n • χ) t = Lie.characterValue χ t ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, IndependentWeightProduct.characterValue_zero]
  | succ n ih => rw [succ_nsmul, IndependentWeightProduct.characterValue_add, ih, pow_succ]

/-- The value of a `B`-point of `μ_m` at the generator `1 ∈ ℤ/m`. -/
def rootValue (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) : B :=
  (Lie.characterValue
    (DiagonalizableCharacter.evalCharacter (CommRingCat.of k) (ULift.{u} (ZMod m))
      (ULift.up 1)) u : B)

omit [NeZero m] in
theorem rootValue_pow (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) :
    rootValue u ^ m = 1 := by
  have h : m • DiagonalizableCharacter.evalCharacter (CommRingCat.of k) (ULift.{u} (ZMod m))
      (ULift.up 1) = 0 := by
    have h1 : (m • ULift.up.{u} (1 : ZMod m)) = 0 := by
      apply ULift.ext
      simp
    have := map_nsmul (DiagonalizableCharacter.evalCharacterAddHom k (ULift.{u} (ZMod m))) m
      (ULift.up 1)
    rw [h1, map_zero] at this
    exact this.symm
  rw [rootValue, ← Units.val_pow_eq_pow_val, ← characterValue_nsmul, h,
    IndependentWeightProduct.characterValue_zero, Units.val_one]

omit [NeZero m] in
theorem rootValue_one : rootValue (1 : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) = 1 := by
  rw [rootValue, CocharacterDatum.characterValue_one, Units.val_one]

omit [NeZero m] in
theorem rootValue_mul (u u' : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) :
    rootValue (u * u') = rootValue u * rootValue u' := by
  rw [rootValue, CocharacterDatum.characterValue_mul, Units.val_mul]
  rfl

omit [NeZero m] in
theorem rootValue_affineMap (f : B →ₐ[k] B')
    (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) :
    rootValue (Lie.affineMap _ f u) = f (rootValue u) := by
  rw [rootValue, CocharacterDatum.characterValue_affineMap]
  rfl

/-- The generator value of a `B`-point of `μ_m`, in the second factor of `K ⊗[k] B`. -/
def tensorValue (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) : K ⊗[k] B :=
  1 ⊗ₜ rootValue u

omit [NeZero m] in
theorem tensorValue_pow (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) :
    tensorValue u ^ m = 1 := by
  rw [tensorValue, Algebra.TensorProduct.tmul_pow, one_pow, rootValue_pow,
    Algebra.TensorProduct.one_def]

omit [NeZero m] in
theorem tensorValue_one :
    tensorValue (1 : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) = 1 := by
  rw [tensorValue, rootValue_one, Algebra.TensorProduct.one_def]

omit [NeZero m] in
theorem tensorValue_mul (u u' : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) :
    tensorValue (u * u') = tensorValue u * tensorValue u' := by
  rw [tensorValue, tensorValue, tensorValue, rootValue_mul, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul]

/-- The `K`-algebra map `K ⊗[k] B → K ⊗[k] B'` induced by a `k`-algebra map. -/
abbrev tensorMapK (f : B →ₐ[k] B') : K ⊗[k] B →ₐ[K] K ⊗[k] B' :=
  Algebra.TensorProduct.map (AlgHom.id K K) f

theorem tensorMapK_restrictScalars (f : B →ₐ[k] B') :
    (tensorMapK f).restrictScalars k = TensorGaloisPoint.tensorMap k K f := by
  apply Algebra.TensorProduct.ext
  · ext c
    simp [TensorGaloisPoint.tensorMap]
  · ext b
    simp [TensorGaloisPoint.tensorMap]

omit [NeZero m] in
theorem tensorMap_tensorValue (f : B →ₐ[k] B')
    (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) :
    TensorGaloisPoint.tensorMap k K f (tensorValue u) = tensorValue (Lie.affineMap _ f u) := by
  rw [tensorValue, tensorValue, rootValue_affineMap, TensorGaloisPoint.tensorMap,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply]

end Units

/-! ### The construction -/

section Construction

variable [Fintype k] [IsAffineHom G.X.hom] {m : ℕ} [NeZero m] {ζ : K}
variable {B B' : Type u} [CommRing B] [Algebra k B] [CommRing B'] [Algebra k B']
variable (hζ : IsPrimitiveRoot ζ m)
include hζ

theorem coprime_card : Nat.Coprime (Fintype.card k) m := by
  obtain ⟨p, hc, n, hp, hq⟩ := FiniteField.card' k
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hnd : ¬ p ∣ m := fun hd => hζ.neZero'.out ((CharP.cast_eq_zero_iff K p m).mpr hd)
  rw [hq]
  exact Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)

omit [Fintype k] in
theorem completeOrthogonalIdempotents
    (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) :
    CompleteOrthogonalIdempotents (idem (m := m) ζ (tensorValue u)) :=
  completeOrthogonalIdempotents_idem hζ hζ.neZero'.out (tensorValue_pow u)

variable (θ : Aut (ext G))

omit hζ in
/-- The point `θ ^ i (g)` over `K ⊗[k] B`. -/
def piece (g : Lie.AffinePoints G B) (i : ZMod m) : Lie.AffinePoints G (K ⊗[k] B) :=
  onPoints (FiniteOrderAction.powHom θ i.val) (K ⊗[k] B) (TensorGaloisPoint.extend k K B G g)

/-- The point over `K ⊗[k] B` equal to `θ ^ i (g)` over the factor on which the generator value
of `u` is `ζ ^ i`, for every `i`. -/
def glued (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g : Lie.AffinePoints G B) : Lie.AffinePoints G (K ⊗[k] B) :=
  mix G (completeOrthogonalIdempotents hζ u) (piece θ g)

omit [Fintype k] in
theorem agreeOn_glued (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g : Lie.AffinePoints G B) (i : ZMod m) :
    AgreeOn (idem ζ (tensorValue u) i) (glued hζ θ u g) (piece θ g i) :=
  agreeOn_mix _ _ i

omit [Fintype k] in
theorem eq_glued_iff (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g : Lie.AffinePoints G B) (y : Lie.AffinePoints G (K ⊗[k] B)) :
    y = glued hζ θ u g ↔ ∀ i : ZMod m, AgreeOn (idem ζ (tensorValue u) i) y (piece θ g i) :=
  eq_mix_iff _ _ y

variable {θ} (hθ : θ ^ m = 1)
include hθ

omit hζ [Fintype k] [IsAffineHom G.X.hom] [NeZero m] in
theorem powHom_natCast_val (n : ℕ) :
    FiniteOrderAction.powHom θ ((n : ZMod m).val) = FiniteOrderAction.powHom θ n := by
  rw [ZMod.val_natCast, FiniteOrderAction.powHom_mod θ hθ]

omit hζ [Fintype k] [IsAffineHom G.X.hom] [NeZero m] in
theorem powHom_one_val : FiniteOrderAction.powHom θ (1 : ZMod m).val =
    FiniteOrderAction.powHom θ 1 := by
  rw [ZMod.val_one_eq_one_mod, FiniteOrderAction.powHom_mod θ hθ]

omit hζ [Fintype k] [IsAffineHom G.X.hom] [NeZero m] in
theorem piece_natCast (g : Lie.AffinePoints G B) (n : ℕ) :
    piece θ g (n : ZMod m) =
      onPoints (FiniteOrderAction.powHom θ n) (K ⊗[k] B) (TensorGaloisPoint.extend k K B G g) := by
  rw [piece, powHom_natCast_val hθ]

omit hζ [Fintype k] [IsAffineHom G.X.hom] in
theorem onPoints_piece (g : Lie.AffinePoints G B) (a b : ZMod m) :
    onPoints (FiniteOrderAction.powHom θ a.val) (K ⊗[k] B) (piece θ g b) = piece θ g (a + b) := by
  rw [piece, piece, ← onPoints_comp, ← FiniteOrderAction.powHom_add, ZMod.val_add,
    FiniteOrderAction.powHom_mod θ hθ]

omit hζ hθ [Fintype k] [IsAffineHom G.X.hom] [NeZero m] in
theorem piece_of_eq_zero (g : Lie.AffinePoints G B) (i : ZMod m) (hi : i = 0) :
    piece θ g i = TensorGaloisPoint.extend k K B G g := by
  rw [piece, hi, ZMod.val_zero, FiniteOrderAction.powHom_zero, onPoints_id]

variable [Smooth G.X.hom] (hF : FrobeniusRelation θ)
include hF

/-- The glued point is fixed by the Frobenius of the field factor. -/
theorem glued_fixed (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g : Lie.AffinePoints G B) :
    TensorGaloisPoint.conjugate k K B G (Frob) (glued hζ θ u g) = glued hζ θ u g := by
  rw [eq_glued_iff]
  intro j
  let w := ZMod.unitOfCoprime (Fintype.card k) (coprime_card hζ)
  have hj : ((Fintype.card k : ℕ) : ZMod m) * (((w⁻¹ : (ZMod m)ˣ) : ZMod m) * j) = j := by
    rw [← mul_assoc]
    change ((w : ZMod m) * ((w⁻¹ : (ZMod m)ˣ) : ZMod m)) * j = j
    rw [Units.mul_inv, one_mul]
  set i : ZMod m := ((w⁻¹ : (ZMod m)ˣ) : ZMod m) * j
  have h := (agreeOn_glued hζ θ u g i).map (tensorFrobenius k B)
  have he := map_idem hζ.pow_eq_one (tensorFrobenius k B).toRingHom (Frob).toRingHom
    (Fintype.card k) rfl (fun c x => tensorFrobenius_smul B c x) (tensorValue u) i
  have hv : (tensorFrobenius k B).toRingHom (tensorValue u) = tensorValue u := by
    change tensorFrobenius k B (1 ⊗ₜ rootValue u) = 1 ⊗ₜ rootValue u
    rw [TensorGaloisPoint.coefficientConjugate_tmul, map_one]
  rw [hv, hj] at he
  have hfix : Lie.affineMap G (tensorFrobenius k B) (TensorGaloisPoint.extend k K B G g) =
      TensorGaloisPoint.extend k K B G g :=
    TensorGaloisPoint.conjugate_extend k K B G _ g
  have hp : Lie.affineMap G (tensorFrobenius k B) (piece θ g i) = piece θ g j := by
    rw [piece, tensorFrobenius_powHom hF, hfix, ← piece_natCast hθ, Nat.cast_mul,
      ZMod.natCast_zmod_val, hj]
  have he' : tensorFrobenius k B (idem ζ (tensorValue u) i) = idem ζ (tensorValue u) j := he
  rw [he', hp] at h
  exact h

/-- The action of a `B`-point `u` of `μ_m` on a `B`-point `g` of `G`: the descent of the glued
point. -/
def pointAct (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g : Lie.AffinePoints G B) : Lie.AffinePoints G B :=
  FrobeniusTensorDescent.descend k K B G (glued hζ θ u g) (glued_fixed hζ hθ hF u g)

theorem extend_pointAct (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g : Lie.AffinePoints G B) :
    TensorGaloisPoint.extend k K B G (pointAct hζ hθ hF u g) = glued hζ θ u g :=
  FrobeniusTensorDescent.extend_descend k K B G _ _

theorem pointAct_eq_iff (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g z : Lie.AffinePoints G B) :
    pointAct hζ hθ hF u g = z ↔ TensorGaloisPoint.extend k K B G z = glued hζ θ u g :=
  FrobeniusTensorDescent.descend_eq_iff k K B G _ _ z

theorem pointAct_one (g : Lie.AffinePoints G B) : pointAct hζ hθ hF 1 g = g := by
  rw [pointAct_eq_iff, eq_glued_iff]
  intro i
  have hv : tensorValue (1 : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) =
      algebraMap K (K ⊗[k] B) (rootChar ζ (0 : ZMod m)) := by
    rw [tensorValue_one, rootChar_zero, map_one]
  rw [hv, idem_algebraMap hζ hζ.neZero'.out]
  by_cases hi : i = 0
  · rw [ite_eq_left hi, piece_of_eq_zero g i hi]
    exact AgreeOn.refl _ _
  · rw [ite_eq_right hi]
    exact AgreeOn.zero _ _

theorem pointAct_mul_right (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g g' : Lie.AffinePoints G B) :
    pointAct hζ hθ hF u (g * g') = pointAct hζ hθ hF u g * pointAct hζ hθ hF u g' := by
  rw [pointAct_eq_iff, map_mul, extend_pointAct, extend_pointAct, eq_glued_iff]
  intro i
  have hp : piece θ (g * g') i = piece θ g i * piece θ g' i := by
    rw [piece, piece, piece, map_mul, onPoints_powHom_mul]
  rw [hp]
  exact AgreeOn.mul (isIdempotentElem_idem hζ hζ.neZero'.out (tensorValue_pow u) i)
    (agreeOn_glued hζ θ u g i) (agreeOn_glued hζ θ u g' i)

theorem pointAct_naturality (f : B →ₐ[k] B')
    (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B) (g : Lie.AffinePoints G B) :
    Lie.affineMap G f (pointAct hζ hθ hF u g) =
      pointAct hζ hθ hF (Lie.affineMap _ f u) (Lie.affineMap G f g) := by
  symm
  rw [pointAct_eq_iff, ← TensorGaloisPoint.extend_naturality, extend_pointAct, eq_glued_iff]
  intro i
  have h := (agreeOn_glued hζ θ u g i).map (TensorGaloisPoint.tensorMap k K f)
  have he := map_idem hζ.pow_eq_one (TensorGaloisPoint.tensorMap k K f).toRingHom (RingHom.id K)
    1 (pow_one ζ).symm (fun c x => by
      change TensorGaloisPoint.tensorMap k K f (c • x) = c • TensorGaloisPoint.tensorMap k K f x
      rw [← tensorMapK_restrictScalars]
      exact map_smul (tensorMapK f) c x) (tensorValue u) i
  have hv : (TensorGaloisPoint.tensorMap k K f).toRingHom (tensorValue u) =
      tensorValue (Lie.affineMap _ f u) := tensorMap_tensorValue f u
  rw [hv, Nat.cast_one, one_mul] at he
  have hp : Lie.affineMap G (TensorGaloisPoint.tensorMap k K f) (piece θ g i) =
      piece θ (Lie.affineMap G f g) i := by
    rw [piece, piece, ← tensorMapK_restrictScalars, ← onPoints_naturality,
      tensorMapK_restrictScalars, TensorGaloisPoint.extend_naturality]
  have he' : TensorGaloisPoint.tensorMap k K f (idem ζ (tensorValue u) i) =
      idem ζ (tensorValue (Lie.affineMap _ f u)) i := he
  rw [he', hp] at h
  exact h

theorem pointAct_mul (u u' : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g : Lie.AffinePoints G B) :
    pointAct hζ hθ hF (u * u') g = pointAct hζ hθ hF u (pointAct hζ hθ hF u' g) := by
  rw [pointAct_eq_iff, extend_pointAct, eq_glued_iff]
  intro i
  have hm := hζ.neZero'.out
  have hsum : ∑ ab : ZMod m × ZMod m,
      idem ζ (tensorValue u) ab.1 * idem ζ (tensorValue u') ab.2 = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, (completeOrthogonalIdempotents hζ u').complete, mul_one]
    exact (completeOrthogonalIdempotents hζ u).complete
  refine AgreeOn.of_forall_mul hsum ?_
  rintro ⟨a, b⟩
  dsimp only
  have hev : tensorValue (u * u') * (idem ζ (tensorValue u) a * idem ζ (tensorValue u') b) =
      rootChar ζ (a + b) • (idem ζ (tensorValue u) a * idem ζ (tensorValue u') b) := by
    rw [tensorValue_mul, rootChar_add hζ.pow_eq_one, mul_mul_mul_comm,
      mul_idem hζ (tensorValue_pow u), mul_idem hζ (tensorValue_pow u'), smul_mul_smul_comm]
  rw [idem_mul_of_mul_eq hζ hm (tensorValue_pow (u * u')) hev i]
  by_cases hab : i = a + b
  · rw [ite_eq_left hab]
    subst hab
    have h1 : AgreeOn (idem ζ (tensorValue u) a * idem ζ (tensorValue u') b)
        (glued hζ θ u (pointAct hζ hθ hF u' g)) (piece θ (pointAct hζ hθ hF u' g) a) :=
      (agreeOn_glued hζ θ u _ a).mul_right _
    have h3 := agreeOn_onPoints (FiniteOrderAction.powHom θ a.val)
      (isIdempotentElem_idem hζ hm (tensorValue_pow u') b) (agreeOn_glued hζ θ u' g b)
    rw [onPoints_piece hθ] at h3
    have h2 : AgreeOn (idem ζ (tensorValue u) a * idem ζ (tensorValue u') b)
        (piece θ (pointAct hζ hθ hF u' g) a) (piece θ g (a + b)) := by
      rw [piece, extend_pointAct]
      exact h3.mul_left _
    exact h1.trans h2
  · rw [ite_eq_right hab]
    exact AgreeOn.zero _ _

/-- The action of `μ_m` on `G` determined by `θ`. -/
def action : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G :=
  AffinePointAction.ofAffinePoints (FiniteOrderAction.rootsGroup k m) G
    (fun _ _ _ u g => pointAct hζ hθ hF u g)
    (fun f u g => pointAct_naturality hζ hθ hF f u g)
    (fun _ _ _ g => pointAct_one hζ hθ hF g)
    (fun _ _ _ u u' g => pointAct_mul hζ hθ hF u u' g)
    (fun _ _ _ u g g' => pointAct_mul_right hζ hθ hF u g g')

theorem action_act (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) B)
    (g : Lie.AffinePoints G B) : (action hζ hθ hF).act u g = pointAct hζ hθ hF u g :=
  AffinePointAction.ofAffinePoints_act _ _ _ _ _ _ _ u g

/-- On `K`-points, a point of `μ_m` with generator value `ζ` acts through `θ`. -/
theorem pointAct_of_rootValue (u : Lie.AffinePoints (FiniteOrderAction.rootsGroup k m) K)
    (hu : rootValue u = ζ) (x : Lie.AffinePoints G K) :
    pointAct hζ hθ hF u x = onPoints (FiniteOrderAction.powHom θ 1) K x := by
  have hμ : ∀ z : Lie.AffinePoints G K, Lie.affineMap G
      ((scalarLift (AlgHom.id k K)).restrictScalars k) (TensorGaloisPoint.extend k K K G z) = z := by
    intro z
    rw [TensorGaloisPoint.extend, ← Lie.affineMap_comp, scalarLift_includeRight, Lie.affineMap_id]
  rw [← hμ (pointAct hζ hθ hF u x), extend_pointAct]
  have h := (agreeOn_glued hζ θ u x 1).map ((scalarLift (AlgHom.id k K)).restrictScalars k)
  have he := map_idem hζ.pow_eq_one ((scalarLift (AlgHom.id k K)).restrictScalars k).toRingHom
    (RingHom.id K) 1 (pow_one ζ).symm
    (fun c y => map_smul (scalarLift (AlgHom.id k K)) c y) (tensorValue u) 1
  have hv : ((scalarLift (AlgHom.id k K)).restrictScalars k).toRingHom (tensorValue u) =
      algebraMap K K (rootChar ζ (1 : ZMod m)) := by
    change scalarLift (AlgHom.id k K) (1 ⊗ₜ rootValue u) = _
    rw [scalarLift_tmul, map_one, one_mul, AlgHom.id_apply, hu, rootChar,
      pow_val_one hζ.pow_eq_one, Algebra.algebraMap_self, RingHom.id_apply]
  rw [hv, Nat.cast_one, one_mul, idem_algebraMap hζ hζ.neZero'.out, ite_eq_left rfl] at he
  have he' : (scalarLift (AlgHom.id k K)).restrictScalars k (idem ζ (tensorValue u) 1) = 1 := he
  rw [he'] at h
  rw [eq_of_agreeOn_one h, piece, ← onPoints_naturality, hμ, powHom_one_val hθ]

/-- The automorphism `θ_ζ` of the action is `θ`. -/
theorem rootTwist_action :
    (GradedNilpotent.rootTwist (action hζ hθ hF) ζ hζ.pow_eq_one).hom = θ.asIso.hom := by
  apply Grp.hom_ext
  apply onPoints_ext
  intro x
  rw [← FiniteOrderAction.powHom_one θ, onPoints, GradedNilpotent.comp_rootTwist_hom,
    AutomorphicAction.affineBaseChangeEquiv_act, MulEquiv.apply_symm_apply, action_act]
  apply pointAct_of_rootValue
  rw [← GradedNilpotent.constantPoint_rootBasePoint ζ hζ.pow_eq_one, rootValue,
    GradedNilpotent.characterValue_rootBasePoint, pow_val_one hζ.pow_eq_one]

end Construction

/-- An automorphism `θ` of `G_K` with `θ ^ m = 1` satisfying the Frobenius relation
`σ ∘ θ = θ ^ q ∘ σ` on `K`-points is the automorphism `θ_ζ` of an action of `μ_m` on `G`,
for a primitive `m`-th root of unity `ζ ∈ K`, when `G` is affine and smooth. -/
theorem exists_action [Fintype k] [IsAffineHom G.X.hom] [Smooth G.X.hom] {m : ℕ} [NeZero m]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (θ : Aut (ext G)) (hθ : θ ^ m = 1)
    (hF : FrobeniusRelation θ) :
    ∃ a : AutomorphicAction (FiniteOrderAction.rootsGroup k m) G,
      (GradedNilpotent.rootTwist a ζ hζ.pow_eq_one).hom = θ.asIso.hom :=
  ⟨action hζ hθ hF, rootTwist_action hζ hθ hF⟩

end Langlands.Endoscopy.Weighted.FrobeniusRootsAction
