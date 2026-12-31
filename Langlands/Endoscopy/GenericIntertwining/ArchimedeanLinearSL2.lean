import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLDirections
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanLowerWhittaker
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentGeometry

/-! # Pinned two-coordinate copies of the special linear group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LinearSL2

open Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis RootFourier SmoothModel
  Langlands.NormalizedIntertwining.Archimedean SelfDualBlocks
open scoped _root_.Matrix
open private titsExponent_adjacent from
  Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentGeometry

variable {n : ℕ} {K : Type} [RCLike K] {i j : Fin n}

/-- Act in order on coordinates `i,j`, leaving all other coordinates fixed. -/
def place (i j : Fin n) (A : Matrix (Fin 2) (Fin 2) K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun a b =>
    if a = i then (if b = i then A 0 0 else 0) + (if b = j then A 0 1 else 0)
    else if a = j then (if b = i then A 1 0 else 0) + (if b = j then A 1 1 else 0)
    else (1 : Matrix (Fin n) (Fin n) K) a b

variable (h : i ≠ j)

theorem place_one : place i j (1 : Matrix (Fin 2) (Fin 2) K) = 1 := by
  ext a b
  by_cases ha : a = i
  · subst a; simp [place,Matrix.one_apply,eq_comm]
  by_cases hb : a = j
  · subst a; simp [place,ha,Matrix.one_apply,eq_comm (a := j) (b := b)]
  simp [place,ha,hb]

include h in
theorem place_mul (A B : Matrix (Fin 2) (Fin 2) K) :
    place i j (A * B) = place i j A * place i j B := by
  ext a b
  rw [Matrix.mul_apply]
  by_cases ha : a = i
  · subst a
    simp only [place,Matrix.of_apply,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Matrix.mul_apply,Fin.sum_univ_two]
    by_cases hi : b = i <;> by_cases hj : b = j <;> simp_all [h.symm]
  by_cases hb : a = j
  · subst a
    simp only [place,Matrix.of_apply,ha,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib,
      Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte,Matrix.mul_apply,Fin.sum_univ_two]
    by_cases hi : b = i <;> by_cases hj : b = j <;> simp_all
  rw [Finset.sum_eq_single a]
  · simp [place,ha,hb]
  · intro k _ hk
    simp [place,ha,hb,Ne.symm hk]
  · simp

include h in
theorem place_star (A : Matrix (Fin 2) (Fin 2) K) : place i j Aᴴ = (place i j A)ᴴ := by
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp_all [place,Matrix.one_apply,eq_comm]

theorem continuous_place (i j : Fin n) :
    Continuous (place i j : Matrix (Fin 2) (Fin 2) K → Matrix (Fin n) (Fin n) K) := by
  apply continuous_matrix
  intro a b
  simp only [place,Matrix.of_apply]
  split_ifs <;> fun_prop

/-- The continuous homomorphism in the two ordered coordinates. -/
def embed (h : i ≠ j) : SL2.G K →ₜ* GeneralLinear n K where
  toFun g := {
    val := place i j g.val
    inv := place i j (g⁻¹).val
    val_inv := by
      rw [← place_mul h]
      change place i j (g * g⁻¹).val = _
      rw [mul_inv_cancel]
      exact place_one
    inv_val := by
      rw [← place_mul h]
      change place i j (g⁻¹ * g).val = _
      rw [inv_mul_cancel]
      exact place_one }
  map_one' := Units.ext place_one
  map_mul' g k := Units.ext (place_mul h g.val k.val)
  continuous_toFun := by
    have hc : Continuous (fun g : SL2.G K => place i j g.val) :=
      (continuous_place i j).comp continuous_subtype_val
    exact Units.continuous_iff.mpr ⟨hc,hc.comp continuous_inv⟩

theorem embed_val (g : SL2.G K) : (embed h g).val = place i j g.val := rfl

theorem embed_injective : Function.Injective (embed (K := K) h) := by
  intro g k he
  have ht (a b : Fin n) := congrArg (fun z : GeneralLinear n K => z.val a b) he
  have e := And.intro (And.intro (ht i i) (ht i j)) (And.intro (ht j i) (ht j j))
  simp only [embed_val,place,Matrix.of_apply,h,h.symm,↓reduceIte,add_zero,zero_add] at e
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  fin_cases a <;> fin_cases b
  · exact e.1.1
  · exact e.1.2
  · exact e.2.1
  · exact e.2.2

theorem embed_unitary (g : SL2.G K) (hg : g.valᴴ * g.val = 1) :
    (embed h g).valᴴ * (embed h g).val = 1 := by
  rw [embed_val,← place_star h,← place_mul h,hg,place_one]

theorem embed_upper (x : K) : (embed h (sl2Upper x)).val = 1 + Matrix.single i j x := by
  rw [embed_val]
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp_all [place,sl2Upper,Matrix.single_apply,Matrix.one_apply,eq_comm]

theorem embed_lower (x : K) : (embed h (sl2Lower x)).val = 1 + Matrix.single j i x := by
  rw [embed_val]
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp_all [place,sl2Lower,Matrix.single_apply,Matrix.one_apply,eq_comm]

theorem embed_diag (x : Kˣ) : (embed h (sl2Diag x)).val =
    Matrix.diagonal (fun a => if a = i then (x : K) else if a = j then (↑(x⁻¹) : K) else 1) := by
  rw [embed_val]
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;>
    by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp_all [place,sl2Diag,Matrix.one_apply,Matrix.diagonal_apply,eq_comm]

theorem embed_weyl (hij : i.val + 1 = j.val) :
    embed h (sl2Weyl (R := K)) = titsLift K (Equiv.swap i j) := by
  apply Units.ext
  rw [embed_val,linearTits_eq]
  ext a b
  rw [monomial_apply,linearSigns,titsExponent_adjacent hij.symm]
  by_cases hbi : b = i
  · subst b
    by_cases hai : a = i <;> by_cases haj : a = j <;> simp_all [place,sl2Weyl,Matrix.one_apply]
  by_cases hbj : b = j
  · subst b
    by_cases hai : a = i <;> by_cases haj : a = j <;> simp_all [place,sl2Weyl,Matrix.one_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hbi hbj]
  by_cases hai : a = i <;> by_cases haj : a = j <;> simp_all [place,sl2Weyl,Matrix.one_apply,eq_comm]

theorem embed_blocks {lab : Fin n → ℤ} (hl : lab i = lab j) (g : SL2.G K) :
    IsBlockDiagonal lab (embed h g).val := by
  intro a b hab
  have hn : a ≠ b := fun e => hab (congrArg lab e)
  rw [embed_val]
  by_cases ha : a = i
  · subst a
    have hb : b ≠ j := by rintro rfl; exact hab hl
    simp [place,hn.symm,hb]
  by_cases hj : a = j
  · subst a
    have hb : b ≠ i := by rintro rfl; exact hab hl.symm
    simp [place,ha,hn.symm,hb]
  simp [place,ha,hj,hn]

open Langlands.RealReductive Langlands.Shimura

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
  {R : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
  {lab : Fin n → ℤ} (P : FlagPair R lab) (hu : R.toUnits = MonoidHom.id _) (hl : lab i = lab j)

include hu hl in
theorem embed_levi (g : SL2.G K) : embed h g ∈ P.pair.leviSubgroup := by
  rw [P.mem_levi_iff_of_scalar (P.scalar_of_full_lie (ArchimedeanGLFactor.mem_glLie R hu)),hu]
  exact embed_blocks h hl g

include hu hl in
theorem embed_zeroLevi (g : SL2.G K) : embed h g ∈ P.pair.zeroLeviSubgroup := by
  let φ := (embed (K := K) h).toMonoidHom.codRestrict P.pair.leviSubgroup (embed_levi h P hu hl)
  refine ⟨embed_levi h P hu hl g,fun χ _ => ?_⟩
  have hg : g ∈ commutator (SL2.G K) := by
    rw [Matrix.SL2.commutator_eq_top (a := (2 : K)) (by norm_num) (by norm_num)]
    exact Subgroup.mem_top _
  have he : χ (φ g) = 1 := Abelianization.commutator_subset_ker (χ.comp φ) hg
  change χ (φ g) ^ 2 = 1
  rw [he,one_pow]

/-- The copy in the zero Levi of any flag merging the two coordinates. -/
def inside (h : i ≠ j) (P : FlagPair R lab) (hu : R.toUnits = MonoidHom.id _)
    (hl : lab i = lab j) : SL2.G K →ₜ* P.pair.zeroLeviSubgroup where
  toMonoidHom := (embed h).toMonoidHom.codRestrict P.pair.zeroLeviSubgroup (embed_zeroLevi h P hu hl)
  continuous_toFun := (embed h).continuous.subtype_mk _

theorem coe_inside (g : SL2.G K) : (inside h P hu hl g : GeneralLinear n K) = embed h g := rfl

theorem lower (S : FlagPair R completeLabel) (ψ : UnitaryAdditiveCharacter K)
    (hij : i.val + 1 = j.val) :
    LowerCharacter (inside h P hu hl) ψ (S.lowerCharacter ψ) 1 := by
  intro x u he
  apply S.lowerCharacter_single ψ hij x u
  rw [hu,MonoidHom.id_apply,he,one_mul,inv_one,mul_one,coe_inside,embed_lower]

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm.LinearSL2
