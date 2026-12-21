import Langlands.Endoscopy.Data.SL2EllipticTorus
import Langlands.Endoscopy.LocalDuality.QuadraticKappa
import Mathlib.GroupTheory.SemidirectProduct

/-! # Dual of the norm-one torus in the elliptic datum for SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.TorusPointsTensorGalois LocalDuality Parameter
open scoped _root_.CategoryTheory.MonObj Classical

universe u v

/-- The dual action on complex points, pulled back along a group homomorphism. -/
def latticeDualAction {Γ M : Type u} [Group Γ] [AddCommGroup M]
    {W : Type v} [Group W] (ρ : Representation ℤ Γ M) (q : W →* Γ) :
    W →* MulAut (Multiplicative M →* ℂˣ) where
  toFun w :=
    { toFun := fun z => z.comp (ρ (q w)⁻¹).toAddMonoidHom.toMultiplicative
      invFun := fun z => z.comp (ρ (q w)).toAddMonoidHom.toMultiplicative
      left_inv := by
        intro z
        apply MonoidHom.ext
        intro y
        change z (ofAdd (ρ (q w)⁻¹ (ρ (q w) y.toAdd))) = z y
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
        rfl
      right_inv := by
        intro z
        apply MonoidHom.ext
        intro y
        change z (ofAdd (ρ (q w) (ρ (q w)⁻¹ y.toAdd))) = z y
        rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
        rfl
      map_mul' := fun _ _ => rfl }
  map_one' := by
    refine MulEquiv.ext fun z => MonoidHom.ext fun y => ?_
    change z (ofAdd (ρ (q 1)⁻¹ y.toAdd)) = z y
    rw [map_one, inv_one, map_one]
    rfl
  map_mul' w w' := by
    refine MulEquiv.ext fun z => MonoidHom.ext fun y => ?_
    change z (ofAdd (ρ (q (w * w'))⁻¹ y.toAdd)) =
      z (ofAdd (ρ (q w')⁻¹ (ρ (q w)⁻¹ y.toAdd)))
    rw [map_mul, mul_inv_rev, map_mul, Module.End.mul_apply]

variable (F E K : Type u) [Field F] [CharZero F] [Field E] [Field K] [Algebra F E]
  [Algebra F K] [FiniteDimensional F E] [IsSepClosure F K]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)

local notation "T" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "Y" => cocharacterLattice (baseChanged F K T)
local notation "Xdual" => (Multiplicative Y →* ℂˣ)
local notation "cτ" => quadraticCoordinate F E K h₂ τ

private def evalGenerator {A : Type u} [AddCommGroup A] (e : A ≃+ ℤ) :
    (Multiplicative A →* ℂˣ) ≃* ℂˣ where
  toFun z := z (ofAdd (e.symm 1))
  invFun t := (zpowersHom ℂˣ t).comp e.toAddMonoidHom.toMultiplicative
  left_inv := by
    intro z
    apply MonoidHom.ext
    intro x
    change z (ofAdd (e.symm 1)) ^ e x.toAdd = z x
    rw [← map_zpow, ← ofAdd_zsmul, ← map_zsmul e.symm, smul_eq_mul, mul_one,
      AddEquiv.symm_apply_apply]
    rfl
  right_inv := by
    intro t
    change t ^ e (e.symm 1) = t
    rw [AddEquiv.apply_symm_apply, zpow_one]
  map_mul' _ _ := rfl

/-- Evaluation at the generator with coordinate one at `τ`. -/
def dualCoordinate : Xdual ≃* ℂˣ := evalGenerator cτ

/-- The embedding of the complex dual into the adjoint matrix model of PGL₂. -/
def dualEmbedding : Xdual →* ComplexGL 3 :=
  torus.comp (dualCoordinate F E K h₂ τ).toMonoidHom

theorem dualEmbedding_injective : Function.Injective (dualEmbedding F E K h₂ τ) := by
  intro z z' e
  apply (dualCoordinate F E K h₂ τ).injective
  apply Units.ext
  exact congrArg (fun g : ComplexGL 3 => g.val 0 0) e

theorem dualEmbedding_quadraticKappa :
    dualEmbedding F E K h₂ τ (quadraticKappa F E K h₂ τ).val = sElt := by
  change torus ((quadraticKappa F E K h₂ τ).val (ofAdd ((cτ).symm 1))) = torus (-1)
  rw [quadraticKappa_apply, AddEquiv.apply_symm_apply, zpow_one]

theorem dualEmbedding_range : (dualEmbedding F E K h₂ τ).range = torusGroup := by
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨dualCoordinate F E K h₂ τ z, rfl⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨z, rfl⟩ := (dualCoordinate F E K h₂ τ).surjective t
    exact ⟨z, rfl⟩

private theorem other_coordinate {υ : E →ₐ[F] K} (hne : υ ≠ τ) (x : Y) :
    quadraticCoordinate F E K h₂ υ x = -cτ x := by
  have hs : ∀ a : E, ((minpoly F a).map (algebraMap F K)).Splits := by
    have : IsSepClosed K := IsSepClosure.sep_closed F
    exact WeilGm.separable_minpoly_splits F E K
  have hc := (WeilGm.separableEmbedding_card F E K hs).trans h₂
  have hp : ({υ, τ} : Finset (E →ₐ[F] K)) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [hne, hc])
  let b := WeilGm.normOneSeparableEmbeddingCocharacterEquiv F E K hs x
  have hz : (∑ j, b.val j) = 0 := b.property
  rw [← hp, Finset.sum_pair hne] at hz
  exact eq_neg_of_add_eq_zero_left hz

theorem dualEmbedding_change {υ : E →ₐ[F] K} (hne : υ ≠ τ) (z : Xdual) :
    dualEmbedding F E K h₂ υ z = weyl * dualEmbedding F E K h₂ τ z * weyl⁻¹ := by
  have he : (quadraticCoordinate F E K h₂ υ).symm 1 = -(cτ).symm 1 := by
    apply (quadraticCoordinate F E K h₂ υ).injective
    rw [AddEquiv.apply_symm_apply, other_coordinate F E K h₂ τ hne, AddEquiv.map_neg,
      AddEquiv.apply_symm_apply, neg_neg]
  change torus (z (ofAdd ((quadraticCoordinate F E K h₂ υ).symm 1))) =
    weyl * torus (z (ofAdd ((cτ).symm 1))) * weyl⁻¹
  rw [he, ofAdd_neg, map_inv, weyl_conj_torus]

variable {W : Type v} [Group W] (WE : Subgroup W) (hWE : WE.index = 2)
  (q : W →* (K ≃ₐ[F] K)) (hq : ∀ w, w ∈ WE ↔ (q w).toAlgHom.comp τ = τ)

local notation "act" => latticeDualAction (torusAction F K T) q

include hq in
theorem dualEmbedding_action (w : W) (z : Xdual) :
    dualEmbedding F E K h₂ τ (act w z) =
      weylHom WE hWE w * dualEmbedding F E K h₂ τ z * (weylHom WE hWE w)⁻¹ := by
  let y := (cτ).symm 1
  have ha : cτ (torusAction F K T (q w)⁻¹ y) =
      quadraticCoordinate F E K h₂ ((q w).toAlgHom.comp τ) y :=
    quadraticCoordinate_action F E K h₂ τ (q w)⁻¹ y
  change torus (z (ofAdd (torusAction F K T (q w)⁻¹ y))) =
    weylHom WE hWE w * torus (z (ofAdd y)) * (weylHom WE hWE w)⁻¹
  rw [weylHom_apply]
  split_ifs with hw
  · rw [(hq w).mp hw] at ha
    rw [(cτ).injective ha, one_mul, inv_one, mul_one]
  · rw [other_coordinate F E K h₂ τ (mt (hq w).mpr hw), ← AddEquiv.map_neg] at ha
    rw [(cτ).injective ha, ofAdd_neg, map_inv, weyl_conj_torus]

/-- The split L-group of the norm-one torus in the matrix model over `W`. -/
def normOneLMap : Xdual ⋊[act] W →* ComplexGL 3 × W where
  toFun x := (dualEmbedding F E K h₂ τ x.left * weylHom WE hWE x.right, x.right)
  map_one' := by simp [← Prod.one_eq_mk]
  map_mul' x y := by
    apply Prod.ext
    · simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
        dualEmbedding_action F E K h₂ τ WE hWE q hq, Prod.fst_mul]
      group
    · rfl

local notation "ι" => normOneLMap F E K h₂ τ WE hWE q hq

theorem normOneLMap_injective : Function.Injective ι := by
  rintro ⟨z, w⟩ ⟨z', w'⟩ e
  have hw : w = w' := congrArg Prod.snd e
  subst w'
  have hz : dualEmbedding F E K h₂ τ z * weylHom WE hWE w =
      dualEmbedding F E K h₂ τ z' * weylHom WE hWE w := congrArg Prod.fst e
  rw [dualEmbedding_injective F E K h₂ τ (mul_right_cancel hz)]

theorem normOneLMap_range : (ι).range = endoscopicGroup WE hWE := by
  ext ⟨g,w⟩
  rw [mem_endoscopicGroup, ← dualEmbedding_range F E K h₂ τ]
  constructor
  · rintro ⟨⟨z,v⟩,e⟩
    have hw : v = w := congrArg Prod.snd e
    subst v
    have hz : dualEmbedding F E K h₂ τ z * weylHom WE hWE w = g := congrArg Prod.fst e
    exact ⟨z, eq_mul_inv_of_mul_eq hz⟩
  · rintro ⟨z,hz⟩
    exact ⟨⟨z,w⟩, Prod.ext (mul_eq_of_eq_mul_inv hz) rfl⟩

variable [TopologicalSpace W] [IsTopologicalGroup W] (hopen : IsOpen (WE : Set W))

theorem dualEmbedding_range_datum : (dualEmbedding F E K h₂ τ).range =
    (datum WE hWE hopen).dual := by
  rw [dualEmbedding_range]
  ext g
  change g ∈ torusGroup ↔ (g, (1 : W)) ∈ endoscopicGroup WE hWE
  rw [mem_endoscopicGroup]
  simp

/-- The group isomorphism over `W` onto the endoscopic extension. -/
def normOneLEquiv : Xdual ⋊[act] W ≃* (datum WE hWE hopen).group :=
  (MonoidHom.ofInjective (normOneLMap_injective F E K h₂ τ WE hWE q hq)).trans
    (MulEquiv.subgroupCongr (normOneLMap_range F E K h₂ τ WE hWE q hq))

theorem normOneLEquiv_apply (x : Xdual ⋊[act] W) :
    (normOneLEquiv F E K h₂ τ WE hWE q hq hopen x).val =
      (dualEmbedding F E K h₂ τ x.left * weylHom WE hWE x.right, x.right) := rfl

theorem normOneLEquiv_quadraticKappa :
    (normOneLEquiv F E K h₂ τ WE hWE q hq hopen
      (SemidirectProduct.inl (quadraticKappa F E K h₂ τ).val)).val =
        ((datum WE hWE hopen).s, (1 : W)) := by
  rw [normOneLEquiv_apply]
  change (dualEmbedding F E K h₂ τ (quadraticKappa F E K h₂ τ).val * weylHom WE hWE 1,
    (1 : W)) = (sElt, 1)
  rw [dualEmbedding_quadraticKappa, map_one, mul_one]

/-! ### The representative in Kaletha's Example 3.37 -/

private def swapRatio : ℂˣ := Units.mk0 (-2) (by norm_num)

/-- The adjoint matrix of the exchange of the two basis vectors in dimension two. -/
def kalethaSwap : ComplexGL 3 := torus swapRatio * weyl

theorem kalethaSwap_val :
    kalethaSwap.val = !![0, 0, 2; 0, -1, 0; 1 / 2, 0, 0] := by
  change torusMatrix swapRatio * weylMatrix = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [torusMatrix, weylMatrix, swapRatio, Matrix.mul_apply, Fin.sum_univ_succ]

private theorem existsSwapRoot : ∃ c : ℂˣ, c ^ 2 = swapRatio := by
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (swapRatio : ℂ) (by norm_num : 0 < 2)
  have hn : c ≠ 0 := by
    rintro rfl
    exact swapRatio.ne_zero (by rw [← hc]; norm_num)
  exact ⟨Units.mk0 c hn, Units.ext (by rw [pow_two] at hc ⊢; exact hc)⟩

private def swapRoot : ℂˣ := Classical.choose existsSwapRoot

private theorem swapRoot_conj : torus swapRoot * weyl * (torus swapRoot)⁻¹ = kalethaSwap := by
  have h : weyl * (torus swapRoot)⁻¹ = torus swapRoot * weyl := by
    rw [← map_inv, ← mul_inv_eq_iff_eq_mul, weyl_conj_torus, inv_inv]
  rw [mul_assoc, h, ← mul_assoc, ← map_mul, ← pow_two,
    show swapRoot ^ 2 = swapRatio from Classical.choose_spec existsSwapRoot]
  rfl

private def swapConjugator : (datum WE hWE hopen).group :=
  ⟨(torus swapRoot, 1), by
    change (torus swapRoot, 1) ∈ endoscopicGroup WE hWE
    rw [mem_endoscopicGroup]
    simp only [map_one, inv_one, mul_one]
    exact ⟨swapRoot, rfl⟩⟩

/-- Kaletha's extension of the diagonal embedding, with the exchange matrix outside `W_E`. -/
def kalethaLEquiv : Xdual ⋊[act] W ≃* (datum WE hWE hopen).group :=
  (normOneLEquiv F E K h₂ τ WE hWE q hq hopen).trans
    (MulAut.conj (swapConjugator WE hWE hopen))

theorem kalethaLEquiv_apply (x : Xdual ⋊[act] W) :
    (kalethaLEquiv F E K h₂ τ WE hWE q hq hopen x).val =
      (dualEmbedding F E K h₂ τ x.left * (if x.right ∈ WE then 1 else kalethaSwap), x.right) := by
  change (torus swapRoot, (1 : W)) *
    (dualEmbedding F E K h₂ τ x.left * weylHom WE hWE x.right, x.right) *
    (torus swapRoot, (1 : W))⁻¹ = _
  have hc : torus swapRoot * dualEmbedding F E K h₂ τ x.left =
      dualEmbedding F E K h₂ τ x.left * torus swapRoot := by
    change torus swapRoot * torus _ = torus _ * torus swapRoot
    rw [← map_mul, mul_comm, map_mul]
  apply Prod.ext
  · simp only [Prod.fst_mul, Prod.fst_inv, ← mul_assoc, hc, weylHom_apply]
    split_ifs
    · simp [mul_assoc]
    · rw [← swapRoot_conj]
      group
  · simp

theorem kalethaLEquiv_quadraticKappa :
    (kalethaLEquiv F E K h₂ τ WE hWE q hq hopen
      (SemidirectProduct.inl (quadraticKappa F E K h₂ τ).val)).val =
        ((datum WE hWE hopen).s, (1 : W)) := by
  rw [kalethaLEquiv_apply]
  change (dualEmbedding F E K h₂ τ (quadraticKappa F E K h₂ τ).val *
    (if (1 : W) ∈ WE then 1 else kalethaSwap), (1 : W)) = (sElt, 1)
  simp [dualEmbedding_quadraticKappa]

end Langlands.Endoscopy.Data.SL2EllipticTorus
