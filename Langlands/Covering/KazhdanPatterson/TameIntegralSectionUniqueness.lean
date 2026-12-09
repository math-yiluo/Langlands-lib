import Langlands.Covering.KazhdanPatterson.TameIntegralSection
import Langlands.Covering.KazhdanPatterson.IntegralRootLifts

/-! # Uniqueness of tame integral special-linear splittings -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection)
open GeneralLinear.Iwasawa (diagonalUnits diagonalUnits_val det_diagonalUnits)
open Langlands.Geometry.Building.GeneralLinearParahoric (diagUnit transvectionUnit)

variable {F : Type*} [Field F] [ValuativeRel F] {r : ℕ}

set_option quotPrecheck false in
local notation "𝒪" => (ValuativeRel.valuation F).integer

/-- Integral root transvections generate the determinant-one integral group. -/
private theorem integralSpecialLinear_le_of_transvection_mem
    (S : Subgroup (SpecialLinearGroup (Fin (r + 1)) F))
    (hS : ∀ (i j : Fin (r + 1)) (hij : i ≠ j) (a : 𝒪),
      transvection hij (a : F) ∈ S) :
    integralSpecialLinear (r + 1) 𝒪 ≤ S := by
  let f : GL (Fin (r + 1)) 𝒪 →* GL (Fin (r + 1)) F :=
    Units.map ((𝒪).subtype.mapMatrix : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝒪 →+* _).toMonoidHom
  intro g hg
  obtain ⟨hg₁, hg₂⟩ := (GeneralLinearGroup.mem_integralSubgroup _ _ _).mp hg
  let a : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝒪 := Matrix.of fun i j => ⟨toGL g i j, hg₁ i j⟩
  let b : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝒪 :=
    Matrix.of fun i j => ⟨(toGL g)⁻¹ i j, hg₂ i j⟩
  have ha : (𝒪).subtype.mapMatrix a = (toGL g).val := rfl
  have hb : (𝒪).subtype.mapMatrix b = (toGL g).inv := rfl
  have hf : Function.Injective
      ((𝒪).subtype.mapMatrix : Matrix (Fin (r + 1)) (Fin (r + 1)) 𝒪 →+* _) :=
    fun _ _ h => Matrix.map_injective Subtype.val_injective h
  let G : GL (Fin (r + 1)) 𝒪 :=
    { val := a
      inv := b
      val_inv := hf (by rw [map_mul, map_one, ha, hb]; exact (toGL g).val_inv)
      inv_val := hf (by rw [map_mul, map_one, ha, hb]; exact (toGL g).inv_val) }
  have hG : f G = toGL g := Units.ext ha
  obtain ⟨x, hx, d, hxd⟩ := exists_mem_elementarySubgroup_mul_diagUnit G
  have hE : (elementarySubgroup (r + 1) 𝒪).map f ≤ S.map toGL := by
    rw [Subgroup.map_le_iff_le_comap]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i, j, hij, c, rfl⟩
    refine ⟨transvection hij (c : F), hS i j hij c, Units.ext ?_⟩
    change Matrix.transvection i j (c : F) =
      (𝒪).subtype.mapMatrix (Matrix.transvection i j c)
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.transvection, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> simp
  obtain ⟨y, hy, hyx⟩ := hE ⟨x, hx, rfl⟩
  let t (i : Fin (r + 1)) : Fˣ := Units.map (𝒪).subtype.toMonoidHom (d i)
  have ht (i : Fin (r + 1)) : t i ∈ (𝒪).toSubmonoid.units :=
    ⟨((d i : 𝒪ˣ) : 𝒪).property, (((d i)⁻¹ : 𝒪ˣ) : 𝒪).property⟩
  have hfd : f (diagUnit d) = diagonalUnits t := by
    apply Units.ext
    rw [diagonalUnits_val]
    change (𝒪).subtype.mapMatrix (Matrix.diagonal fun k => (d k : 𝒪)) = _
    rw [RingHom.mapMatrix_apply, Matrix.diagonal_map (map_zero _)]
    rfl
  have hsplit : toGL g = toGL y * diagonalUnits t := by
    rw [← hG, hxd, map_mul, hyx, hfd]
  have hdiag : diagonalUnits t = toGL (y⁻¹ * g) := by
    rw [map_mul, map_inv, hsplit, inv_mul_cancel_left]
  have hprod : ∏ i, t i = 1 := by
    rw [← det_diagonalUnits, hdiag]
    apply Units.ext
    exact (y⁻¹ * g).property
  let t₀ : detOneDiagonal r Fˣ := ⟨t, (mem_detOneDiagonal t).mpr hprod⟩
  let c := simpleCorootCoordinates r Fˣ
  have ht₀ (i : Fin r) : c t₀ i ∈ (𝒪).toSubmonoid.units := by
    change Fin.partialProd t i.castSucc.succ ∈ _
    generalize i.castSucc.succ = j
    refine Fin.inductionOn j (by rw [Fin.partialProd_zero]; exact Subgroup.one_mem _) ?_
    intro k hk
    rw [Fin.partialProd_succ]
    exact Subgroup.mul_mem _ hk (ht k)
  have hW {i j : Fin (r + 1)} (hij : i ≠ j) (v : Fˣ) (hv : v ∈ (𝒪).toSubmonoid.units) :
      rootWeylMatrix i j hij v ∈ S :=
    S.mul_mem (hS i j hij ⟨_, hv.1⟩)
      (S.mul_mem (hS j i hij.symm ⟨_, (𝒪).neg_mem hv.2⟩) (hS i j hij ⟨_, hv.1⟩))
  have hcoroot (i : Fin r) : slDiagonalMatrix r F (c.symm (Pi.mulSingle i (c t₀ i))) ∈ S := by
    let hij : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
    let v := c t₀ i
    have heq : slDiagonalMatrix r F (c.symm (Pi.mulSingle i v)) =
        rootWeylMatrix i.castSucc i.succ hij v * rootWeylMatrix i.castSucc i.succ hij (-1) := by
      apply Matrix.SpecialLinearGroup.toGL_injective
      rw [toGL_rootWeylMatrix_mul_negOne]
      have hentry : (c.symm (Pi.mulSingle i v)).val =
          fun j => if j = i.castSucc then v else if j = i.succ then v⁻¹ else 1 := by
        change ((simpleCorootCoordinates r Fˣ).symm (Pi.mulSingle i v)).val = _
        rw [simpleCorootCoordinates_symm_mulSingle]
        funext j
        by_cases h₁ : j = i.castSucc
        · subst j
          simp [hij]
        · simp [h₁, Pi.mulSingle_apply]
      apply Units.ext
      change Matrix.diagonal (fun j => (((c.symm (Pi.mulSingle i v)).val j : Fˣ) : F)) = _
      rw [hentry]
      rfl
    rw [heq]
    exact S.mul_mem (hW hij v (ht₀ i)) (hW hij (-1) (by
      exact ⟨(𝒪).neg_mem (𝒪).one_mem, by simp⟩))
  have htorus : t₀ ∈ S.comap (slDiagonalMatrix r F) := by
    rw [← c.symm_apply_apply t₀, show c.symm (c t₀) =
      ∏ i, c.symm (Pi.mulSingle i (c t₀ i)) from simpleCorootCoordinates_symm_eq_prod (c t₀)]
    exact (S.comap (slDiagonalMatrix r F)).prod_mem fun i _ => hcoroot i
  have hyt : y⁻¹ * g = slDiagonalMatrix r F t₀ := by
    apply Matrix.SpecialLinearGroup.toGL_injective
    exact hdiag.symm.trans (Units.ext rfl)
  rw [← mul_inv_cancel_left y g, hyt]
  exact S.mul_mem hy htorus

variable {W : Type*} [Group W] (q : W →* SpecialLinearGroup (Fin (r + 1)) F)

/-- A central extension with kernel killed by an exponent invertible in the valuation ring
has at most one splitting over the integral special linear group. -/
def TameIntegralSectionUniquenessStatement : Prop :=
  ∀ (n : ℕ), (n : F) ≠ 0 → (n : F)⁻¹ ∈ 𝒪 →
  q.ker ≤ Subgroup.center W → (∀ z ∈ q.ker, z ^ n = 1) →
  ∀ (s t : integralSpecialLinear (r + 1) 𝒪 →* W),
    (∀ g, q (s g) = g.val) → (∀ g, q (t g) = g.val) → s = t

theorem tameIntegralSection_eq_of_splitting : TameIntegralSectionUniquenessStatement q := by
  intro n hn hni hc hk s t hs ht
  let J := integralSpecialLinear (r + 1) 𝒪
  let S := (s.eqLocus t).map J.subtype
  have hS : J ≤ S := by
    refine integralSpecialLinear_le_of_transvection_mem S fun i j hij a => ?_
    let u := integralTransvectionHom 𝒪 hij
    refine ⟨u (Multiplicative.ofAdd a), ?_, rfl⟩
    let b : 𝒪 := ⟨(n : F)⁻¹ * a, (𝒪).mul_mem hni a.property⟩
    have hab : n • b = a := by
      apply Subtype.ext
      change n • ((n : F)⁻¹ * (a : F)) = (a : F)
      rw [nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    have hp : q (s (u (Multiplicative.ofAdd b))) = q (t (u (Multiplicative.ofAdd b))) :=
      (hs _).trans (ht _).symm
    change s (u (Multiplicative.ofAdd a)) = t (u (Multiplicative.ofAdd a))
    rw [← hab]
    change s (u ((Multiplicative.ofAdd b) ^ n)) = t (u ((Multiplicative.ofAdd b) ^ n))
    simp only [map_pow]
    exact pow_eq_of_map_eq_of_central_kernel n q hc hk hp
  ext g
  obtain ⟨g', hg', he⟩ := hS g.property
  have hgg : g' = g := Subtype.ext he
  rwa [hgg] at hg'

end Langlands.KazhdanPatterson
