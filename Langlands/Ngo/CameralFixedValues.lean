import Langlands.Ngo.CameralWeylValues
import Langlands.Ngo.CameralEvaluation

/-! # The character values of the toral part as a point of the fixed Weil restriction

For a flat algebra `O` over the invariant ring and a point `a ∈ G(O)` fixing the value of the
Kostant section, the character values of the toral part of `a` over the toral cover form a
`W`-equivariant homomorphism from the character lattice to the units of `B ⊗[R] O`, that is, a
point of the fixed Weil restriction over `O`. It is group-like for every multiplication
classifier. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace Langlands.Ngo

namespace CameralValues

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}

set_option hygiene false in
local notation "𝔅" => toralAlgebra k (characterLattice p.torus)
set_option hygiene false in
local notation "ℜ" => toralInvariants k p.rootDatum

attribute [local instance] smulCommClass_toralInvariants

section Fixed

variable {O : Type u} [CommRing O] [Algebra k O] [Algebra ℜ O] [IsScalarTower k ℜ O]
  {b : SchemeAction G (Lie.vectorScheme G)} {a : Lie.AffinePoints G O}
  {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}

omit [Algebra k O] [IsScalarTower k ℜ O] in
/-- The fixed Weil restriction changes coefficients by `id_B ⊗ f`. -/
theorem fixed_map_val {O' : Type u} [CommRing O'] [Algebra ℜ O'] (f : O →ₐ[ℜ] O')
    (u : Cameral.fixedPoints k p.rootDatum (CommAlgCat.of (CommRingCat.of ℜ) O))
    (l : Multiplicative (characterLattice p.torus)) :
    ((((Cameral.fixed k p.rootDatum).map (CommAlgCat.ofHom f)) u).val l : 𝔅 ⊗[ℜ] O') =
      Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) f (u.val l : 𝔅 ⊗[ℜ] O) :=
  rfl

omit [Algebra k O] [IsScalarTower k ℜ O] in
theorem map_eq_pairMap {O' : Type u} [CommRing O'] [Algebra ℜ O'] (f : O →ₐ[ℜ] O')
    (z : 𝔅 ⊗[ℜ] O) : Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) f z = pairMap p f z := by
  induction z using TensorProduct.inductionOn with
  | tmul y o => rfl
  | add y y' h h' => rw [map_add, map_add, h, h']

/-- **The values as a fixed point.** For `O` flat over the invariant ring, the character
values of the toral part of `a` lift to a point of the fixed Weil restriction over `O`, which
is group-like for any `m` along which `a` becomes the product of its two images in
`O ⊗[R] O`. -/
theorem exists_fixed [Module.Flat ℜ O] (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (ha : b.act a (baseValue p ε O) = baseValue p ε O) (m : O →ₐ[ℜ] O ⊗[ℜ] O)
    (hmul : Lie.affineMap G (m.restrictScalars k) a =
      Lie.affineMap G ((pairLeft p O).restrictScalars k) a *
        Lie.affineMap G ((pairRight p O).restrictScalars k) a) :
    ∃ u : Cameral.fixedPoints k p.rootDatum (CommAlgCat.of (CommRingCat.of ℜ) O),
      (∀ lam, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (u.val lam : 𝔅 ⊗[ℜ] O) =
        (coverValues p ε O a lam : Cover p O)) ∧
      (Cameral.fixed k p.rootDatum).map (CommAlgCat.ofHom m) u =
        (Cameral.fixed k p.rootDatum).map (CommAlgCat.ofHom (pairLeft p O)) u *
          (Cameral.fixed k p.rootDatum).map (CommAlgCat.ofHom (pairRight p O)) u := by
  obtain ⟨v, hv⟩ := exists_values hc hb hχ hε ha m hmul
  have hw : ∀ (w : p.rootDatum.weylGroup) (x : characterLattice p.torus),
      v (.ofAdd (Local.characterAction p.rootDatum w x)) =
        Units.map (FixedWeil.act (toralInvariantAction k p.rootDatum)
          (CommAlgCat.of (CommRingCat.of ℜ) O) w).toMonoidHom (v (.ofAdd x)) := fun w x =>
    Units.ext (values_weyl hc hb hχ hε ha (fun l => (hv l).1) w x)
  refine ⟨⟨v, hw⟩, fun lam => (hv lam).1, ?_⟩
  apply Subtype.ext
  apply MonoidHom.ext
  intro l
  apply Units.ext
  change Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) m (v l : 𝔅 ⊗[ℜ] O) =
    Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) (pairLeft p O) (v l : 𝔅 ⊗[ℜ] O) *
      Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) (pairRight p O) (v l : 𝔅 ⊗[ℜ] O)
  rw [map_eq_pairMap, map_eq_pairMap, map_eq_pairMap]
  exact (hv l).2

/-- **The normalization at a lift.** Let `a₀` be a point of the regular centralizer over `O`
and `u` a point of the fixed Weil restriction over `O` lifting the character values of the
toral part of `a₀`. For a regular lift `x` of an algebra `A` over the invariant ring, a
conjugator `g` of the toral vector at `x` into the section and any `c : O → A`, the image of
`a₀` under `c` is `g t g⁻¹` for a point `t` of the torus whose character values are the
evaluations at `x` of the image of `u` under `c`. -/
theorem exists_conj_value (hc : GoodCharacteristic k p.base)
    (hb : Lie.RepresentsAdjoint G b) (hχ : IsCharacteristicMap p χ) (hε : IsKostantSection p χ ε)
    (a₀ : Lie.AffinePoints (R := CommRingCat.of ℜ) (regularCentralizer b ε) O)
    (u : Cameral.fixedPoints k p.rootDatum (CommAlgCat.of (CommRingCat.of ℜ) O))
    (hu : ∀ lam, algebraMap (𝔅 ⊗[ℜ] O) (Cover p O) (u.val lam : 𝔅 ⊗[ℜ] O) =
      (coverValues p ε O (Cameral.jPoint b ε O a₀) lam : Cover p O))
    {A : Type u} [CommRing A] [Algebra k A] [Algebra ℜ A] [IsScalarTower k ℜ A]
    (x : 𝔅 →ₐ[ℜ] A) (hx : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (ξ : lieKernel p.torus.toGrp A) (hξ : IsToralTangent ξ (x.restrictScalars k))
    (g : Lie.AffinePoints G A)
    (hg : Lie.vectorPoints G A (G.adjoint A g (toralVector p ξ)) =
      sectionValue p ε (x.restrictScalars k))
    (c : O →ₐ[ℜ] A) :
    ∃ t : Lie.AffinePoints p.torus.toGrp A,
      Cameral.jPoint b ε A (Lie.affineMap (R := CommRingCat.of ℜ) (regularCentralizer b ε) c a₀) =
        g * (t ≫ p.inclusion.hom.hom) * g⁻¹ ∧
      ∀ lam : characterLattice p.torus,
        Cameral.evalAt p.rootDatum x
            (Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) c (u.val (.ofAdd lam) : 𝔅 ⊗[ℜ] O)) =
          SplitCharacterPoint.value lam t := by
  have ha : b.act (Cameral.jPoint b ε O a₀) (baseValue p ε O) = baseValue p ε O :=
    (Cameral.exists_jPoint_iff b ε (A := O) _).mp ⟨a₀, rfl⟩
  let φ : 𝔅 ⊗[ℜ] O →ₐ[k] A :=
    (Algebra.TensorProduct.lift x c (fun _ _ => Commute.all _ _)).restrictScalars k
  have hφ : ∀ (z : 𝔅) (o : O), φ (z ⊗ₜ[ℜ] o) = x z * c o := fun z o =>
    Algebra.TensorProduct.lift_tmul x c (fun _ _ => Commute.all _ _) z o
  have hl : φ.comp (left p O) = x.restrictScalars k := AlgHom.ext fun z => by
    change φ (z ⊗ₜ[ℜ] (1 : O)) = x z
    rw [hφ, map_one, mul_one]
  have hr : φ.comp (right p O) = c.restrictScalars k := AlgHom.ext fun o => by
    change φ ((1 : 𝔅) ⊗ₜ[ℜ] o) = c o
    rw [hφ, map_one, one_mul]
  have hx' : IsUnit ((φ.comp (left p O)) (rootDiscriminant k p.rootDatum).val) := by
    rw [hl]
    exact hx
  have hd : IsUnit (φ (disc p O)) := hx'
  have hpt : Lie.affineMap G (φ.comp (right p O)) (Cameral.jPoint b ε O a₀) =
      Cameral.jPoint b ε A (Lie.affineMap (R := CommRingCat.of ℜ) (regularCentralizer b ε) c a₀) := by
    rw [hr, Cameral.jPoint_map b ε c a₀]
  have hev : ∀ z : 𝔅 ⊗[ℜ] O, Cameral.evalAt p.rootDatum x
      (Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) c z) = φ z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul y o =>
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Cameral.evalAt_tmul, hφ]
    | add y y' h h' =>
      rw [map_add (Algebra.TensorProduct.map (AlgHom.id ℜ 𝔅) c) y y', map_add φ y y',
        map_add (Cameral.evalAt p.rootDatum x), h, h']
  obtain ⟨t, ht⟩ := exists_isToralPart hc hb hχ hε (φ.comp (left p O)) hx' _ (act_right ha φ)
  have e1 (lam : characterLattice p.torus) :
      (SplitCharacterPoint.value lam t : A) = φ (u.val (.ofAdd lam) : 𝔅 ⊗[ℜ] O) :=
    value_eq_of_algebraMap hc hb hχ hε ha (hu (.ofAdd lam)) φ hd ht
  rw [hpt, hl] at ht
  have hconj := ht A (AlgHom.id k A) g
  rw [AlgHom.id_comp, Lie.affineMap_id, Lie.affineMap_id] at hconj
  exact ⟨t, hconj ⟨ξ, hξ, hg⟩, fun lam => (hev _).trans (e1 lam).symm⟩

end Fixed

end CameralValues

end Langlands.Ngo
