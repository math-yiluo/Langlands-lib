import Langlands.Stabilization.Singular.SL2Product

/-! # A singular centralizer in the product of two special linear groups -/

universe u

namespace Langlands.Stabilization.Singular

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme Endoscopy.EllipticSL2
open CategoryTheory.MonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj

set_option autoImplicit false

namespace SL2Product

section Matrices

variable {R : Type u} [CommRing R] {d : R} {z : Torus d}

/-- Two entries of the commutation relation recover the bottom row. -/
theorem bottomRow (hz : IsUnit z.val.val.im) (g : SL(2, R))
    (h : Commute g (embed d z)) :
    g.val 1 0 = d * g.val 0 1 ∧ g.val 1 1 = g.val 0 0 := by
  have hm : g.val * (embed d z).val = (embed d z).val * g.val :=
    congrArg Subtype.val h.eq
  rw [embed_val, matrix_apply] at hm
  have h₀ := congrArg (fun A => A 0 0) hm
  have h₁ := congrArg (fun A => A 0 1) hm
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  constructor
  · apply hz.mul_right_cancel
    linear_combination -h₀
  · apply hz.mul_right_cancel
    linear_combination -h₁

theorem inImage (hz : IsUnit z.val.val.im) (g : SL(2, R))
    (h : Commute g (embed d z)) : ∃ w : Torus d, embed d w = g := by
  obtain ⟨h₀, h₁⟩ := bottomRow hz g h
  let a : Extension d := ⟨g.val 0 0, g.val 0 1⟩
  have ha : matrix d a = g.val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix_apply, a, h₀, h₁]
  have hn : Algebra.norm R a = 1 := by rw [← det_matrix, ha, g.property]
  have hu : IsUnit a := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (by
    rw [← norm_eq, hn]
    exact isUnit_one)
  exact ⟨⟨hu.unit, MonoidHom.mem_ker.mpr (Units.ext hn)⟩, Subtype.ext ha⟩

theorem commute_iff (hz : IsUnit z.val.val.im) (g : SL(2, R) × SL(2, R)) :
    Commute g (embed d z, 1) ↔ ∃! w : Torus d × SL(2, R), (embed d w.1, w.2) = g := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := inImage hz g.1 (congrArg Prod.fst h.eq)
    refine ⟨(w, g.2), Prod.ext hw rfl, ?_⟩
    intro v hv
    exact Prod.ext (embed_injective d ((congrArg Prod.fst hv).trans hw.symm))
      (show v.2 = g.2 from congrArg Prod.snd hv)
  · rintro ⟨w, rfl, -⟩
    exact Prod.ext (by simp only [Prod.fst_mul, ← map_mul, mul_comm w.1 z])
      (by simp)

theorem not_central [Nontrivial R] (hz : IsUnit z.val.val.im) :
    (embed d z, (1 : SL(2, R))) ∉ Subgroup.center (SL(2, R) × SL(2, R)) := by
  let l : SL(2, R) := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  intro he
  have h : Commute l (embed d z) := congrArg Prod.fst (Subgroup.mem_center_iff.mp he (l, 1))
  have h₀ : (1 : R) = d * 0 := (bottomRow hz l h).1
  exact one_ne_zero (h₀.trans (mul_zero d))

theorem central (z : Torus d) :
    (z, (1 : SL(2, R))) ∈ Subgroup.center (Torus d × SL(2, R)) := by
  rw [Subgroup.mem_center_iff]
  intro g
  exact Prod.ext (mul_comm g.1 z) (by simp)

end Matrices

open CategoryTheory.CartesianMonoidalCategory

section Products

variable {B : Scheme.{u}} {T G : GroupScheme B} (f : T ⟶ G) (H : GroupScheme B)

theorem product_comp {X : Over B} (v : X ⟶ (T ⊗ H).X) :
    productPointsEquiv G H X (v ≫ (f ⊗ₘ 𝟙 H).hom.hom) =
      ((productPointsEquiv T H X v).1 ≫ f.hom.hom, (productPointsEquiv T H X v).2) := by
  change productPointsEquiv G H X (v ≫ (f.hom.hom ⊗ₘ 𝟙 H.X)) = _
  apply Prod.ext <;> simp only [productPointsEquiv_fst, productPointsEquiv_snd,
    Category.assoc, tensorHom_fst, tensorHom_snd, Category.comp_id]

theorem mono_product (hf : Mono f.hom.hom) : Mono (f ⊗ₘ 𝟙 H).hom.hom := by
  constructor
  intro X v w h
  have h' := congrArg (productPointsEquiv G H X) h
  rw [product_comp, product_comp] at h'
  apply (productPointsEquiv T H X).injective
  apply Prod.ext
  · exact (cancel_mono f.hom.hom).mp (congrArg Prod.fst h')
  · have hs := congrArg Prod.snd h'
    exact hs

/-- A point centralizer times a whole group represents the centralizer of the point
paired with the identity. -/
theorem represents_product (x : 𝟙_ (Over B) ⟶ G.X)
    (hx : (G.pointCentralizer x).IsRepresentedBy f) :
    ((G ⊗ H).pointCentralizer ((productPointsEquiv G H (𝟙_ _)).symm (x, 1))).IsRepresentedBy
      (f ⊗ₘ 𝟙 H) := by
  refine ⟨mono_product f H hx.1, SubgroupFunctor.ext fun X => Subgroup.ext fun v => ?_⟩
  rw [SubgroupFunctor.mem_range, mem_pointCentralizer,
    ← (productPointsEquiv G H X).injective.eq_iff, map_mul, map_mul,
    productPointsEquiv_naturality, MulEquiv.apply_symm_apply]
  simp only [Prod.ext_iff, Prod.fst_mul, Prod.snd_mul, MonObj.comp_one, mul_one,
    one_mul, and_true]
  rw [← mem_pointCentralizer, ← hx.2, SubgroupFunctor.mem_range]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(productPointsEquiv T H X w).1, (congrArg Prod.fst (product_comp f H w)).symm⟩
  · rintro ⟨w, hw⟩
    refine ⟨(productPointsEquiv T H X).symm (w, (productPointsEquiv G H X v).2), ?_⟩
    apply (productPointsEquiv G H X).injective
    rw [product_comp, MulEquiv.apply_symm_apply]
    exact Prod.ext hw rfl

end Products

section Scheme

variable {F : Type u} [Field F] {d : F} {z : Torus d}

local notation "A" => CommRingCat.of F
local notation "S" => SpecialLinear.groupScheme (Fin 2) A

/-- Commutation after pullback to a test scheme cuts out exactly the quadratic norm kernel. -/
theorem represents (hz : IsUnit z.val.val.im) :
    ((S).pointCentralizer (rationalSection d z)).IsRepresentedBy (schemeEmbed d) := by
  refine ⟨mono_schemeEmbed d, SubgroupFunctor.ext fun X => Subgroup.ext fun v => ?_⟩
  let e := SpecialLinear.pointsEquiv (Fin 2) A X
  let w := mapTorus (algebraMap F (testRing X)) d z
  have hw : IsUnit w.val.val.im := hz.map (algebraMap F (testRing X))
  rw [SubgroupFunctor.mem_range, mem_pointCentralizer, ← e.injective.eq_iff, map_mul, map_mul]
  dsimp only [e]
  rw [pointsEquiv_rationalSection]
  constructor
  · rintro ⟨y, rfl⟩
    rw [pointsEquiv_schemeEmbed]
    exact (Commute.all (schemePointsEquiv d X y) w).map (embed (algebraMap F (testRing X) d))
  · intro h
    obtain ⟨a, ha⟩ := inImage hw (e v) h
    refine ⟨(schemePointsEquiv d X).symm a, e.injective ?_⟩
    dsimp only [e]
    rw [pointsEquiv_schemeEmbed, MulEquiv.apply_symm_apply]
    exact ha

/-- A torus cannot have the noncommutative second factor as a direct factor. -/
theorem not_torus (T : GroupScheme (Spec A)) (hz : IsUnit z.val.val.im) :
    ¬ IsTorus (T ⊗ S) := by
  intro ht
  let := ht.isCommMonObj
  let p := productPointsEquiv T S (𝟙_ _)
  let e := SpecialLinear.Root.rationalMatrixEquiv (n := Fin 2) F
  have comm (a b : SL(2, F)) : a * b = b * a := by
    let lift (x : SL(2, F)) := p.symm (1, e.symm x)
    have h := congrArg p (mul_comm (lift a) (lift b))
    simp only [lift, map_mul, MulEquiv.apply_symm_apply] at h
    have hs := congrArg Prod.snd h
    apply e.symm.injective
    rw [map_mul, map_mul]
    exact hs
  apply not_central hz
  rw [Subgroup.mem_center_iff]
  intro g
  exact Prod.ext (comm g.1 (embed d z)) (by simp)

end Scheme

end SL2Product

open SL2Product

theorem sl2Product : SL2ProductStatement.{u} := by
  refine ⟨fun _ _ _ _ hz g => commute_iff hz g, ?_⟩
  intro F _ _ d _ z hz
  have hu := isUnit_iff_ne_zero.mpr hz
  exact ⟨not_central hu, central z,
    represents_product _ _ _ (represents hu), not_torus _ hu⟩

end Langlands.Stabilization.Singular
