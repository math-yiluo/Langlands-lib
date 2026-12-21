import Langlands.Endoscopy.Weighted.GeometricClassDescent
import Langlands.GroupScheme.Lie.FieldExtension

/-! # Scalar extension of rational conjugacy classes -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.GeometricLie
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MulAction RationalLie StableOrbit
open scoped CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom]
  {N : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom N.X.hom]

local notation "ME" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F E)) M
private local instance : IsAffineHom (ME).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F E))
  infer_instance

variable (i : (GroupScheme.baseChange (algebraBaseMap F E)).obj M ≅ N)

/-- Change the coefficient field and transport along an isomorphism of the group. -/
def scalarLie : Space M →+ Space N :=
  (Lie.targetMapLinear i.hom E).toAddMonoidHom.comp
    (Lie.kernelFieldExtension (K := E) M).toAdditive

private theorem kernel_extend (x : Space M) :
    Lie.kernelBaseChangeLinearEquiv F E M E
        (Additive.ofMul (Lie.kernelFieldExtension (K := E) M x.toMul)) = (extend E M x).val :=
  congrArg Additive.ofMul ((Lie.kernelBaseChangeEquiv F E M E).apply_symm_apply _)

/-- Rational conjugacy in the transported group gives conjugacy by a coefficient
point of the original group. -/
theorem reflect_smul {x y : Space M} (n : rationalPoints N)
    (h : n • scalarLie i x = scalarLie i y) :
    ∃ g : Points E M, g • (extend E M x).val = (extend E M y).val := by
  let z (v : Space M) := Additive.ofMul (Lie.kernelFieldExtension (K := E) M v.toMul)
  let m := rationalPoints.map i.inv n
  have hm : rationalPoints.map i.hom m = n := by
    change (n ≫ i.inv.hom.hom) ≫ i.hom.hom.hom = n
    rw [Category.assoc, show i.inv.hom.hom ≫ i.hom.hom.hom = 𝟙 _ from
      congrArg (fun f : N ⟶ N => f.hom.hom) i.inv_hom_id, Category.comp_id]
  have hz : m • z x = z y := by
    apply Lie.targetMapLinear_injective i.hom E
    rw [target_smul, hm]
    exact h
  refine ⟨Lie.affineBaseChangeEquiv F E M E (AffineWeil.sectionsCoeffEquiv E ME m), ?_⟩
  have he := congrArg (Lie.kernelBaseChangeLinearEquiv F E M E) hz
  change Lie.kernelBaseChangeLinearEquiv F E M E
    (GroupScheme.adjoint ME E (AffineWeil.sectionsCoeffEquiv E ME m) (z x)) = _ at he
  rw [Lie.kernelBaseChangeLinearEquiv_adjoint] at he
  unfold z at he
  rw [kernel_extend, kernel_extend] at he
  exact he

section Tower
variable (L : Type u) [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]

private theorem kernel_extend_tower (x : Space M) :
    Lie.kernelBaseChangeLinearEquiv F E M L
      (extend L ME (Additive.ofMul (Lie.kernelFieldExtension (K := E) M x.toMul))).val =
      (extend L M x).val := by
  change Lie.kernelBaseChangeLinearEquiv F E M L (lieKernelMapLinear ME (Algebra.ofId E L) _) = _
  rw [Lie.kernelBaseChangeLinearEquiv_naturality, kernel_extend]
  exact extend_tower L M _ x

private theorem extend_target {G : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom G.X.hom]
    (f : G ⟶ N) (x : Space G) : (extend L N (Lie.targetMapLinear f E x)).val =
      Lie.targetMapLinear f L (extend L G x).val :=
  congrArg Additive.ofMul (lieKernelMap_target f (Algebra.ofId E L) x.toMul)

/-- Geometric conjugacy is preserved under scalar extension. -/
theorem transport_smul {x y : Space M} (g : Points L M)
    (hg : g • (extend L M x).val = (extend L M y).val) :
    ∃ a : Points L N, a • (extend L N (scalarLie i x)).val = (extend L N (scalarLie i y)).val := by
  let a := (Lie.affineBaseChangeEquiv F E M L).symm g
  let z (v : Space M) := Additive.ofMul (Lie.kernelFieldExtension (K := E) M v.toMul)
  have ha : GroupScheme.adjoint ME L a (extend L ME (z x)).val = (extend L ME (z y)).val := by
    apply (Lie.kernelBaseChangeLinearEquiv F E M L).injective
    unfold z a
    rw [Lie.kernelBaseChangeLinearEquiv_adjoint, MulEquiv.apply_symm_apply,
      kernel_extend_tower, kernel_extend_tower]
    exact hg
  refine ⟨a ≫ i.hom.hom.hom, ?_⟩
  change GroupScheme.adjoint N L _ (extend L N (Lie.targetMapLinear i.hom E (z x))).val =
    (extend L N (Lie.targetMapLinear i.hom E (z y))).val
  rw [extend_target, extend_target, ← lieKernelHomLinear_adjoint, ha]

end Tower

variable (Ω L : Type u) [Field Ω] [Field L] [Algebra F Ω] [Algebra E L]
    [IsSepClosure F Ω] [IsSepClosure E L]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom]
    (x : Space M) (y : Space N)
    (A : LieClassPoints (Points Ω M) (extend Ω M x))
    (B : LieClassPoints (Points L N) (extend L N y))

omit [IsAffine M.X.left] in
/-- If the two base vectors correspond geometrically, each original transporter
gives an extended class with the required rational conjugacy. -/
theorem exists_scalar_class
    (hy : ∃ a : Points L N, a • (extend L N y).val = (extend L N (scalarLie i x)).val)
    (g : Transporter (Points Ω M) (extend Ω M x)) :
    ∃ d : RationalClasses (Points L N) (extend L N y),
      ∃ n : rationalPoints N, endpoint L N y (B.repr d) =
        n • scalarLie i (endpoint Ω M x g) := by
  let : Algebra F L := Algebra.compHom L (algebraMap F E)
  let : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq' rfl
  have : IsSepClosed L := (inferInstance : IsSepClosure E L).sep_closed
  let f : Ω →ₐ[F] L := IsSepClosed.lift
  have hg : Lie.affineMap M f g.val • (extend L M x).val =
      (extend L M (endpoint Ω M x g)).val := by
    rw [← extend_tower L M f, ← extend_tower L M f (endpoint Ω M x g),
      extend_endpoint, show g.val • (extend Ω M x).val =
        GroupScheme.adjoint M Ω g.val (extend Ω M x).val from rfl, adjoint_naturality]
    rfl
  obtain ⟨a, ha⟩ := hy
  obtain ⟨b, hb⟩ := transport_smul i L _ hg
  have he : (b * a) • (extend L N y).val =
      (extend L N (scalarLie i (endpoint Ω M x g))).val := by rw [mul_smul, ha, hb]
  let t : Transporter (Points L N) (extend L N y) :=
    ⟨b * a, he.symm ▸ (extend L N (scalarLie i (endpoint Ω M x g))).property⟩
  have ht : endpoint L N y t = scalarLie i (endpoint Ω M x g) := by
    apply (fixedEquiv L N).injective
    apply Subtype.ext
    exact (extend_endpoint L N y t).trans he
  let d := rationalClass _ _ t
  obtain ⟨n, hn⟩ := (rationalClass_eq_iff L N y (B.repr d) t).mp (B.class_repr d)
  exact ⟨d, n, by rw [← ht, hn]⟩

/-- Coprime degree and equality of the finite class counts promote scalar extension
to a bijection with rational conjugacy for the chosen endpoints. -/
theorem exists_scalar_class_equiv [FiniteDimensional F E] [IsGalois F E]
    [Finite (RationalClasses (Points Ω M) (extend Ω M x))]
    [Finite (RationalClasses (Points L N) (extend L N y))]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} (j : T.toGrp ⟶ M)
    (hj : (Lie.elementCentralizer M x.toMul).IsRepresentedBy j)
    (hd : (classModulus Ω M x A).Coprime (Module.finrank F E))
    (hy : ∃ a : Points L N, a • (extend L N y).val = (extend L N (scalarLie i x)).val)
    (hc : Nat.card (RationalClasses (Points Ω M) (extend Ω M x)) =
      Nat.card (RationalClasses (Points L N) (extend L N y))) :
    ∃ e : RationalClasses (Points Ω M) (extend Ω M x) ≃
        RationalClasses (Points L N) (extend L N y),
      ∀ c, ∃ n : rationalPoints N, endpoint L N y (B.repr (e c)) =
        n • scalarLie i (endpoint Ω M x (A.repr c)) := by
  choose r n hr using fun c => exists_scalar_class i Ω L x y B hy (A.repr c)
  refine ⟨Equiv.ofBijective r ((Nat.bijective_iff_injective_and_card r).mpr ⟨?_, hc⟩),
    fun c => ⟨n c, hr c⟩⟩
  intro c d h
  have he := hr d
  rw [← h, hr c] at he
  obtain ⟨g, hg⟩ := reflect_smul i (x := endpoint Ω M x (A.repr d))
    (y := endpoint Ω M x (A.repr c)) ((n c)⁻¹ * n d) (by rw [mul_smul, ← he, inv_smul_smul])
  exact class_eq_of_conjugate Ω M x A j hj hd c d g hg

end Langlands.Endoscopy.Weighted.GeometricLie
