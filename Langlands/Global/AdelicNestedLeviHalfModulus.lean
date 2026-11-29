import Langlands.Global.AdelicNestedLeviOuterRadical
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.GroupScheme.Lie.AdjointDeterminantReductiveProof
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Reductive.NormalUnipotentRadicalInclusion

/-! # The half modulus of a parabolic inside a Levi -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField TensorProduct Opposite
open scoped CategoryTheory.MonObj TensorProduct NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.Lie

variable {k : Type u} [Field k]
  {P H U : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom P.X.hom] [IsAffineHom H.X.hom] [IsAffineHom U.X.hom]
  (l : H ⟶ P) (r : U ⟶ P) [IsIso (subgroupMultiplication l r)]
  (A : Type u) [CommRing A] [Algebra k A]

set_option maxHeartbeats 650000 in
/-- A multiplication isomorphism of two subgroup schemes gives the direct sum of
their actual dual-number Lie kernels. -/
def multiplicationLieEquiv :
    (Additive (lieKernel H A) × Additive (lieKernel U A)) ≃ₗ[A] Additive (lieKernel P A) := by
  let m := (targetMapLinear l A).coprod (targetMapLinear r A)
  refine LinearEquiv.ofBijective m ⟨?_, ?_⟩
  · rintro ⟨x, y⟩ ⟨x', y'⟩ he
    have h := congrArg (fun z : Additive (lieKernel P A) => z.toMul.val) he
    change (x.toMul.val ≫ l.hom.hom) * (y.toMul.val ≫ r.hom.hom) =
      (x'.toMul.val ≫ l.hom.hom) * (y'.toMul.val ≫ r.hom.hom) at h
    apply Prod.ext
    · apply Additive.toMul.injective
      apply Subtype.ext
      exact (leviComponent_product l r x.toMul.val y.toMul.val).symm.trans
        ((congrArg (leviComponent l r) h).trans (leviComponent_product l r x'.toMul.val y'.toMul.val))
    · apply Additive.toMul.injective
      apply Subtype.ext
      exact (radicalComponent_product l r x.toMul.val y.toMul.val).symm.trans
        ((congrArg (radicalComponent l r) h).trans
          (radicalComponent_product l r x'.toMul.val y'.toMul.val))
  · intro w
    let x := leviComponent l r w.toMul.val
    let y := radicalComponent l r w.toMul.val
    let red := (algSpec (CommRingCat.of k)).map
      (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k A A)).op
    have hred : red ≫ w.toMul.val = 1 := w.toMul.property
    have hx : reduction H x = 1 := by
      change red ≫ leviComponent l r w.toMul.val = 1
      rw [← leviComponent_comp, hred, leviComponent_one]
    have hy : reduction U y = 1 := by
      change red ≫ radicalComponent l r w.toMul.val = 1
      rw [← radicalComponent_comp, hred]
      let T := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))
      simpa only [MonObj.one_comp, one_mul] using
        radicalComponent_product l r (1 : T ⟶ H.X) (1 : T ⟶ U.X)
    refine ⟨(Additive.ofMul ⟨x, hx⟩, Additive.ofMul ⟨y, hy⟩), ?_⟩
    exact Additive.toMul.injective (Subtype.ext (leviComponent_mul_radicalComponent l r _))

private theorem multiplicationLieEquiv_apply
    (x : Additive (lieKernel H A)) (y : Additive (lieKernel U A)) :
    multiplicationLieEquiv l r A (x, y) = targetMapLinear l A x + targetMapLinear r A y := rfl

set_option maxHeartbeats 850000 in
/-- An action describing conjugation on the second factor gives the block diagonal
factorization of the adjoint determinant at first-factor points. -/
theorem det_adjoint_of_multiplication
    [Module.Free A (Additive (lieKernel H A))] [Module.Finite A (Additive (lieKernel H A))]
    [Module.Free A (Additive (lieKernel U A))] [Module.Finite A (Additive (lieKernel U A))]
    (b : AutomorphicAction H U)
    (hb : ∀ (T : Over (Spec (CommRingCat.of k))) (x : T ⟶ H.X) (y : T ⟶ U.X),
      b.act x y ≫ r.hom.hom =
        (x ≫ l.hom.hom) * (y ≫ r.hom.hom) * (x ≫ l.hom.hom)⁻¹)
    (z : Lie.AffinePoints H A) :
    LinearMap.det (adjoint P A (z ≫ l.hom.hom)) =
      LinearMap.det (adjoint H A z) * (LinearEquiv.det (b.differential z)).val := by
  let e := multiplicationLieEquiv l r A
  let f := adjoint P A (z ≫ l.hom.hom)
  let fH := adjoint H A z
  let fU := (b.differential z).toLinearMap
  have hU (y : Additive (lieKernel U A)) :
      f (targetMapLinear r A y) = targetMapLinear r A (fU y) := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (adjoint P A (z ≫ l.hom.hom) (targetMapLinear r A y)).toMul.val =
      (b.differential z y).toMul.val ≫ r.hom.hom
    rw [adjoint_val, AutomorphicAction.differential_val, hb]
    rfl
  have he : f = (e.toLinearMap ∘ₗ LinearMap.prodMap fH fU) ∘ₗ e.symm.toLinearMap := by
    apply LinearMap.ext
    intro w
    obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective w
    change f (e (x, y)) = e (LinearMap.prodMap fH fU (e.symm (e (x, y))))
    rw [e.symm_apply_apply]
    change f (multiplicationLieEquiv l r A (x, y)) =
      multiplicationLieEquiv l r A (fH x, fU y)
    rw [multiplicationLieEquiv_apply, multiplicationLieEquiv_apply, map_add, hU]
    exact congrArg (· + targetMapLinear r A (fU y)) (lieKernelHomLinear_adjoint l z x).symm
  change f.det = fH.det * _
  rw [he, LinearMap.comp_assoc, LinearMap.det_conj, LinearMap.det_prodMap, LinearEquiv.coe_det]

end Langlands.GroupScheme.Lie

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J)

local notation "P" => fam.P L
local notation "Q" => fam.P J
local notation "M" => fam.M J
local notation "N" => fam.U J
local notation "Adele" => Adeles F
local notation "AdeleAlg" => CommAlgCat.of F (Adeles F)

private instance innerClosed : IsClosedImmersion t.p.hom.hom.left := t.parabolic.isClosedSubgroup
private instance innerAffine : IsAffine t.P.X.left := isAffine_of_isAffineHom t.p.hom.hom.left
private instance innerFinite : LocallyOfFiniteType t.P.X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (j := t.p) t.parabolic.isClosedSubgroup

private theorem power_halfModulus_eq_sqrt
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (x : AdelicGroupPoints F H) :
    parameterPower F H (halfModulusParameter F H) x =
      (Real.sqrt ((characterNorm F H (Lie.adjointDeterminantCharacter H).toMul x : ℝ≥0) : ℝ) : ℂ) := by
  set n : ℝ := ((characterNorm F H (Lie.adjointDeterminantCharacter H).toMul x : ℝ≥0) : ℝ)
  have hn : 0 < n := by
    exact_mod_cast pos_iff_ne_zero.mpr (characterNorm F H (Lie.adjointDeterminantCharacter H).toMul x).ne_zero
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn, Complex.ofReal_exp]
  change Complex.exp ((1 / 2 : ℂ) * (Real.log n : ℂ)) = _
  congr 1
  push_cast
  ring

/-- The half modulus on the smaller parabolic, evaluated on the inner parabolic,
is the product of the intrinsic half modulus and the outer half modulus. -/
def NestedLeviHalfModulusStatement : Prop :=
  ∀ (j : t.P ⟶ P), j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J →
    ∀ x : AdelicGroupPoints F t.P,
      parameterPower F P (halfModulusParameter F P) (map F t.P P j x) =
        parameterPower F t.P (halfModulusParameter F t.P) x *
          parameterPower F Q (halfModulusParameter F Q) (map F t.P Q (t.p ≫ fam.l J) x)

set_option maxHeartbeats 1700000 in
theorem nestedLeviHalfModulus : t.NestedLeviHalfModulusStatement := by
  intro j hj x
  obtain ⟨hfac, -⟩ := t.range_innerParabolicFactor_eq j hj
  obtain ⟨u, hu, hInnerMul⟩ := t.outerRadicalFactorization j hj
  let hJ := fam.isCompatible J
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, hJ⟩
  let : IsIso (subgroupMultiplication (fam.l J) (fam.iU J)) :=
    Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication r fam.connectedReductive
      (fam.isUnipotentRadical J)
  let : IsIso (subgroupMultiplication j u) := hInnerMul
  let : IsAffineHom (P).X.hom := (fam.isCompatible L).parabolic.isClosedSubgroup.isAffineHom
  let : IsAffineHom (Q).X.hom := hJ.parabolic.isClosedSubgroup.isAffineHom
  let : IsAffineHom (M).X.hom := hJ.levi.isConnectedReductive.isAffineHom
  let : IsAffineHom t.P.X.hom := t.parabolic.isClosedSubgroup.isAffineHom
  let hN := (fam.isUnipotentRadical J).1
  let : IsClosedImmersion (fam.iU J).hom.hom.left := hN.isClosedSubgroup
  let : IsAffineHom (N).X.hom := hN.isClosedSubgroup.isAffineHom
  let : IsAffine (N).X.left := isAffine_of_isAffineHom (N).X.hom
  let : LocallyOfFiniteType (N).X.hom :=
    IsClosedSubgroup.locallyOfFiniteType (j := fam.iU J) hN.isClosedSubgroup
  let : Mono (fam.iU J).hom.hom := hN.isClosedSubgroup.mono_overHom
  let hInc := IsClosedSubgroup.of_comp hJ.parabolic.isClosedSubgroup
    (t.inclusion_comp ▸ (fam.isCompatible L).parabolic.isClosedSubgroup)
  let : Mono t.inclusion.hom.hom := hInc.mono_overHom
  have hn : (SubgroupFunctor.range (fam.iU J)).IsNormalizedBy (SubgroupFunctor.range (fam.l J)) :=
    fun T g y _ hy => hN.isNormal T g y (Subgroup.mem_top _) hy
  let b := AutomorphicAction.ofNormalizedConjugation (fam.iU J) (fam.l J) hn
  have hb (T : Over (Spec (CommRingCat.of F))) (m : T ⟶ (M).X) (y : T ⟶ (N).X) :
      b.act m y ≫ (fam.iU J).hom.hom =
        (m ≫ (fam.l J).hom.hom) * (y ≫ (fam.iU J).hom.hom) * (m ≫ (fam.l J).hom.hom)⁻¹ :=
    AutomorphicAction.ofNormalizedConjugation_act_comp (fam.iU J) (fam.l J) hn m y
  have hb' (T : Over (Spec (CommRingCat.of F))) (m : T ⟶ t.P.X) (y : T ⟶ (N).X) :
      (b.restrict t.p).act m y ≫ u.hom.hom =
        (m ≫ j.hom.hom) * (y ≫ u.hom.hom) * (m ≫ j.hom.hom)⁻¹ := by
    apply (cancel_mono t.inclusion.hom.hom).mp
    have hu' : u.hom.hom ≫ t.inclusion.hom.hom = (fam.iU J).hom.hom := by
      rw [← Grp.comp_hom_hom, hu]
    have hf' : j.hom.hom ≫ t.inclusion.hom.hom = t.p.hom.hom ≫ (fam.l J).hom.hom := by
      rw [← Grp.comp_hom_hom, hfac, Grp.comp_hom_hom]
    simpa only [AutomorphicAction.restrict_act, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc,
      hu', hf'] using hb T (m ≫ t.p.hom.hom) y
  let basis (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffine H.X.left]
      [LocallyOfFiniteType H.X.hom] :=
    (Pi.basisFun Adele _).map ((Lie.finiteCoordinates H).equiv AdeleAlg).symm
  let : Module.Free Adele (Additive (lieKernel t.P Adele)) := Module.Free.of_basis (basis t.P)
  let : Module.Finite Adele (Additive (lieKernel t.P Adele)) := Module.Finite.of_basis (basis t.P)
  let : Module.Free Adele (Additive (lieKernel M Adele)) := Module.Free.of_basis (basis M)
  let : Module.Finite Adele (Additive (lieKernel M Adele)) := Module.Finite.of_basis (basis M)
  let : Module.Free Adele (Additive (lieKernel N Adele)) := Module.Free.of_basis (basis N)
  let : Module.Finite Adele (Additive (lieKernel N Adele)) := Module.Finite.of_basis (basis N)
  have hDetM : LinearMap.det (adjoint M Adele (x ≫ t.p.hom.hom)) = 1 := by
    rw [← Lie.adjointDeterminantCharacter_val M AdeleAlg,
      Lie.connectedReductiveAdjointDeterminant F M hJ.levi.isConnectedReductive]
    exact congrArg Units.val (characterUnits_zero F M AdeleAlg (x ≫ t.p.hom.hom))
  have hDet :
      LinearMap.det (adjoint P Adele (map F t.P P j x)) =
        LinearMap.det (adjoint t.P Adele x) *
          LinearMap.det (adjoint Q Adele (map F t.P Q (t.p ≫ fam.l J) x)) := by
    change (adjoint P Adele (x ≫ j.hom.hom)).det =
      (adjoint t.P Adele x).det * (adjoint Q Adele (x ≫ (t.p ≫ fam.l J).hom.hom)).det
    rw [Grp.comp_hom_hom, ← Category.assoc, Lie.det_adjoint_of_multiplication (fam.l J)
      (fam.iU J) Adele b hb, hDetM, one_mul, Lie.det_adjoint_of_multiplication j u Adele
      (b.restrict t.p) hb', AutomorphicAction.differential_restrict]
  have hnrm : characterNorm F P (Lie.adjointDeterminantCharacter P).toMul (map F t.P P j x) =
      characterNorm F t.P (Lie.adjointDeterminantCharacter t.P).toMul x *
        characterNorm F Q (Lie.adjointDeterminantCharacter Q).toMul
          (map F t.P Q (t.p ≫ fam.l J) x) := by
    change IdeleAbsoluteValue.full F
        (character F P (Lie.adjointDeterminantCharacter P).toMul (map F t.P P j x)) =
      IdeleAbsoluteValue.full F (character F t.P (Lie.adjointDeterminantCharacter t.P).toMul x) *
        IdeleAbsoluteValue.full F (character F Q (Lie.adjointDeterminantCharacter Q).toMul
          (map F t.P Q (t.p ≫ fam.l J) x))
    rw [← map_mul (IdeleAbsoluteValue.full F)]
    apply congrArg (IdeleAbsoluteValue.full F)
    apply Units.ext
    rw [Units.val_mul]
    change (GroupScheme.Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj (op AdeleAlg)).hom
        ((map F t.P P j x) ≫ (Lie.adjointDeterminantCharacter P).toMul.hom.hom)).val =
      (GroupScheme.Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj (op AdeleAlg)).hom
        (x ≫ (Lie.adjointDeterminantCharacter t.P).toMul.hom.hom)).val *
      (GroupScheme.Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj (op AdeleAlg)).hom
        ((map F t.P Q (t.p ≫ fam.l J) x) ≫ (Lie.adjointDeterminantCharacter Q).toMul.hom.hom)).val
    rw [Lie.adjointDeterminantCharacter_val P AdeleAlg (map F t.P P j x),
      Lie.adjointDeterminantCharacter_val t.P AdeleAlg x,
      Lie.adjointDeterminantCharacter_val Q AdeleAlg (map F t.P Q (t.p ≫ fam.l J) x)]
    exact hDet
  rw [power_halfModulus_eq_sqrt, power_halfModulus_eq_sqrt, power_halfModulus_eq_sqrt, hnrm,
    Units.val_mul, NNReal.coe_mul, Real.sqrt_mul (by positivity), Complex.ofReal_mul]

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
