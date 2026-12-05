import Langlands.AbelianScheme.ComplexAppellHumbertStatement
import Langlands.AbelianScheme.ToricWeilGenericComparison

/-! # Finite Weil values of a Mumford homomorphism as point comparisons on `A` -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
set_option quotPrecheck false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule
open Langlands.GroupScheme PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.Picard.LineBundle (IsoClasses isoClass pullbackHom)

local notation "pb" => Scheme.Modules.pullback

/-- The base `Spec ℂ` has exactly one point. -/
lemma complexBase_unique : Nonempty (Unique ComplexBase) :=
  ⟨⟨⟨IsLocalRing.closedPoint ℂ⟩, fun z ↦ Subsingleton.elim (α := PrimeSpectrum ℂ) z _⟩⟩

variable {A : AbelianScheme ComplexBase}

/-- Translation `x ↦ v + x` of the underlying scheme of `A` by a complex point `v`. -/
def complexTranslation (v : complexTest ⟶ A.X) : A.X.left ⟶ A.X.left :=
  (((Over.homMk A.X.hom : A.X ⟶ complexTest) ≫ v) * 𝟙 A.X).left

/-- Translating a family of points `q` by `v` multiplies it by `v`. -/
lemma comp_complexTranslation {Z : Over ComplexBase} (q : Z ⟶ A.X) (v : complexTest ⟶ A.X) :
    q.left ≫ complexTranslation v = (((Over.homMk Z.hom : Z ⟶ complexTest) ≫ v) * q).left := by
  have hq : q ≫ (Over.homMk A.X.hom : A.X ⟶ complexTest) = Over.homMk Z.hom := by
    ext
    exact Over.w q
  rw [complexTranslation, ← Over.comp_left, MonObj.comp_mul, Category.comp_id,
    ← Category.assoc, hq]

/-- Translating a complex point `q` by `v` gives the point `v + q`. -/
lemma point_comp_complexTranslation (q v : complexTest ⟶ A.X) :
    q.left ≫ complexTranslation v = (v * q).left := by
  rw [comp_complexTranslation]
  congr 3

variable (P : Prerequisites.{0}) (W : DualWitness A)

local notation "β" => finiteWeilLevelBilinearMap P.preservation P.composition P.unitCoherence
  P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle W.evaluation
local notation "f" n:arg => multiplication A (n : ℤ)
local notation "m" n:arg => (GroupScheme.multiplication A.toGrp (n : ℤ)).hom.hom
local notation "r" => pullback.snd (𝟙 ComplexBase) A.X.hom

/-- The finite Weil value of two complex `n`-torsion points `x` and `y`, the second carried
to the dual by `lam`, compares the two evaluations at the origin and at `x` of any
trivialization of the `[n]`-pullback of any module `N` on `A` whose pullback to
`Spec ℂ ×_ℂ A` is the dual point family of `lam (y)`. -/
theorem levelWeil_eq_unitAut (lam : A ⟶ W.dual P) (n : ℕ)
    (x y : GroupScheme.Tate.Level A.toGrp complexTest n) {N : A.X.left.Modules}
    (e : (pb r).obj N ≅
      (dualPointFamily A W.hasDual (y.toMul.val ≫ (groupHom lam).hom.hom)).obj.carrier)
    (α : (pb (m n).left).obj N ≅ structureModule A.X.left)
    (h : (1 : complexTest ⟶ A.X).left ≫ (m n).left = x.toMul.val.left ≫ (m n).left) :
    (β n complexTest x (GroupScheme.Tate.levelMap complexTest (groupHom lam) n y)).toMul.val =
      structureAutScalar (equalCompositeUnitAut (m n).left (1 : complexTest ⟶ A.X).left
        x.toMul.val.left h α) := by
  let v := y.toMul.val
  let w := GroupScheme.Tate.levelMap complexTest (groupHom lam) n y
  let x₀ := GroupScheme.Tate.kernelLift A.toGrp complexTest n x
  let w₀ := GroupScheme.Tate.kernelLift (W.dual P).toGrp complexTest n w
  let p := (homFamilySpaceMap (f n)).app complexTest
  have hsquare : p ≫ r = r ≫ (m n).left := homFamilySpaceMap_snd (f n) complexTest
  let wι := w₀ ≫ (torsionι (W.dual P).toGrp (n : ℤ)).hom.hom
  have hw : wι = v ≫ (groupHom lam).hom.hom :=
    GroupScheme.Tate.kernelLift_ι (W.dual P).toGrp complexTest n w
  let e' : (pb r).obj N ≅ (dualPointFamily A W.hasDual wι).obj.carrier :=
    e ≪≫ eqToIso (congrArg (fun q => (dualPointFamily A W.hasDual q).obj.carrier) hw.symm)
  let α₀ := squarePullbackIso (m n).left p r r hsquare N ≪≫ (pb r).mapIso α ≪≫
    pullbackUnitIso r
  let a := familyPoint (𝟙 complexTest) (1 : complexTest ⟶ A.X)
  let b := familyPoint (𝟙 complexTest) (x₀ ≫ (GroupScheme.kernelι (groupHom (f n))).hom.hom)
  have ha : a ≫ r = (1 : complexTest ⟶ A.X).left := pullback.lift_snd _ _ _
  have hb : b ≫ r = x.toMul.val.left :=
    (pullback.lift_snd _ _ _).trans
      (congrArg Over.Hom.left (GroupScheme.Tate.kernelLift_ι A.toGrp complexTest n x))
  have h₀ : a ≫ p = b ≫ p := familyPoint_kernel_homFamilySpaceMap (f n) (𝟙 complexTest) x₀
  have h₁ : (a ≫ r) ≫ (m n).left = (b ≫ r) ≫ (m n).left := by
    rw [ha, hb]
    exact h
  rw [finiteWeilLevelBilinearMap_apply, finiteWeilPairing_points]
  change Gm.pointsEquiv ComplexBase complexTest (finiteWeilValue P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual
    W.inverseBundle W.evaluation n x₀ w₀ ≫ (mu.incl ComplexBase n).toMul.hom.hom) = _
  rw [finiteWeilValue_unit_eq_pointComparison P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability A W.hasDual W.inverseBundle
    W.evaluation n x₀ w₀ ((pb p).mapIso e'.symm ≪≫ α₀)]
  change structureAutScalar (equalCompositeUnitAut p a b h₀ ((pb p).mapIso e'.symm ≪≫ α₀)) = _
  rw [equalCompositeUnitAut_of_iso, equalCompositeUnitAut_square (m n).left p r r hsquare α a b
    h₀ h₁]
  exact congrArg structureAutScalar (equalCompositeUnitAut_congr _ ha hb _ _ α)

variable (L : LineBundle A.X.left)

/-- The class of the dual point family of `φ_L (v)` on `Spec ℂ ×_ℂ A ≅ A` is the class of
`t_v^* L ⊗ L⁻¹`. -/
theorem isoClass_dualPointFamily_lineBundleMumford (v : complexTest ⟶ A.X) :
    isoClass P.preservation ((RigidifiedLineBundle.forget _).obj
      (dualPointFamily A W.hasDual (v ≫ (groupHom (lineBundleMumford P A W L)).hom.hom))) =
    pullbackHom P.preservation r
      (pullbackHom P.preservation (complexTranslation v) (isoClass P.preservation L) *
        (isoClass P.preservation L)⁻¹) := by
  obtain ⟨_⟩ := complexBase_unique
  let Bn := (LineBundle.pullback (unitSection A)).obj L
  let Mn := (RigidifiedLineBundle.forget _).obj (normalizedBundle P A L)
  have hφ : (groupHom (lineBundleMumford P A W L)).hom.hom =
      mumfordSchemeMapOfLineBundle P.preservation A L Bn.inverse Bn.tensorInverseIso
        Mn.inverse Mn.tensorInverseIso P.square W.hasDual :=
    lineBundleMumford_parameterMap_eq P A W L Bn.inverse Bn.tensorInverseIso
      Mn.inverse Mn.tensorInverseIso
  have hfst : relativeFst A complexTest =
      (Over.homMk (relativeOver A complexTest).hom : relativeOver A complexTest ⟶ complexTest) := by
    ext
    simp
  have h1 : pullbackHom P.preservation (relativeFst A complexTest ≫ v).left
      (isoClass P.preservation L) = 1 :=
    LineBundle.pullbackHom_eq_one_of_factor (Y := ComplexBase) P.preservation
      (relativeFst A complexTest).left v.left rfl _
  have h2 : ((relativeFst A complexTest ≫ v) * relativeSnd A complexTest).left =
      r ≫ complexTranslation v := by
    rw [show r = (relativeSnd A complexTest).left from rfl, comp_complexTranslation, hfst]
  rw [isoClass_forget_eq_familyPointClass, dualPointFamily, familyPointClass_relativePullback,
    hφ, ← Category.assoc, familyPointClass_mumfordSchemeMap_of_unique P A W, h1, inv_one, mul_one, h2,
    ← LineBundle.pullbackHom_comp, relativeSnd_left, map_mul, map_inv]
  rfl

/-- The class identity of `isoClass_dualPointFamily_lineBundleMumford`, for the complex
point `exp(y / n)` attached to a period `y`. -/
theorem nonempty_dualPointFamily_iso (u : ComplexExponential A) (n : ℕ) (hn : 0 < n)
    (y : u.periodLattice) (N : LineBundle A.X.left)
    (hN : isoClass P.preservation N =
      pullbackHom P.preservation (complexTranslation (u.periodTorsionMap n hn y).toMul.val)
        (isoClass P.preservation L) * (isoClass P.preservation L)⁻¹) :
    Nonempty ((pb r).obj N.obj ≅ (dualPointFamily A W.hasDual
      ((u.periodTorsionMap n hn y).toMul.val ≫
        (groupHom (lineBundleMumford P A W L)).hom.hom)).obj.carrier) := by
  have h := isoClass_dualPointFamily_lineBundleMumford P W L
    (u.periodTorsionMap n hn y).toMul.val
  rw [← hN, LineBundle.pullbackHom_isoClass] at h
  obtain ⟨e⟩ := LineBundle.isoClass_eq_iff.mp h.symm
  exact ⟨(LineBundle.forget _).mapIso e⟩

include W in
/-- The `[n]`-pullback of a bundle with the class of `t_v^* L ⊗ L⁻¹` is trivial when `v`
is an `n`-torsion point. -/
theorem nonempty_multiplication_trivialization (n : ℕ)
    (y : GroupScheme.Tate.Level A.toGrp complexTest n) (N : LineBundle A.X.left)
    (hN : isoClass P.preservation N =
      pullbackHom P.preservation (complexTranslation y.toMul.val)
        (isoClass P.preservation L) * (isoClass P.preservation L)⁻¹) :
    Nonempty ((pb (m n).left).obj N.obj ≅ structureModule A.X.left) := by
  let w := GroupScheme.Tate.levelMap complexTest (groupHom (lineBundleMumford P A W L)) n y
  let w₀ := GroupScheme.Tate.kernelLift (W.dual P).toGrp complexTest n w
  let p := (homFamilySpaceMap (f n)).app complexTest
  have hsquare : p ≫ r = r ≫ (m n).left := homFamilySpaceMap_snd (f n) complexTest
  let wι := w₀ ≫ (torsionι (W.dual P).toGrp (n : ℤ)).hom.hom
  have hw : wι = y.toMul.val ≫ (groupHom (lineBundleMumford P A W L)).hom.hom :=
    GroupScheme.Tate.kernelLift_ι (W.dual P).toGrp complexTest n w
  let α₀ := dualKernelPullbackModuleIso W.hasDual P.stability (f n) W.hasDual wι
    (torsion_dualSchemeMap_eq_origin A P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual W.inverseBundle
      W.evaluation n w₀)
  let D := (RigidifiedLineBundle.forget _).obj (dualPointFamily A W.hasDual wι)
  have hD : isoClass P.preservation D = pullbackHom P.preservation r (isoClass P.preservation N) := by
    rw [hN]
    dsimp only [D]
    rw [hw]
    exact isoClass_dualPointFamily_lineBundleMumford P W L y.toMul.val
  have hp : pullbackHom P.preservation p (isoClass P.preservation D) = 1 :=
    LineBundle.isoClass_eq_of_iso (ObjectProperty.isoMk _ α₀ :
      (LineBundle.pullback p).obj D ≅ LineBundle.trivial _)
  have hp' : pullbackHom P.preservation r
      (pullbackHom P.preservation (m n).left (isoClass P.preservation N)) = 1 := by
    rw [LineBundle.pullbackHom_comp, ← hsquare, ← LineBundle.pullbackHom_comp]
    exact (congrArg (pullbackHom P.preservation p) hD).symm.trans hp
  have hm : pullbackHom P.preservation (m n).left (isoClass P.preservation N) = 1 := by
    have := congrArg (pullbackHom P.preservation (inv r)) hp'
    rwa [LineBundle.pullbackHom_comp, IsIso.inv_hom_id, LineBundle.pullbackHom_id, map_one] at this
  rw [LineBundle.pullbackHom_isoClass, ← LineBundle.isoClass_trivial] at hm
  obtain ⟨e⟩ := LineBundle.isoClass_eq_iff.mp hm
  exact ⟨(LineBundle.forget _).mapIso e⟩

/-- There is a line bundle with the class of `t_v^* L ⊗ L⁻¹`. -/
theorem exists_translationDifference (v : complexTest ⟶ A.X) :
    ∃ N : LineBundle A.X.left, isoClass P.preservation N =
      pullbackHom P.preservation (complexTranslation v) (isoClass P.preservation L) *
        (isoClass P.preservation L)⁻¹ := by
  obtain ⟨N, hN⟩ := Quotient.exists_rep
    (pullbackHom P.preservation (complexTranslation v) (isoClass P.preservation L) *
      (isoClass P.preservation L)⁻¹)
  exact ⟨N, hN⟩

end Langlands.AbelianScheme
