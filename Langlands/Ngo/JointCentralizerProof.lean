import Langlands.Ngo.JointCentralizer
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Dynamic.ClosedSubgroup
import Langlands.GroupScheme.Dynamic.OppositeCellContraction
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability

/-! # A common centralizer path along the positive cocharacter -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

namespace JointCentralizer

variable {R : CommRingCat.{u}} {G : GroupScheme (Spec R)} [IsAffineHom G.X.hom]

/-- Conjugation by a cocharacter preserves the stabilizer of a weight vector
on every affine test. Use the weight equation at the inverse point. -/
private theorem conjugate_mem {ν : (Gm (Spec R)).toGrp ⟶ G}
    {χ : characterLattice (Gm (Spec R))} {y : Additive (lieKernel G R)}
    (hy : y ∈ weightSpace ν χ) {A : Type u} [CommRing A] [Algebra R A]
    (a : Lie.AffinePoints (Gm (Spec R)).toGrp A) (g : Lie.AffinePoints G A)
    (hg : g ∈ (Lie.elementCentralizer G y.toMul).carrier _) :
    (a ≫ ν.hom.hom) * g * (a ≫ ν.hom.hom)⁻¹ ∈
      (Lie.elementCentralizer G y.toMul).carrier _ := by
  have ha := mem_weightSpace.mp hy A a⁻¹
  rw [GrpObj.inv_comp] at ha
  rw [Lie.mem_elementCentralizer_adjoint_iff, ofMul_toMul] at hg ⊢
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha,
    LinearMap.map_smul, hg, ← ha, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
  rfl

/-- Membership in a closed subgroup on the punctured line suffices for
membership on the whole line. -/
private theorem extension_mem {S : Scheme.{u}} {H : GroupScheme S} {T : Over S}
    {F : SubgroupFunctor H} (hF : F.IsClosedRepresentable)
    {e : T ⊗ AffineLine.scheme S ⟶ H.X}
    (he : T ◁ AffineLine.unitInclusion S ≫ e ∈ F.carrier _) : e ∈ F.carrier _ := by
  obtain ⟨_, i, hi, hic⟩ := hF
  rw [← hi.2] at he ⊢
  obtain ⟨o, ho⟩ := SubgroupFunctor.mem_range.mp he
  let : IsClosedImmersion i.hom.hom.left := hic
  exact SubgroupFunctor.mem_range.mpr (AffineLine.exists_lift_of_unitInclusion i.hom.hom e o ho)

/-- The full orbit extension stays in the stabilizer of each homogeneous
Lie element fixed by the initial point. -/
private theorem extension_mem_elementCentralizer {k : Type u} [Field k]
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom] (p : SplitPinning H)
    {y : Additive (lieKernel H k)} {m : ℤ} (hy : y ∈ principalGrade p m)
    {g : Lie.AffinePoints H k} (hg : adjoint H k g y = y)
    {e} (he : Dynamic.IsOrbitExtension p.positiveGm g e) :
    e ∈ (Lie.elementCentralizer H y.toMul).carrier _ := by
  let : Smooth H.X.hom := p.isConnectedReductive.smooth
  have hmem : g ∈ (Lie.elementCentralizer H y.toMul).carrier _ := by
    rw [Lie.mem_elementCentralizer_affine_iff]
    have hid : Algebra.ofId k k = AlgHom.id k k := Subsingleton.elim _ _
    rw [hid, lieKernelMap_id]
    exact congrArg Additive.toMul hg
  rw [principalGrade_eq_weightSpace_positiveGm] at hy
  apply extension_mem (Lie.elementCentralizer_isClosedRepresentable H y.toMul)
  rw [he]
  intro A _ _ b
  have hm := conjugate_mem hy (b ≫ snd _ _) (b ≫ fst _ _ ≫ g)
    ((Lie.elementCentralizer H y.toMul).comp_mem b
      ((Lie.elementCentralizer H y.toMul).comp_mem (fst _ _) hmem))
  simpa only [Dynamic.orbit, MonObj.comp_mul, GrpObj.comp_inv, Category.assoc,
    Category.id_comp] using hm A (𝟙 _)

private abbrev test (R : CommRingCat.{u}) (A : Type u) [CommRing A] [Algebra R A] :=
  (algSpec R).obj (op (CommAlgCat.of R A))

/-- The point of the relative affine line with coordinate `X`, using the
same test schemes as `Lie.affineMap`. -/
private def parameter (R : CommRingCat.{u}) :
    test R (Polynomial R) ⟶ test R R ⊗ AffineLine.scheme (Spec R) :=
  lift ((algSpec R).map (CommAlgCat.ofHom (Algebra.ofId R (Polynomial R))).op)
    ((AffineLine.homEquiv _).symm ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv
      Polynomial.X))

/-- A section of the affine line with coordinate `c` is computed on the
polynomial test by `aeval c`. -/
private theorem specialize (c : R) (s : test R R ⟶ AffineLine.scheme (Spec R))
    (hs : AffineLine.homEquiv _ s = (Scheme.ΓSpecIso R).inv c) :
    (algSpec R).map (CommAlgCat.ofHom (Polynomial.aeval c)).op ≫ parameter R =
      lift (𝟙 _) s := by
  rw [parameter, comp_lift]
  congr 1
  · rw [← Functor.map_comp, ← (algSpec R).map_id]
    congr 1
    apply Quiver.Hom.unop_inj
    exact CommAlgCat.hom_ext (Subsingleton.elim _ _)
  · apply AffineLine.hom_ext
    erw [AffineLine.homEquiv_comp, Equiv.apply_symm_apply, hs]
    change (Spec.map (CommRingCat.ofHom (Polynomial.aeval c).toRingHom)).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial R))).inv Polynomial.X) = _
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    exact congrArg (Scheme.ΓSpecIso R).inv (Polynomial.aeval_X c)

private theorem specialize_zero {H : GroupScheme (Spec R)}
    (e : test R R ⊗ AffineLine.scheme (Spec R) ⟶ H.X) :
    Lie.affineMap H (Polynomial.aeval (0 : R)) (parameter R ≫ e) = Dynamic.evalZero e := by
  rw [Lie.affineMap_apply, ← Category.assoc, Dynamic.evalZero,
    specialize 0 (toUnit _ ≫ AffineLine.zeroSection _) (by
      rw [AffineLine.homEquiv_comp_zeroSection, map_zero]
      rfl)]

private theorem specialize_one {H : GroupScheme (Spec R)}
    (e : test R R ⊗ AffineLine.scheme (Spec R) ⟶ H.X) :
    Lie.affineMap H (Polynomial.aeval (1 : R)) (parameter R ≫ e) = Dynamic.evalOne e := by
  rw [Lie.affineMap_apply, ← Category.assoc, Dynamic.evalOne,
    specialize 1 ((1 : test R R ⟶ (Gm (Spec R)).X) ≫ AffineLine.unitInclusion _) (by
      rw [AffineLine.homEquiv_comp_unitInclusion, map_one, map_one]
      rfl)]

end JointCentralizer

open JointCentralizer in
/-- Contract a point fixing both homogeneous elements to a torus point,
keeping both fixed over the entire polynomial ring. -/
theorem jointCentralizerContraction : JointCentralizerContractionStatement.{u} := by
  intro k _ _ G _ p t n ht hn g hg hgt hgn
  obtain ⟨e, he⟩ := (Dynamic.mem_parabolic p.positiveGm).mp hg
  let q := parameter (CommRingCat.of k)
  refine ⟨q ≫ e, (Lie.elementCentralizer G t.toMul).comp_mem q
    (extension_mem_elementCentralizer p ht hgt he),
    (Lie.elementCentralizer G n.toMul).comp_mem q
    (extension_mem_elementCentralizer p hn hgn he), ?_, ?_⟩
  · exact (specialize_one e).trans (he.evalOne p.positiveGm)
  · have hl : Dynamic.HasLimit p.positiveGm g (Dynamic.evalZero e) := ⟨e, he, rfl⟩
    have hz := hl.mem_centralizer p.positiveGm
    rw [p.centralizer_positiveGm] at hz
    obtain ⟨z, hze⟩ := SubgroupFunctor.mem_range.mp hz
    exact ⟨z, (specialize_zero e).trans hze.symm⟩

end Langlands.Ngo
