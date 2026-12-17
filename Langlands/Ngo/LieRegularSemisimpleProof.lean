import Langlands.Ngo.LieRegularSemisimple
import Langlands.Ngo.LieRegularSemisimpleDimension
import Langlands.Ngo.ChevalleyTorus
import Langlands.Ngo.ToralCentralizerProof
import Langlands.Ngo.ToralRegularPointsProof
import Langlands.Ngo.ToralTangentProof
import Langlands.GroupScheme.Absolute.MaximalTorusConjugacyProof
import Langlands.GroupScheme.GeometricConnectedness
import Langlands.GroupScheme.Lie.AdjointDifferentialBaseChange
import Langlands.GroupScheme.Lie.CommutingSemisimpleTorus
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Lie.ElementCentralizerTorus
import Langlands.GroupScheme.Lie.FieldExtension
import Langlands.GroupScheme.Lie.InnerAdjoint
import Langlands.GroupScheme.Lie.PrimePowerFieldExtension
import Langlands.GroupScheme.Lie.SemisimpleJordanCentralizer
import Langlands.GroupScheme.Lie.SplitTorusSemisimple
import Langlands.GroupScheme.Lie.TangentSemisimplicity
import Langlands.GroupScheme.Lie.VectorSchemeProof
import Langlands.GroupScheme.Rational.MaximalTorusConjugatorCaseCConjugator
import Langlands.GroupScheme.Rational.SubgroupIntersectionBaseChangeProperties
import Langlands.GroupScheme.Torus.FiniteGaloisSplittingProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeProof
import Langlands.GroupScheme.Torus.SplitReflection
import Langlands.AlgebraicGeometry.AffineClosedFactorizationLocus
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Regular semisimple fibres of the characteristic map -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.GroupScheme.Lie

set_option maxHeartbeats 800000

universe u

namespace Langlands.Ngo

namespace RegularSemisimple

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {χ : vectorScheme G ⟶ toralBase k p.rootDatum}
  {A : Type u} [CommRing A] [Algebra k A] {d : ℕ}

private theorem eval_coeff (ρ : MatrixRepresentation G (Fin d)) (n : ℕ)
    (y : Additive (lieKernel G A)) :
    evaluation G A y ((ρ.tangentMatrix (functionAlgebra G)
      ((evaluation G (functionAlgebra G)).symm (AlgHom.id k _)).toMul).charpoly.coeff n) =
    (ρ.tangentMatrix A y.toMul).charpoly.coeff n := by
  let z := (evaluation G (functionAlgebra G)).symm (AlgHom.id k _)
  have hz : lieKernelMap G (evaluation G A y) z.toMul = y.toMul := by
    apply Additive.ofMul.injective
    apply (evaluation G A).injective
    rw [evaluation_naturality,
      show evaluation G (functionAlgebra G) z = _ from Equiv.apply_symm_apply _ _, AlgHom.comp_id]
    rfl
  have h := ρ.tangentMatrix_naturality (evaluation G A y) z.toMul
  rw [hz] at h
  rw [h]
  change _ = (((ρ.tangentMatrix _ z.toMul).map (evaluation G A y).toRingHom).charpoly.coeff n)
  rw [Matrix.charpoly_map, Polynomial.coeff_map]
  rfl

/-- Conjugation preserves the characteristic polynomial of a tangent matrix. -/
theorem charpoly_conj (ρ : MatrixRepresentation G (Fin d)) (g : AffinePoints G A)
    (y : Additive (lieKernel G A)) :
    (ρ.tangentMatrix A (adjoint G A g y).toMul).charpoly =
      (ρ.tangentMatrix A y.toMul).charpoly := by
  rw [adjoint_toMul, ρ.tangentMatrix_conjugation, Matrix.charpoly_mul_comm, ← mul_assoc,
    Units.inv_mul, one_mul]

/-- Adjoint-invariant functions take equal values on points in the same fibre. -/
theorem eval_eq (hχ : IsCharacteristicMap p χ) {x y : Additive (lieKernel G A)}
    (hxy : vectorPoints G A x ≫ χ = vectorPoints G A y ≫ χ) (f : adjointInvariants G) :
    evaluation G A x f.val = evaluation G A y f.val := by
  obtain ⟨e, _, rfl⟩ := hχ
  rw [vectorPoints_apply, vectorPoints_apply, characteristicMapOf] at hxy
  erw [← Functor.map_comp, ← Functor.map_comp] at hxy
  have h := algSpec.fullyFaithful.map_injective hxy
  have hh := congrArg (fun z => z.unop.hom (e f)) h
  change evaluation G A x (e.symm (e f)).val = evaluation G A y (e.symm (e f)).val at hh
  rwa [e.symm_apply_apply] at hh

/-- Differentials of representations have constant characteristic polynomial
on the fibres of the characteristic map, on arbitrary affine tests. -/
theorem charpoly_eq (hχ : IsCharacteristicMap p χ) {x y : Additive (lieKernel G A)}
    (hxy : vectorPoints G A x ≫ χ = vectorPoints G A y ≫ χ)
    (ρ : MatrixRepresentation G (Fin d)) :
    (ρ.tangentMatrix A x.toMul).charpoly = (ρ.tangentMatrix A y.toMul).charpoly := by
  apply Polynomial.ext
  intro n
  rw [← eval_coeff ρ n x, ← eval_coeff ρ n y]
  refine eval_eq hχ hxy ⟨(ρ.tangentMatrix (functionAlgebra G)
    ((evaluation G (functionAlgebra G)).symm (AlgHom.id k _)).toMul).charpoly.coeff n, ?_⟩
  intro B _ _ g z
  rw [eval_coeff, eval_coeff, charpoly_conj]

open Module Langlands.LinearAlgebra

private theorem ker_jordan_le [PerfectField k] (f : Module.End k (Fin d → k)) :
    LinearMap.ker (jordanSemisimplePart f) ≤ f.maxGenEigenspace 0 := by
  obtain ⟨_, ⟨n, hn⟩, _, hcomm⟩ := jordanSemisimplePart_properties f
  intro x hx
  rw [LinearMap.mem_ker] at hx
  rw [Module.End.mem_maxGenEigenspace, zero_smul, sub_zero]
  have he (i : ℕ) : (f ^ i) x = (jordanNilpotentPart f ^ i) x := by
    induction i with
    | zero => rw [pow_zero, pow_zero]
    | succ i ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih]
      have hz := LinearMap.congr_fun (hcomm.pow_left i).symm.eq x
      rw [Module.End.mul_apply, Module.End.mul_apply, hx, map_zero] at hz
      exact (show _ = f _ - jordanSemisimplePart f _ by rw [hz, sub_zero])
  exact ⟨n, by rw [he, hn, LinearMap.zero_apply]⟩

section

variable [LocallyOfFiniteType G.X.hom] (C : FiniteCoordinates G d)

private theorem finrank_centralizer (X : lieKernel G k) :
    finrank k (elementCentralizerLie G X) =
    finrank k (LinearMap.ker (adjointDifferentialFamily C (Additive.ofMul X))) := by
  let e : Additive (lieKernel G k) ≃ₗ[k] (Fin d → k) := C.equiv (.of (CommRingCat.of k) k)
  refine (e.submoduleMap (elementCentralizerLie G X)).finrank_eq.trans ?_
  suffices (elementCentralizerLie G X).map e.toLinearMap =
      LinearMap.ker (adjointDifferentialFamily C (Additive.ofMul X)) by rw [this]
  ext v
  obtain ⟨x, rfl⟩ := e.surjective v
  rw [LinearMap.mem_ker, ← show x ∈ elementCentralizerLie G X ↔
    (adjointDifferentialFamily C (Additive.ofMul X)) (e x) = 0 from
    mem_elementCentralizerLie_iff_adjointDifferential_self C X x.toMul]
  exact ⟨fun ⟨v, hv, he⟩ => e.injective he ▸ hv, fun hx => ⟨x, hx, rfl⟩⟩

/-- The Lie centralizer of the semisimple component has dimension bounded
by the Lie centralizer dimension of a semisimple vector with the same
adjoint characteristic polynomial. -/
theorem finrank_le [IsAlgClosed k] (X Y : lieKernel G k) (hX : IsSemisimpleElement G X)
    (h : ((adjointRepresentation C).tangentMatrix k Y).charpoly =
      ((adjointRepresentation C).tangentMatrix k X).charpoly) :
    finrank k (elementCentralizerLie G (semisimpleKernel G Y)) ≤
    finrank k (elementCentralizerLie G X) := by
  have hs : (adjointDifferentialFamily C (Additive.ofMul X)).IsSemisimple :=
    (hX d (adjointRepresentation C)).isSemisimple
  rw [finrank_centralizer C, finrank_centralizer C, adjointDifferentialFamily_semisimpleKernel]
  apply (Submodule.finrank_mono (ker_jordan_le _)).trans
  rw [← Module.End.eigenspace_zero, ← hs.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    LinearMap.finrank_maxGenEigenspace_zero_eq, LinearMap.finrank_maxGenEigenspace_zero_eq,
    adjointDifferentialFamily_apply, adjointDifferentialFamily_apply,
    Matrix.charpoly_toLin', Matrix.charpoly_toLin', h]

end

section

variable [IsAlgClosed k] [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom T.toGrp.X.hom]
    {i : T.toGrp ⟶ G}

/-- A vector whose adjoint polynomial agrees with that of a toral vector
having minimal Lie centralizer lies in a conjugate of the toral subspace. -/
theorem conjugate_of_charpoly (C : FiniteCoordinates G d) (hi : IsMaximalTorus i)
    (t : lieKernel T.toGrp k) (ht : elementCentralizerLie G (targetMap i k t) =
      LinearMap.range (targetMapLinear i k)) (Y : lieKernel G k)
    (h : ((adjointRepresentation C).tangentMatrix k Y).charpoly =
      ((adjointRepresentation C).tangentMatrix k (targetMap i k t)).charpoly) :
    ∃ (g : AffinePoints G k) (s : lieKernel T.toGrp k),
      adjoint G k g (Additive.ofMul Y) = Additive.ofMul (targetMap i k s) := by
  let Z := semisimpleKernel G Y
  obtain ⟨S, j, hj, hS⟩ := exists_isMaximalTorus_forall_tangent_of_pairwise
    1 G [Z] rfl (by simpa [Z] using isSemisimpleElement_semisimpleKernel G Y) (by simp)
  obtain ⟨s, hs⟩ := hS Z List.mem_cons_self
  obtain ⟨g, φ, hg⟩ := maximalTorusConjugacy k G S T j i hj hi
  let e : S.toGrp ≅ T.toGrp :=
    { hom := CommGroupScheme.groupHom φ.hom
      inv := CommGroupScheme.groupHom φ.inv
      hom_inv_id := congrArg Additive.toMul φ.hom_inv_id
      inv_hom_id := congrArg Additive.toMul φ.inv_hom_id }
  have : IsAffineHom S.toGrp.X.hom := hj.2.1.isAffineHom
  have : Mono j.hom.hom := hj.2.1.mono_overHom
  have : Mono i.hom.hom := hi.2.1.mono_overHom
  have hle : LinearMap.range (targetMapLinear j k) ≤ elementCentralizerLie G Z := by
    rintro _ ⟨v, rfl⟩
    rw [← hs]
    exact range_le_elementCentralizer_target j s _ (SubgroupFunctor.mem_range.mpr ⟨v.toMul.val, rfl⟩)
  have hsplit := hi.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting
  have hr := finrank_le C _ Y ((isSemisimpleElement_of_isSplitTorus hsplit t).map i) h
  rw [ht, LinearMap.finrank_range_of_inj (targetMapLinear_injective i k)] at hr
  have heq : LinearMap.range (targetMapLinear j k) = elementCentralizerLie G Z := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    apply le_antisymm (Submodule.finrank_mono hle)
    rw [LinearMap.finrank_range_of_inj (targetMapLinear_injective j k)]
    exact hr.trans (dimension_eq_of_iso e).symm.le
  have hmem : Additive.ofMul Y ∈ LinearMap.range (targetMapLinear j k) := by
    rw [heq]
    exact mem_elementCentralizerLie_semisimpleKernel C Y
  obtain ⟨v, hv⟩ := hmem
  refine ⟨G.constantPoint g _, targetMap e.hom k v.toMul, ?_⟩
  rw [← targetMapLinear_innerIso, ← hv]
  apply Additive.toMul.injective
  change targetMap (G.innerIso g).hom k (targetMap j k v.toMul) =
    targetMap i k (targetMap (CommGroupScheme.groupHom φ.hom) k v.toMul)
  rw [← targetMap_comp_apply, hg, targetMap_comp_apply]

end

section

variable {K : Type u} [Field K] [Algebra k K]

local notation "B" => GroupScheme.baseChange (algebraBaseMap k K)
local notation "H" => CategoryTheory.Functor.obj B G
local notation "Tₖ" =>
  CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) p.torus
local notation "j" => CategoryTheory.Functor.map B p.inclusion

local instance affine : IsAffineHom (H).X.hom :=
  inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K)))

local instance smooth [Smooth G.X.hom] : Smooth (H).X.hom :=
  inferInstanceAs (Smooth (Limits.pullback.snd G.X.hom (algebraBaseMap k K)))

variable (p) in
private theorem torus_maximal : IsMaximalTorus (T := Tₖ) j := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  exact (maximalTorusBaseChange k K G p.torus p.inclusion p.isMaximalTorus.1
    p.isMaximalTorus.2.1).mp p.isMaximalTorus

variable {ξ : lieKernel p.torus.toGrp K} {x : toralAlgebra k (characterLattice p.torus) →ₐ[k] K}

set_option backward.isDefEq.respectTransparency false in
private theorem toral_test (hc : GoodCharacteristic k p.base)
    (hx : IsToralTangent ξ x) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (A : Type u) [CommRing A] [Algebra K A] (g : AffinePoints H A)
    (hg : g ∈ (elementCentralizer H ((kernelBaseChangeEquiv k K G K).symm
      (toralVector p ξ).toMul)).carrier _) :
    g ∈ (SubgroupFunctor.range j).carrier _ := by
  let := Algebra.compHom A (algebraMap k K)
  let : IsScalarTower k K A := IsScalarTower.of_algebraMap_eq' rfl
  let f := IsScalarTower.toAlgHom k K A
  obtain ⟨e, he, hn⟩ := toralTangent k p.torus p.isSplitTorus
  have hy := he A (lieKernelMap p.torus.toGrp f ξ)
  rw [hn K A f ξ, (he K ξ).unique hx] at hy
  rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.mem_baseChange_affine_iff,
    SubgroupFunctor.mem_range]
  apply toralCentralizer k G p hc A _ _ hy (hu.map f)
  rw [mem_elementCentralizer_baseChange_affine_iff G _ g,
    MulEquiv.apply_symm_apply] at hg
  have hm : lieKernelMapLinear G f (toralVector p ξ) =
      toralVector p (lieKernelMap p.torus.toGrp f ξ) :=
    congrArg Additive.ofMul (lieKernelMap_target p.inclusion f ξ)
  rw [← hm]
  exact hg

set_option backward.isDefEq.respectTransparency false in
/-- The geometric centralizer of a regular toral vector is represented by
the pullback of the pinned maximal torus. -/
theorem toral_rep (hc : GoodCharacteristic k p.base)
    (hx : IsToralTangent ξ x) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val)) :
    (elementCentralizer H ((kernelBaseChangeEquiv k K G K).symm
      (toralVector p ξ).toMul)).IsRepresentedBy j := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  let Y := (kernelBaseChangeEquiv k K G K).symm (toralVector p ξ).toMul
  have hY : targetMap j K ((kernelBaseChangeEquiv k K p.torus.toGrp K).symm ξ) = Y := by
    apply (kernelBaseChangeEquiv k K G K).injective
    rw [kernelBaseChangeEquiv_target, MulEquiv.apply_symm_apply]
    exact (MulEquiv.apply_symm_apply _ _).symm
  refine ⟨((torus_maximal (K := K) p).2.1).mono_overHom,
    le_antisymm (range_le_elementCentralizer_of_tangent (T := Tₖ) (G := H) (X := Y) j ⟨_, hY⟩) ?_⟩
  obtain ⟨D, i, hi, hclosed⟩ := elementCentralizer_isClosedRepresentable H Y
  let : IsAffineHom D.X.hom := hclosed.isAffineHom
  let : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
  let A := ((algΓ (CommRingCat.of K)).obj D.X).unop
  let e := Langlands.AlgebraicGeometry.AffineClosedFactorizationLocus.coordinateIso
    (CommRingCat.of K) D.X
  have hm := toral_test hc hx hu A (e.inv ≫ i.hom.hom) (by
    rw [← hi.2]
    exact SubgroupFunctor.mem_range.mpr ⟨e.inv, rfl⟩)
  change elementCentralizer H Y ≤ _
  rw [← hi.2]
  intro U a ha
  obtain ⟨z, rfl⟩ := SubgroupFunctor.mem_range.mp ha
  obtain ⟨a, ha⟩ := SubgroupFunctor.mem_range.mp hm
  refine SubgroupFunctor.mem_range.mpr ⟨z ≫ e.hom ≫ a, ?_⟩
  rw [Category.assoc, Category.assoc, ha, Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Comparison with a regular toral lift puts any geometric point of the
same fibre into the toral subspace by conjugation. -/
theorem conjugate_to_torus [IsAlgClosed K]
    (hc : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hx : IsToralTangent ξ x) (hu : IsUnit (x (rootDiscriminant k p.rootDatum).val))
    (y : Additive (lieKernel G K))
    (hy : vectorPoints G K y ≫ χ = vectorPoints G K (toralVector p ξ) ≫ χ) :
    ∃ (g : AffinePoints G K) (ζ : lieKernel p.torus.toGrp K),
      adjoint G K g y = toralVector p ζ := by
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : ConnectedSpace G.X.left := p.isConnectedReductive.connectedSpace
  have : ConnectedSpace (H).X.left := G.connectedSpace_baseChange_of_smooth_affine
    (algebraBaseMap k K)
  have hj := torus_maximal (K := K) p
  have : IsAffineHom (Tₖ).toGrp.X.hom := hj.2.1.isAffineHom
  have : IsAffineHom ((B).obj p.torus.toGrp).X.hom := hj.2.1.isAffineHom
  let t := (kernelBaseChangeEquiv k K p.torus.toGrp K).symm ξ
  let Y := (kernelBaseChangeEquiv k K G K).symm y.toMul
  have hξ : kernelBaseChangeEquiv k K G K (targetMap j K t) = (toralVector p ξ).toMul := by
    rw [kernelBaseChangeEquiv_target, show kernelBaseChangeEquiv k K p.torus.toGrp K t = ξ
      from MulEquiv.apply_symm_apply _ _]
    rfl
  have hr : (elementCentralizer H (targetMap j K t)).IsRepresentedBy j := by
    rw [← (kernelBaseChangeEquiv k K G K).symm_apply_eq.mpr hξ.symm]
    exact toral_rep hc hx hu
  have hl : elementCentralizerLie H (targetMap j K t) = LinearMap.range (targetMapLinear j K) :=
    SubgroupFunctor.lie_eq_range _ K j hr
  let C := finiteCoordinates G
  have hpoly : ((adjointRepresentation (C.baseChange k K)).tangentMatrix K Y).charpoly =
      ((adjointRepresentation (C.baseChange k K)).tangentMatrix K (targetMap j K t)).charpoly := by
    rw [adjointRepresentation_baseChange_tangentMatrix, adjointRepresentation_baseChange_tangentMatrix,
      hξ, show kernelBaseChangeEquiv k K G K Y = y.toMul from MulEquiv.apply_symm_apply _ _]
    exact charpoly_eq hχ hy (adjointRepresentation C)
  obtain ⟨g, z, hz⟩ := conjugate_of_charpoly (T := Tₖ) (G := H)
    (C.baseChange k K) hj t hl Y hpoly
  refine ⟨affineBaseChangeEquiv k K G K g, kernelBaseChangeEquiv k K p.torus.toGrp K z, ?_⟩
  have h := congrArg (kernelBaseChangeLinearEquiv k K G K) hz
  rw [kernelBaseChangeLinearEquiv_adjoint] at h
  change adjoint G K _ (Additive.ofMul (kernelBaseChangeEquiv k K G K Y)) =
    Additive.ofMul (kernelBaseChangeEquiv k K G K (targetMap j K z)) at h
  rw [kernelBaseChangeEquiv_target, show kernelBaseChangeEquiv k K G K Y = y.toMul
    from MulEquiv.apply_symm_apply _ _] at h
  exact h

private theorem toral_points (hχ : IsCharacteristicMap p χ) (hx : IsToralTangent ξ x) :
    vectorPoints G K (toralVector p ξ) ≫ χ =
      toralBasePoints k p.rootDatum K (x.comp (toralInvariants k p.rootDatum).val) := by
  rw [toralVector, hχ.toral_eq hx]
  exact ((algSpec (CommRingCat.of k)).map_comp (CommAlgCat.ofHom x).op
    (CommAlgCat.ofHom (toralInvariants k p.rootDatum).val).op).symm

private theorem lifts [IsAlgClosed K] (hc : GoodCharacteristic k p.base)
    (c : toralInvariants k p.rootDatum →ₐ[k] K) (hu : IsUnit (c (rootDiscriminant k p.rootDatum))) :
    (∃ x : toralAlgebra k (characterLattice p.torus) →ₐ[k] K,
      x.comp (toralInvariants k p.rootDatum).val = c) ∧
    (∀ x y : toralAlgebra k (characterLattice p.torus) →ₐ[k] K,
      x.comp (toralInvariants k p.rootDatum).val = c →
      y.comp (toralInvariants k p.rootDatum).val = c →
      ∃! w : p.rootDatum.weylGroup, x.comp (toralAction k p.rootDatum w) = y) := by
  classical
  obtain ⟨I, hI, ⟨i⟩⟩ := p.isSplitTorus
  let e : p.torus ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of k)) I :=
    { hom := Additive.ofMul i.hom
      inv := Additive.ofMul i.inv
      hom_inv_id := congrArg Additive.ofMul i.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul i.inv_hom_id }
  let X : characterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((characterLattice.congr e).trans (splitTorus.characterLatticeEquiv k I)).toIntLinearEquiv
  let Y : cocharacterLattice p.torus ≃ₗ[ℤ] (I → ℤ) :=
    ((cocharacterLattice.congr e).trans (splitTorus.cocharacterLatticeEquiv k I)).toIntLinearEquiv
  have := Module.Free.of_equiv X.symm
  have := Module.Finite.equiv X.symm
  have := Module.Free.of_equiv Y.symm
  have := Module.Finite.equiv Y.symm
  have : p.rootDatum.IsReduced := p.isReduced
  exact toralRegularPoints k p.rootIndex _ _ p.rootDatum p.base hc K c hu.ne_zero

open scoped CategoryTheory.MonObj

/-- The geometric fibre over a regular value is covered by the orbit
of a toral lift of that value. -/
theorem orbit (hc : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
    (c : toralInvariants k p.rootDatum →ₐ[k] K) (hu : IsUnit (c (rootDiscriminant k p.rootDatum))) :
    ∃ (ξ : lieKernel p.torus.toGrp K) (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] K),
      IsToralTangent ξ x ∧ x.comp (toralInvariants k p.rootDatum).val = c ∧
      ∀ y : Additive (lieKernel G K), vectorPoints G K y ≫ χ = toralBasePoints k p.rootDatum K c →
        ∃ a : AffinePoints G K, adjoint G K a (toralVector p ξ) = y := by
  obtain ⟨⟨x, hxc⟩, htrans⟩ := lifts (p := p) hc c hu
  obtain ⟨e, he, _⟩ := toralTangent k p.torus p.isSplitTorus
  obtain ⟨ξ, rfl⟩ := (e K).surjective x
  have hx := he K ξ
  refine ⟨ξ, _, hx, hxc, ?_⟩
  intro y hy
  have hf := toral_points hχ hx
  rw [hxc] at hf
  have hu' := hu
  rw [← hxc] at hu'
  obtain ⟨g, ζ, hg⟩ := conjugate_to_torus hc hχ hx hu' y (hy.trans hf.symm)
  have hζc : (e K ζ).comp (toralInvariants k p.rootDatum).val = c := by
    apply (toralBasePoints k p.rootDatum K).injective
    rw [← toral_points hχ (he K ζ), ← hg, hχ.adjoint_eq, hy]
  obtain ⟨w, hwζ, _⟩ := htrans _ _ hxc hζc
  obtain ⟨a, ζ₁, hζ₁, ha⟩ := Chevalley.weyl_action p w hx
  have heq : ζ₁ = ζ := (e K).injective (((he K ζ₁).unique hζ₁).trans hwζ)
  refine ⟨g⁻¹ * a, ?_⟩
  rw [map_mul, Module.End.mul_apply, ha, heq, ← hg, ← Module.End.mul_apply, ← map_mul,
    inv_mul_cancel, map_one, Module.End.one_apply]

end

end RegularSemisimple

/-- The discriminant complement pulls back to regular elements, and each of
its geometric fibres is a single adjoint orbit with a toral representative. -/
theorem lieRegularSemisimpleProof : LieRegularSemisimpleStatement.{u} := by
  intro k _ G _ p hc χ hχ
  have horbit := RegularSemisimple.orbit hc hχ
  exact ⟨RegularSemisimple.regularity hc hχ
    (fun _ _ _ _ _ _ hx hu => RegularSemisimple.toral_rep hc hx hu) horbit, horbit⟩

end Langlands.Ngo
